#!/bin/bash
# Each case checked by quint verify --backend manyan through the CLI path
# (Apalache -> TLA+ -> the manyan executable) and through --manyan-ir (in
# process): outputs compared but for what differs by design.
# Needs Java for Apalache, and @soasme/manyan with the IR (npm install
# --no-save PATH/TO/manyan/javascript until a release has it). Outputs go
# to $OUT (a temporary directory by default).
set -u
Q=$(cd "$(dirname "$0")/../.." && pwd); E=$Q/examples; S=${OUT:-$(mktemp -d)}; mkdir -p "$S"
cd $Q/quint
cat > $S/counter.qnt <<'QNT'
module counter {
  var x: int
  action init = x' = 0
  action step = x' = x + 1
  val inv = x < 3
}
QNT
cat > $S/lists.qnt <<'QNT'
module lists {
  var x: int
  action init = x' = 0
  action step = x' = (x + 1) % 3
  val inv = and {
    List(1, 2, 3).foldr(0, (a, acc) => a - acc) == 2,
    List(1, 2).in(allListsUpTo(Set(1, 2), 2)),
    allListsUpTo(Set(1), 2).size() == 3,
    List(3, 1).in(allLists(Set(1, 3))),
  }
}
QNT
# By design: action labels and locations in messages (TLA+ text's against
# Quint's), the order of a state's variables (Apalache's against Quint's),
# and the IR path's error line, which quotes the message with its place.
sortstates() { python3 -c '
import sys
block = []
for line in sys.stdin:
    if line.startswith("/\\ "): block.append(line); continue
    sys.stdout.writelines(sorted(block)); block = []; sys.stdout.write(line)
sys.stdout.writelines(sorted(block))'; }
norm() { sed -E 's/<([^ >]+) line [0-9]+, col [0-9]+ to line [0-9]+, col [0-9]+ of module [^>]+>/<ACTION>/; s/line [0-9]+, col [0-9]+ to line [0-9]+, col [0-9]+ of module [A-Za-z0-9_]+/LOC/g; s/^error: Manyan error.*/error: Manyan error/; s/\(([0-9]+)ms\)/(T)/; s/[0-9]+ms/T/g' | sortstates | grep -v -E "Trace exploration spec path|Compiling to TLA|Checking through|Running Manyan|Downloading|^$|^# |^Output directory|checker server|Apalache server|protobuf|ServerReflection|^As of 2022|^PASS #|I@[0-9]"; }   # the Apalache server's log, the CLI path's alone
run() {   # name, args...
  local n=$1; shift
  perl -e 'alarm 600; exec @ARGV' node dist/src/cli.js verify --backend manyan --verbosity 3 "$@" > $S/$n.cli 2>&1; echo "exit $?" >> $S/$n.cli
  perl -e 'alarm 600; exec @ARGV' node dist/src/cli.js verify --backend manyan --manyan-ir --verbosity 3 "$@" > $S/$n.ir 2>&1; echo "exit $?" >> $S/$n.ir
  if diff <(norm < $S/$n.cli) <(norm < $S/$n.ir) > $S/$n.diff; then echo "SAME  $n  $(grep -E '^\[|states found' $S/$n.ir | tr '\n' ' ' | cut -c1-110)"; else echo "DIFF  $n  ($(wc -l < $S/$n.diff) lines)"; fi
}
run counter --invariant inv $S/counter.qnt
run river $E/puzzles/river/river.qnt
run prisoners --main prisoners3 $E/puzzles/prisoners/prisoners.qnt
run prisoners_temporal --main prisoners3 --temporal safety $E/puzzles/prisoners/prisoners.qnt
run tictactoe --invariant 'not(won(O))' $E/games/tictactoe/tictactoe.qnt
run tictactoe_temporal --temporal XMustEventuallyWin $E/games/tictactoe/tictactoe.qnt
run binsearch --main BinSearch10 --invariant ReturnValueIsCorrect $E/classic/sequential/BinSearch/BinSearch.qnt
run binsearch_temporal --main BinSearch10 --temporal Progress $E/classic/sequential/BinSearch/BinSearch.qnt
run twophase --main two_phase_commit_3 $E/classic/distributed/TwoPhaseCommit/two_phase_commit.qnt
run twophase_temporal --main two_phase_commit_3 --temporal commitStays $E/classic/distributed/TwoPhaseCommit/two_phase_commit.qnt
run ewd840 $E/classic/distributed/ewd840/ewd840.qnt
run lists --invariant inv $S/lists.qnt
