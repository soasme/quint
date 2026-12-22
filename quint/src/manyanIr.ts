/* ----------------------------------------------------------------------------------
 * Copyright 2026 Informal Systems
 * Licensed under the Apache License, Version 2.0.
 * See LICENSE in the project root for license information.
 * --------------------------------------------------------------------------------- */

/**
 * Manyan's IR from a flattened Quint module: the model built in memory and
 * checked in this process through the npm package @soasme/manyan, with no
 * TLA+ text, no Apalache and no Manyan executable (docs/frontend.md of
 * Manyan). Each Quint builtin becomes TLA+'s operator or the standard
 * module's that Apalache's translation would use; locations are Quint's.
 *
 * @module
 */

import { QuintApp, QuintDeclaration, QuintEx, QuintLambda, QuintModule, QuintOpDef } from './ir/quintIr'
import { SourceMap } from './parsing/quintParserFrontend'
import { builtinNames } from './names/base'
import { tlaplusName } from './tlaplusNames'

/** The npm package's IR, as its index.d.ts declares it (the package is ES modules only). */
type Ir = any
type Node = number

/** A Quint construct this translation has no counterpart for. */
export class Untranslatable extends Error {}

/** @soasme/manyan, loaded as ES modules are from CommonJS. */
export async function loadManyan(): Promise<any> {
  // eslint-disable-next-line no-new-func
  return new Function('m', 'return import(m)')('@soasme/manyan')
}

const MODULES = ['Integers', 'Sequences', 'FiniteSets', 'TLC', 'Apalache', 'Variants']

// Quint's builtins that are a standard module's operator, called by name.
const CALLS: Record<string, string> = {
  iadd: '+',
  isub: '-',
  imul: '*',
  idiv: '\\div',
  imod: '%',
  ipow: '^',
  iuminus: '-.',
  ilt: '<',
  ilte: '<=',
  igt: '>',
  igte: '>=',
  to: '..',
  size: 'Cardinality',
  isFinite: 'IsFiniteSet',
  append: 'Append',
  concat: '\\o',
  head: 'Head',
  tail: 'Tail',
  length: 'Len',
  setToMap: 'SetAsFun',
  put: '@@',
}

/**
 * Build `module`, the flattened main module after convertInit, as Manyan's IR
 * module `name`, with init `q::init`, step `q::step`, `invariants` and the
 * `temporal` properties: each name as the TLA+ path names it (tlaplusName).
 */
export function quintToManyan(
  manyan: any,
  module: QuintModule,
  name: string,
  invariants: string[],
  sourceMap: SourceMap,
  temporal: string[] = []
): Ir {
  const ir = new manyan.IR()
  const defs = new Map<string, QuintOpDef>()
  for (const d of module.declarations) if (d.kind === 'def') defs.set(d.name, d)
  let fresh = 0

  const locate = (id: bigint) => {
    const loc = sourceMap.get(id)
    if (loc) {
      const end = loc.end ?? loc.start
      ir.locate(loc.start.line + 1, loc.start.col + 1, end.line + 1, end.col + 1)
    }
  }

  // An operator argument as its parameters and body: a lambda's own, or
  // fresh names applied to a defined operator.
  const operator = (e: QuintEx, arity: number): { params: string[]; body: () => Node } => {
    if (e.kind === 'lambda') return { params: e.params.map(p => tlaplusName(p.name)), body: () => ex(e.expr) }
    if (e.kind === 'name') {
      const params = Array.from({ length: arity }, () => `q__${fresh++}`)
      return {
        params,
        body: () =>
          ir.call(
            tlaplusName(e.name),
            params.map(p => ir.name(p))
          ),
      }
    }
    throw new Untranslatable(`an operator argument of kind ${e.kind}`)
  }

  // \A, \E, CHOOSE and the like, over set s, of the operator f.
  const bind = (binder: number, s: QuintEx, f: QuintEx, id: bigint, tuple = false): Node => {
    const { params, body } = operator(f, tuple ? 2 : 1)
    const set = ex(s)
    const b = body()
    locate(id)
    const bound = tuple ? ir.bounds(params, 1, set) : ir.bounds(params, 0, set)
    return ir.bind(binder, [bound], b)
  }

  const lambdaArg = (e: QuintEx, arity: number): Node => {
    const { params, body } = operator(e, arity)
    const b = body()
    return ir.lambda(
      params.map(p => ir.param(p, 0)),
      b
    )
  }

  const app = (e: QuintApp): Node => {
    const a = e.args
    const args = () => a.map(ex)
    const op = (o: number, xs: Node[]) => (locate(e.id), ir.op(o, xs))
    const call = (n: string, xs: Node[]) => (locate(e.id), ir.call(n, xs))
    if (e.opcode in CALLS) {
      if (e.opcode === 'put') {
        // (k :> v) @@ m
        const [m, k, v] = args()
        return call('@@', [call(':>', [k, v]), m])
      }
      return call(CALLS[e.opcode], args())
    }
    switch (e.opcode) {
      case 'eq':
        return op(ir.EQ, args())
      case 'neq':
        return op(ir.NEQ, args())
      case 'not':
        return op(ir.NOT, args())
      case 'implies':
        return op(ir.IMPLIES, args())
      case 'iff':
        return op(ir.EQUIV, args())
      case 'and':
      case 'actionAll':
        return a.length === 0 ? (locate(e.id), ir.bool(1)) : op(ir.AND_LIST, args())
      case 'or':
      case 'actionAny':
        return a.length === 0 ? (locate(e.id), ir.bool(0)) : op(ir.OR_LIST, args())
      case 'ite': {
        const [c, t, f] = args()
        return locate(e.id), ir.if(c, t, f)
      }
      case 'assign': {
        const [x, v] = args()
        return op(ir.EQ, [op(ir.PRIME, [x]), v])
      }
      case 'next':
        return op(ir.PRIME, args())
      case 'Set':
        return op(ir.SET_ENUM, args())
      case 'contains': {
        const [s, x] = args()
        return op(ir.IN, [x, s])
      }
      case 'in':
        return op(ir.IN, args())
      case 'subseteq':
        return op(ir.SUBSETEQ, args())
      case 'union':
        return op(ir.CUP, args())
      case 'intersect':
        return op(ir.CAP, args())
      case 'exclude':
        return op(ir.SETMINUS, args())
      case 'powerset':
        return op(ir.SUBSET, args())
      case 'flatten':
        return op(ir.UNION, args())
      case 'exists':
        return bind(ir.EXISTS, a[0], a[1], e.id)
      case 'forall':
        return bind(ir.FORALL, a[0], a[1], e.id)
      case 'filter':
        return bind(ir.FILTER, a[0], a[1], e.id)
      case 'map':
        return bind(ir.MAP, a[0], a[1], e.id)
      case 'mapBy':
        return bind(ir.FUNCTION, a[0], a[1], e.id)
      case 'chooseSome':
      case 'oneOf': {
        const x = `q__${fresh++}`,
          set = ex(a[0])
        locate(e.id)
        return ir.bind(ir.CHOOSE, [ir.bounds([x], 0, set)], ir.bool(1))
      }
      case 'fold': {
        // ApaFoldSet(LAMBDA acc, x: f, init, S), as Apalache's
        const f = lambdaArg(a[2], 2),
          init = ex(a[1]),
          s = ex(a[0])
        return call('ApaFoldSet', [f, init, s])
      }
      case 'foldl': {
        const f = lambdaArg(a[2], 2),
          init = ex(a[1]),
          l = ex(a[0])
        return call('ApaFoldSeqLeft', [f, init, l])
      }
      case 'foldr': {
        // LET l == ..., f(x, acc) == ..., r[i \in 0..Len(l)] == IF i = 0 THEN init ELSE f(l[Len(l) - i + 1], r[i - 1])
        // IN r[Len(l)]: f(l[1], f(l[2], ... f(l[n], init)))
        const [l, f, r, i] = ['l', 'f', 'r', 'i'].map(n => `q__${n}${fresh++}`)
        const { params, body } = operator(a[2], 2)
        const fDef = ir.define(f, params.map(p => ir.param(p, 0)), body())
        const lDef = ir.define(l, [], ex(a[0]))
        const len = () => ir.call('Len', [ir.name(l)])
        const back = ir.call('+', [ir.call('-', [len(), ir.name(i)]), ir.int(1)])
        const step = ir.call(f, [ir.op(ir.APPLY, [ir.name(l), back]), ir.op(ir.APPLY, [ir.name(r), ir.call('-', [ir.name(i), ir.int(1)])])])
        const zero = ir.op(ir.EQ, [ir.name(i), ir.int(0)])
        const rec = ir.if(zero, ex(a[1]), step)
        const rDef = ir.function_def(r, [ir.bounds([i], 0, ir.call('..', [ir.int(0), len()]))], rec)
        locate(e.id)
        return ir.let([lDef, fDef, rDef], ir.op(ir.APPLY, [ir.name(r), len()]))
      }
      case 'allLists':
        return call('Seq', args())
      case 'allListsUpTo': {
        // UNION {[1..m -> S] : m \in 0..n}
        const m = `q__${fresh++}`,
          s = ex(a[0]),
          n = ex(a[1])
        locate(e.id)
        const lists = ir.op(ir.FUNCTION_SET, [ir.call('..', [ir.int(1), ir.name(m)]), s])
        const all = ir.bind(ir.MAP, [ir.bounds([m], 0, ir.call('..', [ir.int(0), n]))], lists)
        return ir.op(ir.UNION, [all])
      }
      case 'Int':
        return call('Int', [])
      case 'Nat':
        return call('Nat', [])
      case 'Bool':
        return op(ir.BOOLEAN, [])
      case 'Tup': // the unit, () in Quint, is Apalache's [tag |-> "UNIT"]
        return a.length ? op(ir.TUPLE, args()) : (locate(e.id), ir.record(['tag'], [ir.string('UNIT')]))
      case 'List':
        return op(ir.TUPLE, args())
      case 'Tuples':
      case 'tuples':
        return op(ir.TIMES, args())
      case 'item': {
        const [t, i] = args()
        return op(ir.APPLY, [t, i])
      }
      case 'nth': {
        // Quint's lists count from 0
        const [l, i] = args()
        return op(ir.APPLY, [l, call('+', [i, ir.int(1)])])
      }
      case 'Rec': {
        const fields: string[] = [],
          values: Node[] = []
        for (let i = 0; i < a.length; i += 2) fields.push(str(a[i])), values.push(ex(a[i + 1]))
        return locate(e.id), ir.record(fields, values)
      }
      case 'field': {
        const r = ex(a[0])
        return locate(e.id), ir.field(r, str(a[1]))
      }
      case 'with': {
        const r = ex(a[0]),
          v = ex(a[2]),
          p = ir.path([str(a[1])])
        return locate(e.id), ir.except(r, [p], [v])
      }
      case 'keys':
      case 'fieldNames':
        return op(ir.DOMAIN, args())
      case 'setBy': {
        // [m EXCEPT ![k] = f(m[k])], as Apalache's
        const { params, body } = operator(a[2], 1)
        const old = op(ir.APPLY, [ex(a[0]), ex(a[1])])
        const v = ir.let([ir.define(params[0], [], old)], body())
        const m = ex(a[0]),
          p = ir.path([ex(a[1])])
        return locate(e.id), ir.except(m, [p], [v])
      }
      case 'replaceAt': {
        // [l EXCEPT ![i + 1] = v]
        const [l, i, v] = args()
        const p = ir.path([ir.call('+', [i, ir.int(1)])])
        return locate(e.id), ir.except(l, [p], [v])
      }
      case 'slice': {
        const [l, from, to] = args()
        return call('SubSeq', [l, call('+', [from, ir.int(1)]), to])
      }
      case 'indices': {
        const [l] = args()
        return call('..', [ir.int(0), call('-', [call('Len', [l]), ir.int(1)])])
      }
      case 'range': {
        // [i \in 1..(b - a) |-> a + i - 1]
        const i = `q__${fresh++}`,
          [lo, hi] = args(),
          n = call('-', [hi, lo])
        const set = call('..', [ir.int(1), n]),
          body = call('-', [call('+', [ex(a[0]), ir.name(i)]), ir.int(1)])
        return locate(e.id), ir.bind(ir.FUNCTION, [ir.bounds([i], 0, set)], body)
      }
      case 'select': {
        const l = ex(a[0])
        return call('SelectSeq', [l, lambdaArg(a[1], 1)])
      }
      case 'getOnlyElement': {
        const x = `q__${fresh++}`,
          set = ex(a[0])
        return locate(e.id), ir.bind(ir.CHOOSE, [ir.bounds([x], 0, set)], ir.bool(1))
      }
      case 'orKeep':
        return op(ir.SQ_ACTION, args())
      case 'mustChange':
        return op(ir.ANGLE_ACTION, args())
      case 'assert':
        return ex(a[0])
      case 'q::debug':
        return ex(a[1])
      case 'get':
        return op(ir.APPLY, args())
      case 'set': {
        const [m, k, v] = args(),
          p = ir.path([k])
        return locate(e.id), ir.except(m, [p], [v])
      }
      case 'setOfMaps':
        return op(ir.FUNCTION_SET, args())
      case 'Map':
        return call('SetAsFun', [op(ir.SET_ENUM, args())])
      case 'variant': {
        // Variant("Label", value), Apalache's Variants
        const v = ex(a[1])
        return call('Variant', [ir.string(str(a[0])), v])
      }
      case 'matchVariant':
        return match(e)
      case 'always':
        return op(ir.ALWAYS, args())
      case 'eventually':
        return op(ir.EVENTUALLY, args())
      case 'leadsTo':
        return op(ir.LEADSTO, args())
      case 'enabled':
        return op(ir.ENABLED, args())
      case 'weakFair':
      case 'strongFair': {
        const [act, vars] = args()
        return locate(e.id), ir.fairness(e.opcode === 'strongFair' ? 1 : 0, vars, act)
      }
    }
    if (builtinNames.includes(e.opcode)) throw new Untranslatable(`Quint's ${e.opcode}`)
    return call(tlaplusName(e.opcode), args()) // a user's operator, or a parameter
  }

  // CASE VariantTag(e) = "A" -> LET a == VariantGetUnsafe("A", e) IN body [] ... [] OTHER -> default
  const match = (e: QuintApp): Node => {
    const guards: Node[] = [],
      arms: Node[] = []
    let other = 0
    for (let i = 1; i < e.args.length; i += 2) {
      const label = str(e.args[i]),
        f = e.args[i + 1] as QuintLambda
      const param = f.params[0] && tlaplusName(f.params[0].name)
      const body = () => {
        const b = ex(f.expr)
        if (!param || param === '_' || label === '_') return b
        const value = ir.call('VariantGetUnsafe', [ir.string(label), ex(e.args[0])])
        return ir.let([ir.define(param, [], value)], b)
      }
      if (label === '_') other = body()
      else guards.push(ir.op(ir.EQ, [ir.call('VariantTag', [ex(e.args[0])]), ir.string(label)])), arms.push(body())
    }
    locate(e.id)
    return ir.case(guards, arms, other)
  }

  const str = (e: QuintEx): string => {
    if (e.kind !== 'str') throw new Untranslatable(`a ${e.kind} where Quint takes a string literal`)
    return e.value
  }

  const ex = (e: QuintEx): Node => {
    switch (e.kind) {
      case 'name': // Bool, Int and Nat as sets, as Quint's builtins
        locate(e.id)
        return e.name === 'Bool'
          ? ir.op(ir.BOOLEAN, [])
          : ir.name(['Int', 'Nat'].includes(e.name) ? e.name : tlaplusName(e.name))
      case 'bool':
        locate(e.id)
        return ir.bool(e.value ? 1 : 0)
      case 'int':
        locate(e.id)
        return e.value < 0n ? ir.call('-.', [ir.numeral((-e.value).toString())]) : ir.numeral(e.value.toString())
      case 'str':
        locate(e.id)
        return ir.string(e.value)
      case 'app':
        return app(e)
      case 'lambda':
        return lambdaArg(e, e.params.length)
      case 'let': {
        const d = e.opdef
        if (d.qualifier === 'nondet' && d.expr.kind === 'app' && d.expr.opcode === 'oneOf') {
          // \E x \in S : body
          const set = ex(d.expr.args[0]),
            body = ex(e.expr)
          locate(e.id)
          return ir.bind(ir.EXISTS, [ir.bounds([tlaplusName(d.name)], 0, set)], body)
        }
        const def = definition(d),
          body = ex(e.expr)
        locate(e.id)
        return ir.let([def], body)
      }
    }
  }

  // How many arguments name is applied to in e: an operator parameter's arity, 0 if none.
  const arity = (e: QuintEx, name: string): number => {
    if (e.kind === 'app') return Math.max(e.opcode === name ? e.args.length : 0, ...e.args.map(x => arity(x, name)))
    if (e.kind === 'lambda') return arity(e.expr, name)
    if (e.kind === 'let') return Math.max(arity(e.opdef.expr, name), arity(e.expr, name))
    return 0
  }

  const definition = (d: QuintOpDef): Node => {
    if (d.expr.kind === 'lambda') {
      const body0 = d.expr.expr
      const params = d.expr.params.map(p => ir.param(tlaplusName(p.name), arity(body0, p.name))),
        body = ex(d.expr.expr)
      locate(d.id)
      return ir.define(tlaplusName(d.name), params, body)
    }
    const body = ex(d.expr)
    locate(d.id)
    return ir.define(tlaplusName(d.name), [], body)
  }

  const uses = (e: QuintEx, out: Set<string>): Set<string> => {
    if (e.kind === 'name') out.add(e.name)
    else if (e.kind === 'app') out.add(e.opcode), e.args.forEach(x => uses(x, out))
    else if (e.kind === 'lambda') uses(e.expr, out)
    else if (e.kind === 'let') uses(e.opdef.expr, out), uses(e.expr, out)
    return out
  }
  // Variables first, in the order the source declares them, which TLC
  // prints states in; definitions after those they use, as TLA+ needs them.
  const at = (d: QuintDeclaration) => {
    const loc = sourceMap.get(d.id)
    return loc ? [loc.source, loc.start.index] : ['', 0]
  }
  const byPlace = (x: QuintDeclaration, y: QuintDeclaration) => {
    const [a, b] = [at(x), at(y)]
    return a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : (a[1] as number) - (b[1] as number)
  }
  const ordered: QuintDeclaration[] = module.declarations.filter(d => d.kind === 'var').sort(byPlace)
  const seen = new Set<string>()
  const visit = (d: QuintDeclaration) => {
    if (d.kind !== 'def') return ordered.push(d)
    if (seen.has(d.name)) return
    seen.add(d.name)
    for (const n of uses(d.expr, new Set())) if (defs.has(n)) visit(defs.get(n)!)
    ordered.push(d)
  }
  module.declarations.filter(d => d.kind !== 'var').forEach(visit)

  ir.module(name)
  for (const m of MODULES) ir.extends(m)
  for (const d of ordered) {
    switch (d.kind) {
      case 'var':
        locate(d.id)
        ir.add(ir.variable(tlaplusName(d.name)), 0)
        break
      case 'const':
        locate(d.id)
        ir.add(ir.constant(tlaplusName(d.name), 0), 0)
        break
      case 'def':
        ir.add(definition(d), 0)
        break
      case 'assume': {
        const a = ex(d.assumption)
        locate(d.id)
        ir.add(ir.assume(null, a), 0)
        break
      }
      case 'typedef':
      case 'import':
      case 'export':
        break
      default:
        throw new Untranslatable(`a declaration of kind ${d.kind}`)
    }
  }
  ir.model(ir.INIT, 'q_init')
  ir.model(ir.NEXT, 'q_step')
  for (const i of invariants) ir.model(ir.INVARIANT, tlaplusName(i))
  for (const p of temporal) ir.model(ir.PROPERTY, tlaplusName(p))
  variants(ir)
  return ir
}

/** Apalache's Variants, which TLC has not, as its text defines them: an IR module of its own. */
function variants(ir: Ir) {
  ir.module('Variants')
  const def = (name: string, params: string[], body: () => Node) => {
    const ps = params.map(p => ir.param(p, 0))
    ir.add(ir.define(name, ps, body()), 0)
  }
  ir.add(ir.define('UNIT', [], ir.string('U_OF_UNIT')), 0)
  def('Variant', ['__tagName', '__value'], () => {
    // [t \in {__tagName} |-> __value]
    const set = ir.op(ir.SET_ENUM, [ir.name('__tagName')])
    return ir.bind(ir.FUNCTION, [ir.bounds(['t'], 0, set)], ir.name('__value'))
  })
  def('VariantTag', ['__variant'], () => {
    // CHOOSE __tag \in DOMAIN __variant : TRUE
    const set = ir.op(ir.DOMAIN, [ir.name('__variant')])
    return ir.bind(ir.CHOOSE, [ir.bounds(['__tag'], 0, set)], ir.bool(1))
  })
  def('VariantGetUnsafe', ['__tagName', '__variant'], () =>
    ir.op(ir.APPLY, [ir.name('__variant'), ir.name('__tagName')])
  )
}
