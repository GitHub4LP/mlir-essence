import Essence.Formula

/-!
# Structured-operation declaration data

A named structured operation is not its slot schema alone: indexing
maps connect the iteration domain to each operand, iterator types
qualify that domain, per-argument shape and index-attribute maps
relate argument shapes to the domain, and scalar assignments define
the payload. That semantics is declaration data, so it lives with
the declaration (`Declaration.structured`), below the judgments
that consume it. Scalar function meaning is dialect behavior; only
reference structure is data here.
-/

namespace Essence

namespace Linalg

/-- Iterator qualification of one iteration-domain dimension
(`utils::IteratorType`, pinned snapshot). Other spellings are not
iterator types; decoding rejects them rather than guessing. -/
inductive IteratorKind where
  | parallel
  | reduction
deriving DecidableEq, Repr

def IteratorKind.ofString : String → Option IteratorKind
  | "parallel" => some .parallel
  | "reduction" => some .reduction
  | _ => none

/-- Decoded indexing map: domain dimensions, symbols, and result
expressions as affine terms. -/
structure MapView where
  dims : Nat
  syms : Nat
  results : List Term
deriving Repr

/-- Scalar payload expression of a named structured operation:
argument references, typed constants, iteration-index references,
and named scalar functions. A type function carries its result
type variable; dropping it would lose declaration structure. -/
inductive ScalarExpr where
  | arg (name : String)
  | const (text : String)
  | index (dim : Nat)
  | fn (kind name : String) (typeVar : Option String)
      (operands : List ScalarExpr)
deriving Repr

/-- One scalar assignment: the output argument it defines and the
expression defining it. -/
structure Assignment where
  target : String
  value : ScalarExpr
deriving Repr

/-- Argument kinds of a named structured operation declaration. -/
inductive ArgKind where
  | inputTensor
  | outputTensor
  | scalar
  | typeFnAttr
  | indexAttr
  | otherAttr
deriving DecidableEq, Repr

/-- One declared argument: name, kind, type variable, and the maps
and defaults the declaration source carries for it. Absent fields
are absent in the source, not defaults supplied here. -/
structure DeclArg where
  name : String
  kind : ArgKind
  typeVar : Option String := none
  shapeMap : Option MapView := none
  indexAttrMap : Option MapView := none
  defaultIndices : List Int := []
  defaultFn : Option String := none
deriving Repr

/-- Structured semantics of a named operation declaration: named
arguments, one indexing map per operand argument, iterator types,
and scalar assignments. -/
structure DeclSemantics where
  args : List DeclArg
  maps : List MapView
  iterators : List IteratorKind
  assignments : List Assignment
deriving Repr

/-- Operand arguments carry indexing maps; attribute arguments
(type-function, index, and other declared attributes) do not. -/
def DeclSemantics.operandArgs (d : DeclSemantics) :
    List DeclArg :=
  d.args.filter (fun a =>
    a.kind = .inputTensor || a.kind = .outputTensor ||
      a.kind = .scalar)

/-- References of a scalar expression, in occurrence order.
Constants and iteration indices reference no argument. -/
def ScalarExpr.refs : ScalarExpr → List String
  | .arg name => [name]
  | .const _ => []
  | .index _ => []
  | .fn _ _ _ operands => operands.flatMap ScalarExpr.refs

end Linalg

end Essence
