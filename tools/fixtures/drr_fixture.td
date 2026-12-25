// Fixture for declarative-rule ingestion: pattern declarations as data.
// The ops are fixture-local; the mechanism under test is the Pattern
// declaration surface, not any upstream rule.
include "mlir/IR/OpBase.td"
include "mlir/IR/PatternBase.td"

def Fixture_Dialect : Dialect {
  let name = "fixture";
  let cppNamespace = "::fixture";
}

class Fixture_Op<string mnemonic, list<Trait> traits = []> :
    Op<Fixture_Dialect, mnemonic, traits>;

def Fixture_AddOp : Fixture_Op<"add"> {
  let arguments = (ins AnyType:$lhs, AnyType:$rhs);
  let results = (outs AnyType:$result);
}

def Fixture_ZeroOp : Fixture_Op<"zero"> {
  let results = (outs AnyType:$result);
}

def Fixture_AddZero : Pat<(Fixture_AddOp $x, (Fixture_ZeroOp)), (replaceWithValue $x)>;

def Fixture_Native : Pat<(Fixture_AddOp $x, $y),
    (Fixture_AddOp (NativeCodeCall<"fold($_self)"> $x), $y)>;

def Fixture_Benefit : Pattern<(Fixture_AddOp $x, $y),
    [(Fixture_AddOp $y, $x)], [], [], (addBenefit 2)>;

def Fixture_ScaledOp : Fixture_Op<"scaled"> {
  let arguments = (ins I64Attr:$scale, AnyType:$input);
  let results = (outs AnyType:$result);
}

def Fixture_RescaledOp : Fixture_Op<"rescaled"> {
  let arguments = (ins AnyType:$input, I64Attr:$scale);
  let results = (outs AnyType:$result);
}

def Fixture_Rescale : Pat<(Fixture_ScaledOp $a, $x),
    (Fixture_RescaledOp $x, $a)>;

def Fixture_RescaleLiteral : Pat<(Fixture_ScaledOp 2, $x),
    (Fixture_RescaledOp $x, 3)>;
