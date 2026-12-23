# Mechanism inventory — initial mechanical enumeration

Date: 2026-12-23. This is a starting enumeration, not a completeness claim.

## Upstream snapshots observed

| Source | Snapshot |
|---|---|
| llvm-project (sparse local clone) | `b4b0ff22fcacb40a436d3e7c3c71e9fb52c19756` |
| eudsl | `2ba0ec9b1dc14ed6d4bed95d64bd9dc490603147` |
| xDSL | `7e521d01686249fd2185ac936fa0b76f7a548b53` |

These snapshots are not yet pinned as the project baseline, and the `.td`
snapshot delivered by any Python wheel must be reconciled with the chosen
llvm-project commit before ingestion claims are made.

## Locally enumerable official surface

The sparse llvm-project checkout exposes `mlir/docs` and parts of
`mlir/include/mlir/{IR,Interfaces,Transforms,Conversion,Dialect,TableGen}` plus
`mlir/lib/{IR,Transforms}`. Mechanical counts from prior research on this tree:

- `include/mlir/IR`: 27 `.td`, 60 `.h`;
- `include/mlir/Interfaces`: 27 `.td`, 29 `.h`;
- `include/mlir/Dialect`: 46 dialect directories, 277 `.td`;
- `include/mlir/Conversion`: 91 directories, 128 `.h`.

Dialect directories observed: AMDGPU, Affine, Arith, ArmNeon, ArmSME, ArmSVE,
Async, Bufferization, Complex, ControlFlow, DLTI, EmitC, Func, GPU, IRDL,
Index, LLVMIR, Linalg, MLProgram, MPI, Math, MemRef, NVGPU, NVVM, OpenACC,
OpenMP, PDL, PDLInterp, Ptr, Quant, SCF, SMT, SPIRV, Shape, Shard,
SparseTensor, Tensor, Tosa, Transform, UB, Vector, WasmSSA, X86, XeGPU.

Interface families observed include alignment, call, cast, control-flow, data
layout, derived attribute, destination style, dialect fold, fold, function,
indexing map, integer divisibility/range inference, strided metadata, type
inference, loop-like, memory op, memory slot, parallel combining, runtime
verifiable, shaped op, side effect, subset, and tiling interfaces. Additional
interface declarations live under `include/mlir/IR` (region kind, symbol,
op assembly, quant storage, builtin attr/type interfaces), so the Interfaces
directory alone is not the interface inventory.

## Known enumeration gaps

- `lib/Dialect/**`, `lib/Conversion/**`, and `test/**` are not checked out;
  dialect C++ verifiers, folds, canonicalizations, and interface
  implementations are not yet enumerated.
- Individual dialect `.td` files have not been read one by one.
- eudsl-tblgen does not bind every ODS class; previously identified unbound
  classes include `ConstantProp`, `DialectInterface`, and `PropConstraint`.
  The ingestion-visible surface is therefore smaller than the ODS surface.
- Documentation, ODS declarations, and C++ verifier behavior diverge; each
  divergence is an unknown-ledger entry, not a modeling choice to hide.

## Ledger entry format

Each inventory entry records: upstream snapshot; source file and declaration
identity; category (structure, constraint, trait, interface, effect, symbol,
region, conversion, syntax, diagnostic, registry); scope status; model
counterpart; classification (`exact`, `opaque`, `fallback`, `out_of_scope`);
guarantee tier (theorem, reconciliation, differential test, manual record,
unverified); unknown source when applicable.
