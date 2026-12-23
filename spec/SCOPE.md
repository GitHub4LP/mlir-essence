# Scope ledger

Status: initial proposal from the 2026-12-23 research baseline. Entries marked
`decision-needed` are not settled requirements.

## Mechanism scope

In scope as mechanisms, independent of any single dialect:

- IR structure: operations, blocks, regions, values, successors, generic form;
- declarations: ODS op/type/attr/property definitions, constraints, traits,
  interfaces, dialect extensions, external models;
- structure laws: dominance, isolation from above, terminators, region kinds,
  segments, symbol tables/visibility, callable/call relationships;
- mechanism declarations: memory effects, speculatability, fold/canonicalization
  declarations, shape/type inference interfaces, data layout;
- transformation mechanisms: pattern rewriting, greedy/walk drivers as engine
  semantics, dialect conversion, type conversion, materialization, PDL/DRR as
  transformation declaration forms;
- registry mechanisms: dialect registry, extensible dialects, unregistered
  ops/types/attrs, unknown handling.

Syntax, assembly format, bytecode, pass management, diagnostics presentation,
and action tracing are `decision-needed`: they may be modeled as mechanisms,
treated only as exchange/observation surfaces, or explicitly excluded. They
must not be silently assumed away.

## Dialect scope

Core and high/mid-level dialects are in scope, including builtin, arith,
complex, math, index, tensor, memref, affine, scf, cf, func, linalg, vector,
shape, bufferization, dlti, ml_program, async, ub, ptr, smt, and utils-level
mechanisms where they are dialect-independent.

Low-level and hardware dialects are out of scope: LLVMIR, NVVM, SPIRV, X86,
ArmNeon/ArmSME/ArmSVE, AMDGPU, NVGPU, XeGPU, WasmSSA, EmitC.

Meta dialects are `decision-needed` as modeled objects, while their mechanism
content is in scope: transform, pdl, pdl_interp, irdl. The question is whether
Essence models programs in these dialects, or only the transformation and
definition mechanisms they encode.

Boundary dialects are `decision-needed` individually, by whether they
introduce hardware/runtime semantics or remain high-level mechanism carriers:
gpu, openmp, openacc, mpi, quant, sparse_tensor, tosa, shard.

## Exclusion rule

An exclusion is valid only when recorded here with a reason. Anything not
recorded is unknown scope, not out of scope.
