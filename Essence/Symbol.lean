import Essence.Schema

/-!
# Symbol environment

Symbols are the non-SSA reference channel: a named operation inside a
symbol table, referenced by a path of names. Resolution, uniqueness, and
visibility are environment judgments, not schema fields; a schema records
only that an operation provides or requires a symbol.

Semantics follow the official symbol design (see
`research/MECHANISMS.md`): references resolve against the nearest enclosing
symbol table and do not see through it to outer tables; a nested path
crosses tables only through non-private symbols; `nested` visibility
reaches outside its table but not outside the visible IR, while `public`
also reaches outside the visible IR; a declaration references a symbol
defined elsewhere and may not be public.

Unknown is kept distinct throughout: a missing name in a complete table
rejects, in an incomplete table is unknown; an unmodeled table is unknown,
not empty; duplicate names make resolution ambiguous, not first-wins.
-/

namespace Essence

/-- Symbol visibility: structural reachability of a symbol. -/
inductive Visibility where
  | visPublic
  | visPrivate
  | visNested
deriving DecidableEq, Repr

/-- Whether a symbol entry defines the symbol here or only declares a
symbol defined outside the visible IR. -/
inductive SymbolKind where
  | definition
  | declaration
deriving DecidableEq, Repr

mutual

/-- A symbol table: the symbols immediately inside one container.
`complete` records whether the entry list is known to be exhaustive;
an incomplete table (unloaded dialect, unmodeled region) must not turn
absence into rejection. -/
structure SymbolTable where
  entries : List SymbolEntry
  complete : Bool

/-- One symbol. `table` is the nested symbol table this symbol provides,
if any: `none` means known not to be a table, `some unknownTable` means
table-hood or contents are unmodeled. -/
structure SymbolEntry where
  name : String
  visibility : Visibility
  kind : SymbolKind
  table : Option TableState

inductive TableState where
  | known (table : SymbolTable)
  | unknownTable

end

/-- Outcome of resolving a symbol path. Each failure mode is distinct;
only `unknownTable`, `incomplete`, and `ambiguous` are unknown. -/
inductive Resolution where
  | resolvedDefinition
  | resolvedDeclaration
  | missing
  | privateCrossing
  | notTable
  | malformedPath
  | unknownTable
  | incomplete
  | ambiguous
deriving DecidableEq, Repr

namespace Resolution

/-- Verdict of a resolution. A resolved declaration accepts as a
reference, but callers must not treat it as a definition. -/
def verdict : Resolution → Verdict
  | .resolvedDefinition => .accept
  | .resolvedDeclaration => .accept
  | .unknownTable => .unknown
  | .incomplete => .unknown
  | .ambiguous => .unknown
  | _ => .reject

end Resolution

/-- Entries of a table carrying a given name. -/
def SymbolTable.matches (t : SymbolTable) (name : String) :
    List SymbolEntry :=
  t.entries.filter (fun e => e.name == name)

/-- Resolve a path against the nearest enclosing table. The first name is
looked up in that table with any visibility; each further name crosses
into a nested table, which requires every crossed symbol, including the
leaf, to be non-private, and every non-leaf to provide a table. -/
def resolvePathAux (crossed : Bool) : SymbolTable → List String → Resolution
  | _, [] => .malformedPath
  | t, [name] =>
      match t.matches name with
      | [] => if t.complete then .missing else .incomplete
      | [e] =>
          if crossed && e.visibility == .visPrivate then .privateCrossing
          else match e.kind with
            | .definition => .resolvedDefinition
            | .declaration => .resolvedDeclaration
      | _ => .ambiguous
  | t, name :: rest =>
      match t.matches name with
      | [] => if t.complete then .missing else .incomplete
      | [e] =>
          if e.visibility == .visPrivate then .privateCrossing
          else match e.table with
            | none => .notTable
            | some .unknownTable => .unknownTable
            | some (.known inner) => resolvePathAux true inner rest
      | _ => .ambiguous
termination_by _ path => path.length

/-- Resolve a symbol path from a use site whose nearest enclosing table
is the given one. Outer tables are not consulted. -/
def resolvePath (t : SymbolTable) (path : List String) : Resolution :=
  resolvePathAux false t path

/-- Resolve a path from outside the visible IR. Only a chain of public
symbols is reachable; `nested` and `private` both stop external reach. -/
def resolveExternal : SymbolTable → List String → Resolution
  | _, [] => .malformedPath
  | t, [name] =>
      match t.matches name with
      | [] => if t.complete then .missing else .incomplete
      | [e] =>
          if e.visibility == .visPublic then
            match e.kind with
            | .definition => .resolvedDefinition
            | .declaration => .resolvedDeclaration
          else .privateCrossing
      | _ => .ambiguous
  | t, name :: rest =>
      match t.matches name with
      | [] => if t.complete then .missing else .incomplete
      | [e] =>
          if e.visibility != .visPublic then .privateCrossing
          else match e.table with
            | none => .notTable
            | some .unknownTable => .unknownTable
            | some (.known inner) => resolveExternal inner rest
      | _ => .ambiguous
termination_by _ path => path.length

/-- Well-formedness of a symbol table: names unique, declarations not
public, nested tables well-formed. An unmodeled nested table is unknown,
never silently well-formed; fuel exhaustion is likewise unknown. -/
def SymbolTable.verdict : Nat → SymbolTable → Verdict
  | 0, _ => .unknown
  | fuel + 1, ⟨entries, _⟩ =>
      if ¬ (entries.map SymbolEntry.name).Nodup then .reject
      else if entries.any (fun e =>
          e.kind == .declaration && e.visibility == .visPublic) then .reject
      else entries.foldr (fun e acc => Verdict.and acc
        (match e.table with
         | none => .accept
         | some .unknownTable => .unknown
         | some (.known inner) => inner.verdict fuel)) .accept

/-- A missing name rejects only when the table is known complete;
incompleteness is unknown, not absence. -/
theorem resolvePath_missing_complete {t : SymbolTable} {name : String}
    (h : t.matches name = []) (hc : t.complete = true) :
    resolvePath t [name] = .missing := by
  simp [resolvePath, resolvePathAux, h, hc]

theorem resolvePath_missing_incomplete {t : SymbolTable} {name : String}
    (h : t.matches name = []) (hc : t.complete = false) :
    resolvePath t [name] = .incomplete := by
  simp [resolvePath, resolvePathAux, h, hc]

/-- Crossing a private symbol never resolves, whatever lies inside. -/
theorem resolvePath_private_crossing {t : SymbolTable} {name : String}
    {e : SymbolEntry} {rest : List String} (hrest : rest ≠ [])
    (h : t.matches name = [e]) (hv : e.visibility = .visPrivate) :
    resolvePath t (name :: rest) = .privateCrossing := by
  cases rest with
  | nil => exact absurd rfl hrest
  | cons _ _ => simp [resolvePath, resolvePathAux, h, hv]

/-- External resolution of a non-public symbol never accepts. -/
theorem resolveExternal_nonpublic {t : SymbolTable} {name : String}
    {e : SymbolEntry} (h : t.matches name = [e])
    (hv : e.visibility ≠ .visPublic) :
    (resolveExternal t [name]).verdict = .reject := by
  simp [resolveExternal, h, hv, Resolution.verdict]

/-- Duplicate names are ambiguous: resolution does not pick a winner. -/
theorem resolvePath_duplicate_ambiguous {t : SymbolTable} {name : String}
    {e₁ e₂ : SymbolEntry} {es : List SymbolEntry}
    (h : t.matches name = e₁ :: e₂ :: es) :
    resolvePath t [name] = .ambiguous := by
  simp [resolvePath, resolvePathAux, h]

/-- A table with duplicate names is ill-formed. -/
theorem SymbolTable.verdict_duplicate {fuel : Nat}
    {entries : List SymbolEntry} {complete : Bool}
    (h : ¬ (entries.map SymbolEntry.name).Nodup) :
    (SymbolTable.mk entries complete).verdict (fuel + 1) = .reject := by
  simp [SymbolTable.verdict, h]

section Examples

private def funcEntry (name : String) (v : Visibility) : SymbolEntry :=
  ⟨name, v, .definition, none⟩

private def moduleTable : SymbolTable :=
  ⟨[funcEntry "nested_fn" .visNested, funcEntry "private_fn" .visPrivate], true⟩

private def rootTable : SymbolTable :=
  ⟨[⟨"mod", .visPublic, .definition, some (.known moduleTable)⟩,
    funcEntry "top_fn" .visPrivate], true⟩

/-- Nested visibility is reachable by path from within the visible IR. -/
example : resolvePath rootTable ["mod", "nested_fn"] =
    .resolvedDefinition := by simp [resolvePath, resolvePathAux, resolveExternal, rootTable, moduleTable, funcEntry, SymbolTable.matches]

/-- Private symbols do not cross their table boundary, including as the
leaf of a nested path; they resolve only from within their own table. -/
example : resolvePath rootTable ["mod", "private_fn"] =
    .privateCrossing := by simp [resolvePath, resolvePathAux, resolveExternal, rootTable, moduleTable, funcEntry, SymbolTable.matches]

example : resolvePath moduleTable ["private_fn"] =
    .resolvedDefinition := by simp [resolvePath, resolvePathAux, resolveExternal, rootTable, moduleTable, funcEntry, SymbolTable.matches]

example : resolveExternal rootTable ["mod", "nested_fn"] =
    .privateCrossing := by simp [resolvePath, resolvePathAux, resolveExternal, rootTable, moduleTable, funcEntry, SymbolTable.matches]

example : resolveExternal rootTable ["mod"] = .resolvedDefinition := by simp [resolvePath, resolvePathAux, resolveExternal, rootTable, moduleTable, funcEntry, SymbolTable.matches]

/-- The nearest table shadows outer tables: a name defined only outside
does not resolve from inside a nested table. -/
example : resolvePath moduleTable ["top_fn"] = .missing := by simp [resolvePath, resolvePathAux, resolveExternal, rootTable, moduleTable, funcEntry, SymbolTable.matches]

/-- An unmodeled nested table yields unknown, not missing. -/
example : resolvePath
    ⟨[⟨"opaque", .visPublic, .definition, some .unknownTable⟩], true⟩
    ["opaque", "anything"] = .unknownTable := by simp [resolvePath, resolvePathAux, resolveExternal, rootTable, moduleTable, funcEntry, SymbolTable.matches]

end Examples

#print axioms resolvePath_private_crossing
#print axioms resolveExternal_nonpublic
#print axioms SymbolTable.verdict_duplicate

end Essence
