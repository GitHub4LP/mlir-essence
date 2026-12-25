import Essence.Refinement

/-!
# Principal residual obligations

The port projection of a definition carries no internal constraint:
its whole-operation formula is `Formula.top`. The residual carries
the internal obligations of the unfolded graph as a structured
record — one named obligation per slot kind per internal operation,
at every depth — and the residual formula is their conjunction, so
a boundary instance is judged against what the body actually
declares. Naming the obligations, rather than folding them into an
anonymous formula, is what keeps each unknown traceable to the
slot kind and operation that produced it.

Slot satisfaction enters the residual by ground instantiation: an
internal operation instance is concrete, so its slot constraints
bind the carried terms the graph itself supplies, and instantiating
the self variable with the carried term yields a formula whose
evaluation is exactly the satisfaction check. Attribute values bind
by name and instantiate exactly. Port, region, and successor slots
bind by count, and count does not always determine the binding:
satisfaction accepts only when every feasible binding accepts and
rejects only when every feasible binding rejects. That unanimity
is not a Kleene connective — a split binding is `unknown`, where
conjunction would reject and disjunction would accept — so the
formula language carries it directly as the agreement
connective `Formula.agree`, whose fold over feasible bindings
is their unanimity, exact in all three values. Carrying the binding verdict in the
obligation record instead would freeze the oracle's answers at
derivation time; the connective keeps the opaque leaves under
the oracle that evaluates the residual. Segment-declared port
slots bind by their
declared sizes and instantiate exactly. An operation with no
declaration contributes a named opaque predicate, never `top`:
missing is unknown, and deciding that predicate is the oracle's
recorded responsibility, not the derivation's.

Conformance of counts, attribute presence, and channel
disjointness also enters, as one named obligation per component.
Those components are determinate judgments over the concrete
instance — no oracle, no binding choice beyond what the component
itself already quantifies — so each component verdict is carried
by a ground formula whose evaluation is that verdict in all three
values. Ground is the boundary: the formula records this body's
conformance, it does not parameterize conformance over boundary
instances the body does not contain. Discardable accounting is
presence only; a discardable value a caller judgment checks by
value remains that judgment's obligation, named there, not
discharged by accounting for its name here.

Typing coherence enters the same way, decomposed into its named
components — identity consistency, carried type terms, boundary
output types, and successor edge types — rather than as one
graph-level verdict. Those components are determinate over the
concrete graph, so ground carriage is exact in all three values:
a conflicting identity or mismatched successor edge rejects the
residual, and an unresolved type term stays `unknown`.

Structural shape and dominance enter decomposed as well, and
neither as its graph verdict under one leaf: duplicate
definitions and undefined uses are named graph obligations, each
region contributes its local shape obligation — graph-region
block count, duplicate block identities, successors naming
foreign blocks, unknown kind or missing declaration staying
`unknown` — and dominance contributes one use obligation per
operation, one reachability obligation per SSACFG block, an
unknown-kind scope obligation, and one boundary-output scope
obligation per output, with visibility computed exactly as the
dominance judgment computes it. The obligations are fuel-free:
a principal formula does not depend on an inspection budget.
Their conjunction therefore equals the structural or dominance
verdict exactly when that verdict is decided; at fuel too small
to reach a violation the verdict is `unknown` while the
obligations may already reject, and that asymmetry is the stated
exactness boundary, not a defect to hide by indexing the
residual by fuel.

Terminator and entry-predecessor discipline, region-kind
agreement, trait obligations, and context well-formedness enter
as named ground obligations as well. Each is determinate once
the context is fixed: trait obligations are Kleene implications
from recorded membership, judged under the ancestor chain the
graph nesting itself supplies, with the chain's incompleteness
at the body root carried exactly as the graph judgment carries
it, so an unrecorded trait with a violated obligation stays
`unknown` in the residual exactly as in the graph. The body
region's terminator exemption is not the definition's to
declare — it is the enclosing judgment's `NoTerminator` verdict
for the composite operation — so the residual is parameterized
by that verdict rather than defaulting it; nested regions take
the exemption from their enclosing operation's recorded trait,
as the graph judgment does. Region-kind agreement is the
instance judgment's own component, carried per operation;
a missing declaration contributes no region-kind obligation,
since no schema declares kinds to agree with, and its named
opaque obligation already blocks acceptance.

Region yield typing enters per declared forwarding edge, not as
one graph-level leaf. Each registry edge matching an internal
terminator contributes a drop-prefix obligation — the declared
prefix operands must be present — and one forwarding
obligation per declared target, named by parent, region index,
dropped count, and target, so a multi-target edge such as
`scf.condition` carries each target's obligation separately and
neither discharges the other. The conjunction of the named
yield obligations equals the yield verdict itself, in all three
values: an undetermined target stays `unknown`, a count or type
mismatch rejects, and no oracle decides either. Exactness here
is relative to the registry the graph judgment itself consumes.
A terminator with no declared edge contributes no yield
obligation, exactly as it contributes no yield verdict; its
forwarding obligation remains at the interface boundary, and
the residual does not manufacture one from its name.

Ground carriage also parameterizes over boundary instances:
a boundary assignment gives terms to the variables occurring in
the boundary types, instantiation substitutes it through the
body's carried terms, and the residual at that assignment is
the obligation record of the instantiated body. Variables that
occur only internally are outside the assignment's scope by
construction, so a boundary instance cannot decide an internal
unknown in the body's place; an unassigned boundary variable
stays unassigned, and its obligations stay `unknown` exactly
as ground carriage leaves them. The empty assignment recovers
the ground residual unchanged.

Internal variables — body variables that are not boundary
variables — are retained as named existential residuals, not
eliminated: the formula language has no existential connective,
so general elimination would manufacture acceptance or
rejection, and only equality-defined variables admit exact
elimination. A witness assigns the internal variables only,
the residual at a witness is re-derived from the instantiated
body, and boundary and internal assignments substitute
simultaneously over disjoint domains so neither captures the
other. Acceptance is existential over witnesses, rejection is
universal over witnesses, and the undecided middle stays
`unknown`. An equality-defined internal variable — one an
obligation defines by equality with a term not mentioning it —
is eliminated from the presented record by substitution, with
two-sided existential-acceptance and universal-rejection
equivalence over total environments agreeing on the boundary
variables. Totality is the principal semantics on both sides:
a retained variable denotes a carried term, so re-derivation
quantifies over total witnesses assigning ground terms to the
internal variables, as presentation quantifies over total
environments. Partial witnesses are one-sided approximations
— total existential acceptance implies partial, partial
universal rejection implies total, and total universal
rejection is strictly stronger, since the empty partial
witness leaves a doubly-constrained variable undecided while
every total witness rejects. The re-derived and presented
verdicts are identified obligation family by obligation
family below: ground families presented exactly under every
environment, formula families under silence on declared
constraint parameters, segmented bindings and counts exact
under every environment — the accepting size vectors are
finitely enumerated from the declaration and the instance
count, so the presented size-vector formula decodes a size
term exactly as re-derivation from the substituted instance
does — and ground recomputation
preserving decided verdicts, with structural shape
obligations recomputing identically. The trait family is
identified component by component: structure-only, segment,
same-type, elementwise, token, and placement components
preserve decided values or recompute identically without a
ground hypothesis, while same-shape, same-element, all-match,
and destination-style components preserve decided values under
ground carried types — substitution can otherwise create a
shaped encoding inside a known scalar constructor's parameters
and turn a decided view undecided, so the ground hypothesis is
part of the statement, not an artifact of the proof. The
structured-operation component is split out of the trait
conjunction: its memoized-indexing-maps cache is carried in
discardable attributes, where an unresolved term rejects as
malformed and a witness assigning a well-formed cache accepts,
so decided preservation fails for that component wholesale and
no ground hypothesis on carried types repairs it. With the
cache entries and the property and inherent terms ground the
memoized judgment is unchanged by instantiation exactly — cache
groundness alone is not sufficient, since the derived maps read
the index attributes — and with every carried term and typed
definition ground the whole structured component, and with it
the full trait conjunction, is identified.
Identification is a refinement statement per family, not a
definitional equality.

This is not yet the exact principal formula, and the gap is
stated rather than papered over. What is proved here is the
honest intermediate position: under a fuel-adequacy hypothesis
the use judgment refines the residual projection, the residual
projection refines the port projection, and both refinements
are strict in general. The parameterized residual is
presented as one schema whose boundary slots carry the
assignment variables themselves, instantiated by substitution
at a boundary assignment; equivalence with the family member
re-derived at that assignment waits on the remaining
obligation-family identifications named below. Renaming the
derived record apart from use-site names is discharged by
uniform shift. Identifying the renamed record with the record
derived from a renamed definition is exact for retained
variables — both retain the shifted internal variables, name
for name — and false syntactically in general, since the
derived boundary slots bind the conventional self variable
while the renamed record's bind the renamed self identity;
the obligation formulas are identified under corresponding
environments by the mixed renaming that shifts declared names
and fixes shifted carried variables, under the collision
condition — no shifted carried variable is a declared name —
whose necessity a counterexample fixes. The ground
obligations' frozen verdicts are invariant between the two
records for every family: conformance, typing, structural
shape, dominance, yield, entry-predecessor, terminator
discipline, region-kind agreement, and context obligations
derived from the renamed definition are the original record's,
undecided components included, because the shift's left inverse
turns decided-value preservation into equality in all three
values. The full trait conjunction, structured-operation
component included, is likewise invariant, component for
component and in all three values
(`Essence.ResidualTraitRename`): renaming creates no shaped
encoding and neither grounds nor ungrounds a term, so the
shaped, elementwise, all-match, destination-style, and token
components need no ground hypothesis under renaming, unlike
under substitution, and the structured component's
memoized-indexing-maps cache comparison decides only over
ground result terms, which renaming fixes, leaving unresolved
result terms `unknown` on both sides rather than agreeing or
disagreeing by variable name.

Fuel adequacy is part of the statement because the use judgment is
fuel-indexed and the residual is not: with fuel too small to reach
an internal operation, a structural violation, or a dominance
violation, the graph verdict is `unknown` while the residual may
already reject, and no refinement between a decided and an
undecided judgment in that direction is claimed. Adequacy is a
computable bound from the body's nesting depth
(`Essence.FuelAdequacy`): past it every fuel-indexed judgment is
stable, and a rejected structural or dominance obligation rejects
its judgment directly, so refinement at adequate fuel hypothesizes
only region-judgment decidedness — which fuel cannot discharge,
since an oracle may reject a missing-declaration opaque obligation
while the region judgment stays `unknown`.
-/

namespace Essence

/-- A formula that is `unknown` under every environment and
oracle: agreement of a rejection with an acceptance, which is
undecided by the agreement connective's own law. It records an
obligation the derivation cannot decide — duplicate declared
attribute names, for instance — without letting an
environment or an oracle decide it in the derivation's place.
An equality over a free parameter would not serve: a total
presentation environment assigns that parameter a ground term
and the equality would accept, manufacturing a decision the
derivation did not make. The obligation record names its
source. -/
def unknownFormula : Formula :=
  .agree .bot .top

theorem eval_unknownFormula_env (env : Nat → Option Term)
    (oracle : Oracle) :
    unknownFormula.eval env oracle = .unknown := by
  simp [unknownFormula, Formula.eval, Verdict.agree]

theorem eval_unknownFormula (oracle : Oracle) :
    unknownFormula.eval (fun _ => none) oracle = .unknown :=
  eval_unknownFormula_env _ oracle

/-- A ground formula carrying a determinate verdict: acceptance is
`top`, rejection is `bot`, and an undecided component is
`unknownFormula`, which no oracle decides in the derivation's
place. This is exact only for judgments already decided over the
concrete instance; it parameterizes nothing. -/
def verdictFormula : Verdict → Formula
  | .accept => .top
  | .reject => .bot
  | .unknown => unknownFormula

/-- Ground carriage is exact in all three values, under every
oracle: unknown neither collapses to rejection nor borrows
acceptance. -/
theorem eval_verdictFormula (oracle : Oracle) (v : Verdict) :
    (verdictFormula v).eval (fun _ => none) oracle = v := by
  cases v with
  | accept => rfl
  | reject => rfl
  | unknown => exact eval_unknownFormula oracle

/-- Ground carriage is exact under every environment, not only
the empty one: a presented ground obligation evaluates to its
frozen verdict however the presentation environment assigns
boundary and retained internal variables. Presentation therefore
neither decides an undecided ground component nor overturns a
decided one; deciding it is re-derivation's, after substitution
into the body. -/
theorem eval_verdictFormula_env (env : Nat → Option Term)
    (oracle : Oracle) (v : Verdict) :
    (verdictFormula v).eval env oracle = v := by
  cases v with
  | accept => rfl
  | reject => rfl
  | unknown => exact eval_unknownFormula_env env oracle

mutual

/-- Substitution by the empty environment is the identity:
unbound variables are left unchanged. -/
theorem Term.subst_none : ∀ t : Term,
    t.subst (fun _ => none) = t
  | .ctor s id ps => by
      simp only [Term.subst]
      rw [Term.subst_none_list ps]
  | .var _ => by simp [Term.subst]
  | .int _ => by simp [Term.subst]
  | .str _ => by simp [Term.subst]

theorem Term.subst_none_list : ∀ ps : List Term,
    ps.map (Term.subst (fun _ => none)) = ps
  | [] => rfl
  | t :: ts => by
      simp [Term.subst_none t, Term.subst_none_list ts]

end

/-- Instantiate a slot constraint at the term the instance carries:
the self variable is substituted by the carried term, so the
result is a formula over the remaining free parameters only. -/
def Formula.instantiate (term : Term) : Formula → Formula
  | .top => .top
  | .bot => .bot
  | .eq lhs rhs =>
      .eq (lhs.subst (Satisfaction.selfEnv term))
        (rhs.subst (Satisfaction.selfEnv term))
  | .check pred arg =>
      .check pred (arg.subst (Satisfaction.selfEnv term))
  | .opaque pred => .opaque pred
  | .and lhs rhs =>
      .and (lhs.instantiate term) (rhs.instantiate term)
  | .or lhs rhs =>
      .or (lhs.instantiate term) (rhs.instantiate term)
  | .not inner => .not (inner.instantiate term)
  | .agree lhs rhs =>
      .agree (lhs.instantiate term) (rhs.instantiate term)

/-- Ground instantiation is exact: evaluating the instantiated
constraint under the empty environment is the satisfaction check
of the carried term against the constraint. No verdict is gained
or lost by moving the binding from the environment into the
formula. -/
theorem Formula.eval_instantiate (oracle : Oracle) (term : Term) :
    ∀ f : Formula,
      (f.instantiate term).eval (fun _ => none) oracle =
        Satisfaction.termVerdict oracle f term
  | .top => rfl
  | .bot => rfl
  | .eq lhs rhs => by
      simp [Formula.instantiate, Formula.eval,
        Satisfaction.termVerdict, Term.subst_none]
  | .check pred arg => by
      simp [Formula.instantiate, Formula.eval,
        Satisfaction.termVerdict, Term.subst_none]
  | .opaque _ => rfl
  | .and lhs rhs => by
      simp [Formula.instantiate, Formula.eval,
        Satisfaction.termVerdict,
        Formula.eval_instantiate oracle term lhs,
        Formula.eval_instantiate oracle term rhs]
  | .or lhs rhs => by
      simp [Formula.instantiate, Formula.eval,
        Satisfaction.termVerdict,
        Formula.eval_instantiate oracle term lhs,
        Formula.eval_instantiate oracle term rhs]
  | .not inner => by
      simp [Formula.instantiate, Formula.eval,
        Satisfaction.termVerdict,
        Formula.eval_instantiate oracle term inner]
  | .agree lhs rhs => by
      simp [Formula.instantiate, Formula.eval,
        Satisfaction.termVerdict,
        Formula.eval_instantiate oracle term lhs,
        Formula.eval_instantiate oracle term rhs]

/-- The conjunction formula over a list of obligation formulas. -/
def andFormula (fs : List Formula) : Formula :=
  fs.foldr Formula.and .top

theorem eval_andFormula (oracle : Oracle) (fs : List Formula) :
    (andFormula fs).eval (fun _ => none) oracle =
      allVerdict (fs.map (fun f => f.eval (fun _ => none) oracle)) := by
  induction fs with
  | nil => simp [andFormula, Formula.eval, allVerdict]
  | cons f fs ih =>
      simp only [andFormula, List.foldr_cons, Formula.eval,
        List.map_cons, allVerdict] at ih ⊢
      rw [ih]

/-- Feasible-binding formulas, mirroring `slotBindingVerdicts`
binding for binding: each feasible binding contributes the
conjunction of its per-item check formulas. The check is supplied
as a formula so the binding structure is shared by port, region,
and successor slots, as the verdict structure already is. -/
def slotBindingFormulas {α β : Type} (arityOf : α → SlotArity)
    (check : α → β → Formula) : List α → List β → List Formula
  | [], [] => [.top]
  | [], _ :: _ => []
  | slot :: rest, items =>
      match arityOf slot with
      | .single =>
          match items with
          | [] => []
          | r :: rs =>
              (slotBindingFormulas arityOf check rest rs).map
                (Formula.and (check slot r))
      | .optional =>
          slotBindingFormulas arityOf check rest items ++
            match items with
            | [] => []
            | r :: rs =>
                (slotBindingFormulas arityOf check rest rs).map
                  (Formula.and (check slot r))
      | .variadic =>
          (List.range (items.length + 1)).flatMap (fun k =>
            (slotBindingFormulas arityOf check rest
              (items.drop k)).map
              (Formula.and
                (andFormula ((items.take k).map (check slot)))))
      | .variadicOfVariadic _ =>
          (List.range (items.length + 1)).flatMap (fun k =>
            (slotBindingFormulas arityOf check rest
              (items.drop k)).map
              (Formula.and
                (andFormula ((items.take k).map (check slot)))))

/-- Evaluating the binding formulas yields the binding verdicts,
binding for binding, whenever each check formula evaluates to its
check verdict. The formula enumeration neither adds nor drops a
feasible binding. -/
theorem slotBindingFormulas_eval {α β : Type}
    {arityOf : α → SlotArity} {checkF : α → β → Formula}
    {checkV : α → β → Verdict} {oracle : Oracle}
    (hcheck : ∀ slot item,
      (checkF slot item).eval (fun _ => none) oracle =
        checkV slot item) :
    ∀ (slots : List α) (items : List β),
      (slotBindingFormulas arityOf checkF slots items).map
          (fun f => f.eval (fun _ => none) oracle) =
        slotBindingVerdicts arityOf checkV slots items := by
  intro slots
  induction slots with
  | nil =>
      intro items
      cases items <;> rfl
  | cons slot rest ih =>
      intro items
      cases harity : arityOf slot with
      | single =>
          cases items with
          | nil =>
              simp [slotBindingFormulas, slotBindingVerdicts, harity]
          | cons r rs =>
              simp only [slotBindingFormulas, slotBindingVerdicts,
                harity]
              rw [← ih rs, List.map_map, List.map_map]
              apply List.map_congr_left
              intro f _
              simp [Formula.eval, hcheck]
      | optional =>
          cases items with
          | nil =>
              simp [slotBindingFormulas, slotBindingVerdicts, harity,
                ih]
          | cons r rs =>
              simp only [slotBindingFormulas, slotBindingVerdicts,
                harity]
              rw [List.map_append, ih (r :: rs)]
              congr 1
              rw [← ih rs, List.map_map, List.map_map]
              apply List.map_congr_left
              intro f _
              simp [Formula.eval, hcheck]
      | variadic =>
          simp only [slotBindingFormulas, slotBindingVerdicts, harity,
            List.map_flatMap]
          apply List.flatMap_congr
          intro k _
          rw [← ih (items.drop k), List.map_map, List.map_map]
          apply List.map_congr_left
          intro f _
          simp only [Function.comp_apply, Formula.eval,
            eval_andFormula, List.map_map]
          show (allVerdict ((items.take k).map
              (fun item => (checkF slot item).eval
                (fun _ => none) oracle))).and
              (f.eval (fun _ => none) oracle) =
            (allVerdict ((items.take k).map (checkV slot))).and
              (f.eval (fun _ => none) oracle)
          congr 2
          apply List.map_congr_left
          intro item _
          exact hcheck slot item
      | variadicOfVariadic n =>
          simp only [slotBindingFormulas, slotBindingVerdicts, harity,
            List.map_flatMap]
          apply List.flatMap_congr
          intro k _
          rw [← ih (items.drop k), List.map_map, List.map_map]
          apply List.map_congr_left
          intro f _
          simp only [Function.comp_apply, Formula.eval,
            eval_andFormula, List.map_map]
          show (allVerdict ((items.take k).map
              (fun item => (checkF slot item).eval
                (fun _ => none) oracle))).and
              (f.eval (fun _ => none) oracle) =
            (allVerdict ((items.take k).map (checkV slot))).and
              (f.eval (fun _ => none) oracle)
          congr 2
          apply List.map_congr_left
          intro item _
          exact hcheck slot item

/-- The residual formula for count-bound slots: agreement
folded over feasible bindings, which is their unanimity. Evaluation is exactly the binding
verdict, in all three values: a split binding stays `unknown`,
neither accepted on one binding nor rejected on another, and no
feasible binding rejects. -/
def bindingResidual {α β : Type} (arityOf : α → SlotArity)
    (check : α → β → Formula) (slots : List α)
    (items : List β) : Formula :=
  match slotBindingFormulas arityOf check slots items with
  | [] => .bot
  | f :: fs => fs.foldl Formula.agree f

/-- Evaluating an agreement fold is folding agreement over the
evaluations: the connective neither gains nor loses a verdict
under evaluation. -/
theorem eval_foldl_agree (env : Nat → Option Term)
    (oracle : Oracle) :
    ∀ (fs : List Formula) (init : Formula),
      (fs.foldl Formula.agree init).eval env oracle =
        (fs.map (Formula.eval env oracle)).foldl Verdict.agree
          (init.eval env oracle)
  | [], _ => rfl
  | f :: fs, init => by
      simp only [List.foldl_cons, List.map_cons]
      rw [eval_foldl_agree env oracle fs (Formula.agree init f)]
      rfl

/-- Binding carriage is exact: the residual evaluates to the
binding verdict itself, under every oracle. The split-binding
over-acceptance of a Kleene disjunction does not arise, and no
rejection is manufactured. -/
theorem bindingResidual_eval {α β : Type}
    {arityOf : α → SlotArity} {checkF : α → β → Formula}
    {checkV : α → β → Verdict} {oracle : Oracle}
    (hcheck : ∀ slot item,
      (checkF slot item).eval (fun _ => none) oracle =
        checkV slot item)
    (slots : List α) (items : List β) :
    (bindingResidual arityOf checkF slots items).eval
        (fun _ => none) oracle =
      bindingsVerdict
        (slotBindingVerdicts arityOf checkV slots items) := by
  unfold bindingResidual
  cases hforms : slotBindingFormulas arityOf checkF slots items with
  | nil =>
      have hmap := slotBindingFormulas_eval (arityOf := arityOf)
        hcheck slots items
      rw [hforms] at hmap
      simp only [List.map_nil] at hmap
      rw [← hmap]
      rfl
  | cons f fs =>
      rw [eval_foldl_agree, Verdict.foldl_agree_eq_unanimous]
      have hmap := slotBindingFormulas_eval (arityOf := arityOf)
        hcheck slots items
      rw [hforms] at hmap
      simp only [List.map_cons] at hmap
      rw [← hmap]
      rfl

theorem bindingResidual_reject_iff {α β : Type}
    {arityOf : α → SlotArity} {checkF : α → β → Formula}
    {checkV : α → β → Verdict} {oracle : Oracle}
    (hcheck : ∀ slot item,
      (checkF slot item).eval (fun _ => none) oracle =
        checkV slot item)
    (slots : List α) (items : List β) :
    (bindingResidual arityOf checkF slots items).eval
        (fun _ => none) oracle = .reject ↔
      bindingsVerdict
          (slotBindingVerdicts arityOf checkV slots items) =
        .reject := by
  rw [bindingResidual_eval hcheck slots items]

theorem bindingResidual_accept_of_bindingsVerdict {α β : Type}
    {arityOf : α → SlotArity} {checkF : α → β → Formula}
    {checkV : α → β → Verdict} {oracle : Oracle}
    (hcheck : ∀ slot item,
      (checkF slot item).eval (fun _ => none) oracle =
        checkV slot item)
    (slots : List α) (items : List β)
    (h : bindingsVerdict
        (slotBindingVerdicts arityOf checkV slots items) =
      .accept) :
    (bindingResidual arityOf checkF slots items).eval
        (fun _ => none) oracle = .accept := by
  rw [bindingResidual_eval hcheck slots items, h]

/-- Attribute-value residual: present values instantiate their
declared slot constraints by name. Duplicate declared names make
binding ambiguous and contribute `unknownFormula`, mirroring
satisfaction; a present name with no declared slot contributes
`bot`, since no constraint governs it and accepting it would drop
it silently. Absent slots contribute nothing; presence is
conformance, which remains outside the residual. -/
def attrResidual (slots : List AttrSlot)
    (present : List (String × Term)) : Formula :=
  if ¬ (slots.map AttrSlot.name).Nodup then unknownFormula
  else andFormula (present.map (fun p =>
    match slots.find? (fun s => s.name = p.1) with
    | none => .bot
    | some slot => slot.constraint.instantiate p.2))

/-- Attribute instantiation is exact: the residual evaluates to
the attribute-value satisfaction verdict, in all three values. -/
theorem eval_attrResidual (oracle : Oracle)
    (slots : List AttrSlot) (present : List (String × Term)) :
    (attrResidual slots present).eval (fun _ => none) oracle =
      Satisfaction.attrValuesVerdict oracle slots present := by
  unfold attrResidual Satisfaction.attrValuesVerdict
  by_cases hdup : ¬ (slots.map AttrSlot.name).Nodup
  · simp [hdup, eval_unknownFormula]
  · simp only [hdup, if_false]
    rw [eval_andFormula, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    cases hfind : slots.find? (fun s => s.name = p.1) with
    | none => simp [hfind, Formula.eval]
    | some slot =>
        simp [hfind, Formula.eval_instantiate]

/-- One bound port value as a check formula: the slot constraint
instantiated at the carried type, or `unknownFormula` when no type
is carried — definedness and scope are structural and dominance
judgments, and this obligation neither borrows their rejections
nor invents a type. -/
def portFormula (slot : PortSlot) : Option Term → Formula
  | none => unknownFormula
  | some term => slot.constraint.instantiate term

theorem eval_portFormula (oracle : Oracle) (slot : PortSlot)
    (term : Option Term) :
    (portFormula slot term).eval (fun _ => none) oracle =
      Satisfaction.portCheck oracle slot term := by
  cases term with
  | none => exact eval_unknownFormula oracle
  | some term => exact Formula.eval_instantiate oracle term _

/-- The disjunction verdict of a list: acceptance of one
alternative accepts, rejection of every alternative rejects, and
anything else is undecided. -/
def anyVerdict : List Verdict → Verdict
  | [] => .reject
  | v :: vs => Verdict.or v (anyVerdict vs)

theorem anyVerdict_accept_iff {vs : List Verdict} :
    anyVerdict vs = .accept ↔ .accept ∈ vs := by
  induction vs with
  | nil => simp [anyVerdict]
  | cons v vs ih =>
      simp only [anyVerdict, List.mem_cons, Verdict.or_accept_iff,
        ih]
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr h

theorem anyVerdict_reject_iff {vs : List Verdict} :
    anyVerdict vs = .reject ↔ ∀ v ∈ vs, v = .reject := by
  induction vs with
  | nil => simp [anyVerdict]
  | cons v vs ih =>
      simp only [anyVerdict, List.mem_cons, Verdict.or_reject_iff,
        ih]
      constructor
      · rintro ⟨rfl, h⟩ x (rfl | hx)
        · rfl
        · exact h x hx
      · intro h
        exact ⟨h v (Or.inl rfl),
          fun x hx => h x (Or.inr hx)⟩

theorem anyVerdict_eq_unknown_of {vs : List Verdict}
    (hno : ∀ v ∈ vs, v ≠ .accept) (hmem : .unknown ∈ vs) :
    anyVerdict vs = .unknown := by
  cases h : anyVerdict vs with
  | accept =>
      exact absurd (anyVerdict_accept_iff.mp h)
        (fun hmem' => hno .accept hmem' rfl)
  | reject =>
      have := anyVerdict_reject_iff.mp h .unknown hmem
      simp at this
  | unknown => rfl

/-- The disjunction formula over a list of obligation formulas. -/
def orFormula (fs : List Formula) : Formula :=
  fs.foldr Formula.or .bot

theorem eval_orFormula_env (env : Nat → Option Term)
    (oracle : Oracle) (fs : List Formula) :
    (orFormula fs).eval env oracle =
      anyVerdict (fs.map (fun f => f.eval env oracle)) := by
  induction fs with
  | nil => simp [orFormula, Formula.eval, anyVerdict]
  | cons f fs ih =>
      simp only [orFormula, List.foldr_cons, Formula.eval,
        List.map_cons, anyVerdict] at ih ⊢
      rw [ih]

/-- Every size vector of a given length whose entries lie between
zero and the actual count. A size vector the binding verdict
accepts is among them: its length is the declared slot count, its
entries are non-negative, and they sum to the actual count, so no
entry exceeds it. The accepting vectors are therefore finitely
enumerable from the declaration and the instance count alone,
which is what lets a residual obligation state the segmented
binding as a formula over the size term instead of freezing the
verdict of a size term it cannot yet decode. -/
def sizeVectors : Nat → Nat → List (List Int)
  | 0, _ => [[]]
  | n + 1, actual =>
      (List.range (actual + 1)).flatMap (fun k : Nat =>
        (sizeVectors n actual).map (fun s => (k : Int) :: s))

theorem mem_sizeVectors {n actual : Nat} {s : List Int} :
    s ∈ sizeVectors n actual ↔
      s.length = n ∧ ∀ x ∈ s, 0 ≤ x ∧ x ≤ (actual : Int) := by
  induction n generalizing s with
  | zero =>
      cases s with
      | nil => simp [sizeVectors]
      | cons x xs => simp [sizeVectors]
  | succ n ih =>
      constructor
      · intro h
        simp only [sizeVectors, List.mem_flatMap, List.mem_range,
          List.mem_map] at h
        obtain ⟨k, hk, s', hs', rfl⟩ := h
        obtain ⟨hlen, hbound⟩ := ih.mp hs'
        refine ⟨by simp [hlen], fun x hx => ?_⟩
        cases hx with
        | head =>
            refine ⟨by positivity, ?_⟩
            exact_mod_cast Nat.le_of_lt_succ hk
        | tail _ hx => exact hbound x hx
      · intro h
        obtain ⟨hlen, hbound⟩ := h
        cases s with
        | nil => simp at hlen
        | cons x xs =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            have hx := hbound x (by simp)
            have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ (actual : Int) :=
              fun y hy => hbound y (List.mem_cons_of_mem x hy)
            obtain ⟨k, hk⟩ : ∃ k : Nat, x = (k : Int) :=
              ⟨x.toNat, by omega⟩
            subst hk
            simp only [sizeVectors, List.mem_flatMap,
              List.mem_range, List.mem_map]
            exact ⟨k, by exact_mod_cast
              Int.lt_add_one_of_le hx.2, xs,
              ih.mpr ⟨hlen, hxs⟩, rfl⟩

/-- The dense i32 array term carrying a size vector: the one
encoding `segmentSizes?` decodes. -/
def segmentTerm (sizes : List Int) : Term :=
  .ctor .attr denseI32ArrayId (sizes.map Term.int)

theorem segmentTerm_isGround (sizes : List Int) :
    (segmentTerm sizes).isGround = true := by
  simp [segmentTerm, Term.isGround]

theorem segmentSizes?_segmentTerm (sizes : List Int) :
    segmentSizes? (segmentTerm sizes) = some sizes := by
  simp [segmentTerm, segmentSizes?, intParams?_map_int]

theorem segmentTerm_of_segmentSizes? {t : Term} {sizes : List Int}
    (h : segmentSizes? t = some sizes) : t = segmentTerm sizes := by
  cases t with
  | ctor sort id params =>
      cases sort with
      | type => simp [segmentSizes?] at h
      | prop => simp [segmentSizes?] at h
      | affine => simp [segmentSizes?] at h
      | symbolRef => simp [segmentSizes?] at h
      | attr =>
      simp only [segmentSizes?] at h
      by_cases hid : id = denseI32ArrayId
      · rw [if_pos hid] at h
        have hparams : params = sizes.map Term.int := by
          induction params generalizing sizes with
          | nil =>
              cases sizes with
              | nil => rfl
              | cons n rest => simp [intParams?] at h
          | cons p ps ih =>
              cases p with
              | int n =>
                  cases sizes with
                  | nil => simp [intParams?] at h
                  | cons m rest =>
                      simp only [intParams?, Option.map_eq_some_iff]
                        at h
                      obtain ⟨rest', hrest, hcons⟩ := h
                      cases hcons
                      simp [ih hrest]
              | ctor s i qs => simp [intParams?] at h
              | var v => simp [intParams?] at h
              | str s => simp [intParams?] at h
        simp [segmentTerm, hid, hparams]
      · rw [if_neg hid] at h
        simp at h
  | var v => simp [segmentSizes?] at h
  | int n => simp [segmentSizes?] at h
  | str s => simp [segmentSizes?] at h

theorem eq_of_beq_segmentTerm {t : Term} {sizes : List Int}
    (h : Term.beq t (segmentTerm sizes) = true) :
    t = segmentTerm sizes := by
  have hdec : segmentSizes? t = some sizes := by
    cases t with
    | ctor sort id params =>
        simp only [segmentTerm, Term.beq, Bool.and_eq_true,
          beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hps⟩ := h
        show (if TermSort.attr = TermSort.attr then
            intParams? params else none) = some sizes
        rw [if_pos rfl]
        induction params generalizing sizes with
        | nil =>
            cases sizes with
            | nil => rfl
            | cons n rest => simp [Term.beqList] at hps
        | cons p ps ih =>
            cases sizes with
            | nil => simp [Term.beqList] at hps
            | cons n rest =>
                simp only [List.map_cons, Term.beqList,
                  Bool.and_eq_true] at hps
                cases p with
                | int m =>
                    simp only [Term.beq, beq_iff_eq] at hps
                    obtain ⟨rfl, hps⟩ := hps
                    simp only [intParams?, Option.map_eq_some_iff]
                    exact ⟨rest, ih hps, rfl⟩
                | ctor s i qs => simp [Term.beq] at hps
                | var v => simp [Term.beq] at hps
                | str s => simp [Term.beq] at hps
    | var v => simp [segmentTerm, Term.beq] at h
    | int n => simp [segmentTerm, Term.beq] at h
    | str s => simp [segmentTerm, Term.beq] at h
  exact segmentTerm_of_segmentSizes? hdec

/-- The binding verdict over segment sizes is decided: length,
sum, and per-slot fit are all determinate once sizes are given,
so `unknown` never arises from it. -/
theorem segmentBindingVerdict_ne_unknown
    (arities : List SlotArity) (sizes : List Int) (actual : Nat) :
    segmentBindingVerdict arities sizes actual ≠ .unknown := by
  unfold segmentBindingVerdict
  by_cases h1 : sizes.length ≠ arities.length
  · rw [if_pos h1]; simp
  · rw [if_neg h1]
    by_cases h2 : sizes.sum ≠ (actual : Int)
    · rw [if_pos h2]; simp
    · rw [if_neg h2]
      by_cases h3 : (arities.zip sizes).all
          (fun p => segmentSizeFits p.1 p.2) = true
      · rw [if_pos h3]; simp
      · rw [if_neg h3]; simp

/-- An accepting size vector is finitely enumerated: length is
the slot count and every entry lies between zero and the actual
count. -/
theorem mem_sizeVectors_of_binding_accept
    {arities : List SlotArity} {sizes : List Int} {actual : Nat}
    (h : segmentBindingVerdict arities sizes actual = .accept) :
    sizes ∈ sizeVectors arities.length actual := by
  unfold segmentBindingVerdict at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i hlen hsum hfit
        rw [mem_sizeVectors]
        have hnonneg : ∀ x ∈ sizes, 0 ≤ x := by
          intro x hx
          obtain ⟨arity, harity⟩ :
              ∃ arity, (arity, x) ∈ arities.zip sizes := by
            have hlen' : sizes.length = arities.length := by
              omega
            obtain ⟨i, hi, hget⟩ :=
              List.mem_iff_getElem.mp hx
            have hi' : i < arities.length := by omega
            refine ⟨arities[i]'hi', ?_⟩
            have hzip : (arities.zip sizes)[i]'(by
                rw [List.length_zip]; omega) =
                (arities[i]'hi', x) := by
              rw [List.getElem_zip]
              simp [hget]
            rw [← hzip]
            exact List.getElem_mem _
          have hfitx := List.all_eq_true.mp hfit _ harity
          cases arity <;> simp [segmentSizeFits] at hfitx ⊢ <;>
            omega
        refine ⟨by omega, fun x hx => ⟨hnonneg x hx, ?_⟩⟩
        have hle : x ≤ sizes.sum :=
          List.single_le_sum (x := x)
            (fun y hy => hnonneg y hy) hx
        omega
      · simp at h

/-- Equality against a carried size vector, evaluated: undecided
while the size term is not ground under the environment, decided
by identity once it is. -/
theorem eval_eq_segmentTerm (env : Nat → Option Term)
    (oracle : Oracle) (term : Term) (sizes : List Int) :
    (Formula.eq term (segmentTerm sizes)).eval env oracle =
      if !(term.subst env).isGround then .unknown
      else if (term.subst env).beq (segmentTerm sizes)
        then .accept else .reject := by
  simp only [Formula.eval, Term.subst_ground env _
    (segmentTerm_isGround sizes), segmentTerm_isGround,
    Bool.and_true]
  by_cases hg : (term.subst env).isGround = true <;>
    simp [hg]

/-- The groundness guard: rejection once the size term is ground,
undecided while it is not. Disjoined with the size-vector
alternatives it keeps an undecided size term undecided even where
every alternative's check rejects — Kleene conjunction inside an
alternative would otherwise manufacture that rejection. -/
theorem eval_not_eq_self (env : Nat → Option Term)
    (oracle : Oracle) (term : Term) :
    (Formula.not (.eq term term)).eval env oracle =
      if (term.subst env).isGround then .reject else .unknown := by
  simp only [Formula.eval]
  by_cases hg : (term.subst env).isGround = true
  · rw [if_pos hg, if_pos (by simp [hg]),
      if_pos (Term.beq_refl _)]
    rfl
  · have hg' : (term.subst env).isGround = false := by
      cases h : (term.subst env).isGround with
      | false => rfl
      | true => exact absurd h hg
    rw [if_neg (by simp [hg']), if_neg (by simp [hg'])]
    rfl

/-- The segmented binding as a formula over the size term: the
groundness guard, or one alternative per finitely enumerated
accepting size vector, each alternative identifying the size
term with that vector and carrying the check the binding
determines. A non-ground size term is not frozen at `unknown`:
the environment that grounds it decides the formula exactly as
re-derivation from the substituted instance decides, and an
environment that does not ground it leaves it `unknown`. -/
def segmentSizesFormula (arities : List SlotArity) (actual : Nat)
    (term : Term) (check : List Int → Formula) : Formula :=
  .or (.not (.eq term term))
    (orFormula (((sizeVectors arities.length actual).filter
      (fun sizes =>
        segmentBindingVerdict arities sizes actual == .accept)).map
      (fun sizes =>
        .and (.eq term (segmentTerm sizes)) (check sizes))))

/-- The size-vector formula evaluates exactly as the segmented
judgment over the substituted size term, in all three values and
under every environment: undecided while the term is not ground,
rejection for an undecodable or non-fitting ground term, and the
determined check otherwise. Presentation and re-derivation of a
segmented binding therefore agree without a gap hypothesis. -/
theorem segmentSizesFormula_eval {env : Nat → Option Term}
    {oracle : Oracle} {arities : List SlotArity} {actual : Nat}
    {term : Term} {checkF : List Int → Formula}
    {checkV : List Int → Verdict}
    (hcheck : ∀ sizes, (checkF sizes).eval env oracle =
      checkV sizes) :
    (segmentSizesFormula arities actual term checkF).eval
        env oracle =
      if !(term.subst env).isGround then .unknown
      else match segmentSizes? (term.subst env) with
        | none => .reject
        | some sizes =>
            match segmentBindingVerdict arities sizes actual with
            | .accept => checkV sizes
            | .reject => .reject
            | .unknown => .unknown := by
  have hdisj : ∀ sizes ∈ (sizeVectors arities.length
        actual).filter (fun sizes =>
          segmentBindingVerdict arities sizes actual == .accept),
      (Formula.and (.eq term (segmentTerm sizes))
          (checkF sizes)).eval env oracle =
        Verdict.and
          (if !(term.subst env).isGround then .unknown
           else if (term.subst env).beq (segmentTerm sizes)
             then .accept else .reject)
          (checkV sizes) := by
    intro sizes _
    show Verdict.and
        ((Formula.eq term (segmentTerm sizes)).eval env oracle)
        ((checkF sizes).eval env oracle) = _
    rw [eval_eq_segmentTerm, hcheck]
  unfold segmentSizesFormula
  rw [Formula.eval, eval_not_eq_self, eval_orFormula_env,
    List.map_map]
  rw [show ((fun f => Formula.eval env oracle f) ∘
        fun sizes => Formula.and (.eq term (segmentTerm sizes))
          (checkF sizes)) =
      fun sizes => (Formula.and (.eq term (segmentTerm sizes))
        (checkF sizes)).eval env oracle from rfl]
  by_cases hg : (term.subst env).isGround = true
  · rw [if_pos hg, if_neg (by simp [hg])]
    have hor : Verdict.or .reject
        (anyVerdict (((sizeVectors arities.length actual).filter
          (fun sizes => segmentBindingVerdict arities sizes
            actual == .accept)).map
          (fun sizes => (Formula.and
            (.eq term (segmentTerm sizes))
            (checkF sizes)).eval env oracle))) =
        anyVerdict (((sizeVectors arities.length actual).filter
          (fun sizes => segmentBindingVerdict arities sizes
            actual == .accept)).map
          (fun sizes => (Formula.and
            (.eq term (segmentTerm sizes))
            (checkF sizes)).eval env oracle)) := by
      cases anyVerdict _ <;> rfl
    rw [hor]
    cases hdec : segmentSizes? (term.subst env) with
    | none =>
        apply anyVerdict_reject_iff.mpr
        intro v hv
        obtain ⟨sizes, hsizes, rfl⟩ := List.mem_map.mp hv
        rw [hdisj sizes hsizes, if_neg (by simp [hg]),
          if_neg (fun hb => by
            rw [eq_of_beq_segmentTerm hb,
              segmentSizes?_segmentTerm] at hdec
            simp at hdec)]
        rfl
    | some sizes =>
        have hterm : term.subst env = segmentTerm sizes :=
          segmentTerm_of_segmentSizes? hdec
        show _ = match segmentBindingVerdict arities sizes
            actual with
          | .accept => checkV sizes
          | .reject => .reject
          | .unknown => .unknown
        cases hbind : segmentBindingVerdict arities sizes actual with
        | accept =>
            have hmem : sizes ∈ (sizeVectors arities.length
                actual).filter (fun sizes =>
                  segmentBindingVerdict arities sizes actual ==
                    .accept) := by
              rw [List.mem_filter]
              exact ⟨mem_sizeVectors_of_binding_accept hbind,
                by simp [hbind]⟩
            have hval : ∀ s ∈ (sizeVectors arities.length
                  actual).filter (fun sizes =>
                    segmentBindingVerdict arities sizes actual ==
                      .accept),
                (Formula.and (.eq term (segmentTerm s))
                    (checkF s)).eval env oracle =
                  if s = sizes then checkV sizes else .reject := by
              intro s hs
              rw [hdisj s hs, if_neg (by simp [hg])]
              by_cases hsizes : s = sizes
              · subst hsizes
                rw [if_pos (by rw [hterm]; exact Term.beq_refl _),
                  if_pos rfl]
                cases hcv : checkV s <;> rfl
              · rw [if_neg (fun hb => hsizes (by
                  have heq := eq_of_beq_segmentTerm hb
                  rw [hterm] at heq
                  have hdec := congrArg segmentSizes? heq
                  simp [segmentSizes?_segmentTerm] at hdec
                  exact hdec.symm)), if_neg hsizes]
                rfl
            cases hcheckv : checkV sizes with
            | accept =>
                change _ = Verdict.accept
                apply anyVerdict_accept_iff.mpr
                rw [List.mem_map]
                exact ⟨sizes, hmem, by
                  rw [hval sizes hmem, if_pos rfl, hcheckv]⟩
            | reject =>
                change _ = Verdict.reject
                apply anyVerdict_reject_iff.mpr
                intro v hv
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
                rw [hval s hs]
                by_cases hsizes : s = sizes
                · rw [if_pos hsizes, hcheckv]
                · rw [if_neg hsizes]
            | unknown =>
                change _ = Verdict.unknown
                apply anyVerdict_eq_unknown_of
                · intro v hv
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
                  rw [hval s hs]
                  by_cases hsizes : s = sizes
                  · rw [if_pos hsizes, hcheckv]
                    simp
                  · rw [if_neg hsizes]
                    simp
                · rw [List.mem_map]
                  exact ⟨sizes, hmem, by
                    rw [hval sizes hmem, if_pos rfl, hcheckv]⟩
        | reject =>
            apply anyVerdict_reject_iff.mpr
            intro v hv
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
            rw [hdisj s hs, if_neg (by simp [hg]),
              if_neg (fun hb => by
                have hseq : s = sizes := by
                  have heq := eq_of_beq_segmentTerm hb
                  rw [hterm] at heq
                  have hdec := congrArg segmentSizes? heq
                  simp [segmentSizes?_segmentTerm] at hdec
                  exact hdec.symm
                subst hseq
                rw [List.mem_filter] at hs
                simp [hbind] at hs)]
            rfl
        | unknown =>
            exact absurd hbind
              (segmentBindingVerdict_ne_unknown arities sizes
                actual)
  · have hg' : (term.subst env).isGround = false := by
      cases h : (term.subst env).isGround with
      | false => rfl
      | true => exact absurd h hg
    rw [if_neg (by simp [hg']), if_pos (by simp [hg'])]
    have hno : anyVerdict (((sizeVectors arities.length
          actual).filter (fun sizes =>
            segmentBindingVerdict arities sizes actual ==
              .accept)).map
          (fun sizes => (Formula.and
            (.eq term (segmentTerm sizes))
            (checkF sizes)).eval env oracle)) ≠ .accept := by
      intro hacc
      obtain ⟨s, hs, hval⟩ :=
        List.mem_map.mp (anyVerdict_accept_iff.mp hacc)
      rw [hdisj s hs, if_pos (by simp [hg'])] at hval
      have hne : Verdict.and .unknown (checkV s) ≠ .accept := by
        cases checkV s <;> decide
      exact hne hval
    cases h_any : anyVerdict (((sizeVectors arities.length
          actual).filter (fun sizes =>
            segmentBindingVerdict arities sizes actual ==
              .accept)).map
          (fun sizes => (Formula.and
            (.eq term (segmentTerm sizes))
            (checkF sizes)).eval env oracle)) with
    | accept => exact absurd h_any hno
    | reject => rfl
    | unknown => rfl

/-- Port-slot residual under declared segment sizes, mirroring
`Satisfaction.segmentedPortsVerdict` branch for branch: sizes
determine the binding, so each slot's constraint instantiates over
its declared run; missing or duplicated sizes contribute `bot`,
and a single size term contributes the size-vector formula, which
decides exactly as the substituted instance decides rather than
freezing at `unknown` while the term is not ground. Without the
declared segment slot, the count-bound binding agreement
applies. -/
def segmentedPortsResidual (schema : OpSchema)
    (segmentName : String) (slots : List PortSlot)
    (terms : List (Option Term)) (op : Operation) : Formula :=
  if segmentName ∉ schema.inherentAttrs.map AttrSlot.name then
    bindingResidual PortSlot.arity portFormula slots terms
  else match op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | [] => .bot
    | [(_, term)] =>
        segmentSizesFormula (slots.map PortSlot.arity) terms.length
          term (fun sizes =>
            andFormula ((slots.zip
              (Satisfaction.segmentRuns sizes terms)).map
              (fun (slot, run) =>
                andFormula (run.map (portFormula slot)))))
    | _ :: _ :: _ => .bot

/-- Segmented instantiation is exact in all three values:
the residual evaluates to the segmented satisfaction verdict
itself, whether sizes determine the binding or counts bind, and
whether the size term is ground or not. -/
theorem segmentedPortsResidual_eval (oracle : Oracle)
    (schema : OpSchema) (segmentName : String)
    (slots : List PortSlot) (terms : List (Option Term))
    (op : Operation) :
    (segmentedPortsResidual schema segmentName slots terms op).eval
        (fun _ => none) oracle =
      Satisfaction.segmentedPortsVerdict oracle schema
        segmentName slots terms op := by
  unfold segmentedPortsResidual
    Satisfaction.segmentedPortsVerdict
  by_cases hdeclared :
      segmentName ∉ schema.inherentAttrs.map AttrSlot.name
  · simp only [hdeclared, if_true]
    exact bindingResidual_eval
      (fun slot term => eval_portFormula oracle slot term)
      slots terms
  · simp only [hdeclared, if_false]
    cases hfilter :
        op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | nil => simp [hfilter, Formula.eval]
    | cons p ps =>
        cases ps with
        | cons q qs => simp [hfilter, Formula.eval]
        | nil =>
            obtain ⟨name, term⟩ := p
            simp only [hfilter]
            rw [segmentSizesFormula_eval (checkV := fun sizes =>
              allVerdict ((slots.zip
                (Satisfaction.segmentRuns sizes terms)).map
                (fun (slot, run) =>
                  allVerdict (run.map
                    (Satisfaction.portCheck oracle slot)))))]
            · rw [Term.subst_none]
              by_cases hg : term.isGround = true
              · rw [if_neg (by simp [hg]), if_neg (by simp [hg])]
                cases segmentSizes? term with
                | none => rfl
                | some sizes =>
                    cases hbind : segmentBindingVerdict
                        (slots.map PortSlot.arity) sizes
                        terms.length <;> simp [hbind]
              · have hg' : term.isGround = false := by
                  cases h : term.isGround with
                  | false => rfl
                  | true => exact absurd h hg
                rw [if_pos (by simp [hg']), if_pos (by simp [hg'])]
            · intro sizes
              rw [eval_andFormula, List.map_map]
              congr 1
              apply List.map_congr_left
              intro x _
              obtain ⟨slot, run⟩ := x
              show (andFormula
                  (run.map (portFormula slot))).eval
                  (fun _ => none) oracle = _
              rw [eval_andFormula, List.map_map]
              congr 1
              apply List.map_congr_left
              intro t _
              exact eval_portFormula oracle slot t

theorem segmentedPortsResidual_accept_of (oracle : Oracle)
    (schema : OpSchema) (segmentName : String)
    (slots : List PortSlot) (terms : List (Option Term))
    (op : Operation)
    (h : Satisfaction.segmentedPortsVerdict oracle schema
        segmentName slots terms op = .accept) :
    (segmentedPortsResidual schema segmentName slots terms op).eval
        (fun _ => none) oracle = .accept := by
  rw [segmentedPortsResidual_eval]
  exact h

theorem segmentedPortsResidual_reject_iff (oracle : Oracle)
    (schema : OpSchema) (segmentName : String)
    (slots : List PortSlot) (terms : List (Option Term))
    (op : Operation) :
    (segmentedPortsResidual schema segmentName slots terms op).eval
        (fun _ => none) oracle = .reject ↔
      Satisfaction.segmentedPortsVerdict oracle schema
          segmentName slots terms op = .reject := by
  rw [segmentedPortsResidual_eval]

/-- The segmented count obligation as a formula over the size
term, mirroring `segmentedCountVerdict`: without the declared
segment slot the count alone decides and is carried as a ground
verdict; with it, missing or duplicated sizes contribute `bot`
and a single size term contributes the size-vector formula, so
presentation decides exactly as re-derivation from the
substituted instance decides. -/
def segmentedCountResidual (schema : OpSchema)
    (segmentName : String) (arities : List SlotArity)
    (actual : Nat) (op : Operation) : Formula :=
  if segmentName ∉ schema.inherentAttrs.map AttrSlot.name then
    verdictFormula (countVerdict arities actual)
  else match op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | [] => .bot
    | [(_, term)] =>
        segmentSizesFormula arities actual term (fun _ => .top)
    | _ :: _ :: _ => .bot

/-- The segmented count obligation is exact in all three
values under the empty environment. -/
theorem segmentedCountResidual_eval (oracle : Oracle)
    (schema : OpSchema) (segmentName : String)
    (arities : List SlotArity) (actual : Nat) (op : Operation) :
    (segmentedCountResidual schema segmentName arities actual
        op).eval (fun _ => none) oracle =
      segmentedCountVerdict schema segmentName arities actual op := by
  unfold segmentedCountResidual segmentedCountVerdict
  by_cases hdeclared :
      segmentName ∉ schema.inherentAttrs.map AttrSlot.name
  · rw [if_pos hdeclared, if_pos hdeclared, eval_verdictFormula]
  · rw [if_neg hdeclared, if_neg hdeclared]
    cases hfilter :
        op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | nil => simp [hfilter, Formula.eval]
    | cons p ps =>
        cases ps with
        | cons q qs => simp [hfilter, Formula.eval]
        | nil =>
            obtain ⟨name, term⟩ := p
            simp only [hfilter]
            rw [segmentSizesFormula_eval
              (checkV := fun _ => Verdict.accept)]
            · rw [Term.subst_none]
              by_cases hg : term.isGround = true
              · rw [if_neg (by simp [hg]), if_neg (by simp [hg])]
                cases segmentSizes? term with
                | none => rfl
                | some sizes =>
                    cases hbind : segmentBindingVerdict arities
                        sizes actual <;> simp [hbind]
              · have hg' : term.isGround = false := by
                  cases h : term.isGround with
                  | false => rfl
                  | true => exact absurd h hg
                rw [if_pos (by simp [hg']), if_pos (by simp [hg'])]
            · intro sizes
              rfl

/-- The kind of a residual obligation: which slot kind of which
internal operation produced it. The kind is part of the record so
an unknown residual traces to its source obligation, not merely
to the definition as a whole. -/
inductive ResidualObligationKind where
  | wholeOp
  | operandSlots
  | resultSlots
  | propertyValues
  | inherentAttrValues
  | regionSlots
  | successorSlots
  | operandCount
  | resultCount
  | regionCount
  | regionBlockCounts
  | successorCount
  | propertyPresence
  | inherentPresence
  | declaredAttrOverlap
  | channelDisjointness
  | discardableAccounting
  | typeConsistency
  | carriedTypeTerms
  | boundaryOutputTypes
  | successorEdgeTypes
  | duplicateDefinitions
  | undefinedUses
  | regionShape
  | blockReachability
  | dominanceUses
  | unknownKindScope
  | boundaryOutputScope
  | regionKindAgreement
  | traitObligation
  | entryPredecessor
  | terminatorDiscipline
  | yieldDropPrefix (parent : Option CtorId) (regionIndex : Nat)
      (dropOperands : Nat)
  | yieldForwarding (parent : Option CtorId) (regionIndex : Nat)
      (dropOperands : Nat) (target : Yield.Target)
  | contextWellFormed
  | missingDeclaration
deriving DecidableEq, Repr

/-- One named residual obligation: its kind, the internal
operation it came from, and its formula. -/
structure ResidualObligation where
  kind : ResidualObligationKind
  op : CtorId
  formula : Formula
deriving Repr

/-- The conformance obligations of one operation instance against
its schema: one named obligation per conformance component, in
the component order of `conformanceVerdictWith`. The segmented
count components carry the size-vector formula over the size
term; the remaining components are ground verdicts, structure
instantiation does not touch.
`knownDiscardable` is the caller-checked discardable set the
graph judgment supplies; accounting for a name here does not
check its value. -/
def conformanceObligations (knownDiscardable : List String)
    (schema : OpSchema) (op : Operation) :
    List ResidualObligation :=
  [⟨.operandCount, op.decl,
      segmentedCountResidual schema "operandSegmentSizes"
        (schema.operands.map PortSlot.arity) op.operands.length
        op⟩,
   ⟨.resultCount, op.decl,
      segmentedCountResidual schema "resultSegmentSizes"
        (schema.results.map PortSlot.arity) op.results.length
        op⟩,
   ⟨.regionCount, op.decl, verdictFormula
      (countVerdict (schema.regions.map RegionSlot.arity)
        op.regions.length)⟩,
   ⟨.regionBlockCounts, op.decl, verdictFormula
      (regionBlockCountsVerdict schema.regions op.regions)⟩,
   ⟨.successorCount, op.decl, verdictFormula
      (countVerdict (schema.successors.map SuccessorSlot.arity)
        op.successors.length)⟩,
   ⟨.propertyPresence, op.decl, verdictFormula
      (inherentAttrVerdict schema.properties
        (op.properties.map Prod.fst))⟩,
   ⟨.inherentPresence, op.decl, verdictFormula
      (inherentAttrVerdict schema.inherentAttrs
        (op.inherentAttrs.map Prod.fst))⟩,
   ⟨.declaredAttrOverlap, op.decl, verdictFormula
      (declaredAttrOverlapVerdict schema.properties
        schema.inherentAttrs)⟩,
   ⟨.channelDisjointness, op.decl, verdictFormula
      (channelDisjointVerdict (op.properties.map Prod.fst)
        (op.inherentAttrs.map Prod.fst))⟩,
   ⟨.channelDisjointness, op.decl, verdictFormula
      (channelDisjointVerdict (op.properties.map Prod.fst)
        (op.discardableAttrs.map Prod.fst))⟩,
   ⟨.channelDisjointness, op.decl, verdictFormula
      (channelDisjointVerdict (op.inherentAttrs.map Prod.fst)
        (op.discardableAttrs.map Prod.fst))⟩,
   ⟨.discardableAccounting, op.decl, verdictFormula
      (discardableVerdictWith knownDiscardable
        (op.discardableAttrs.map Prod.fst))⟩]

/-- Conformance carriage is exact: the conjunction of the named
conformance obligations evaluates to the conformance verdict
itself, in all three values and under every oracle. No component
is dropped, weakened, or decided by the oracle; an ambiguous
count binding or duplicate declared name stays `unknown` in the
residual exactly as in conformance. -/
theorem conformanceObligations_eval (oracle : Oracle)
    (knownDiscardable : List String) (schema : OpSchema)
    (op : Operation) :
    (andFormula ((conformanceObligations knownDiscardable schema
        op).map ResidualObligation.formula)).eval
        (fun _ => none) oracle =
      conformanceVerdictWith knownDiscardable schema op := by
  unfold conformanceObligations conformanceVerdictWith
  rw [eval_andFormula]
  simp only [List.map_cons, List.map_nil, eval_verdictFormula,
    segmentedCountResidual_eval]

/-- Every conformance obligation of a conforming instance
accepts: conformance acceptance is componentwise, and ground
carriage preserves it. -/
theorem conformanceObligation_eval_accept_of_conformance
    {knownDiscardable : List String} {schema : OpSchema}
    {op : Operation} {obligation : ResidualObligation}
    (hmem : obligation ∈
      conformanceObligations knownDiscardable schema op)
    (h : conformanceVerdictWith knownDiscardable schema op =
      .accept) (oracle : Oracle) :
    obligation.formula.eval (fun _ => none) oracle = .accept := by
  have hconj := conformanceObligations_eval oracle
    knownDiscardable schema op
  rw [h] at hconj
  rw [eval_andFormula, List.map_map, allVerdict_accept_iff] at hconj
  exact hconj _ (List.mem_map.mpr ⟨obligation, hmem, rfl⟩)

theorem allVerdict_append (xs ys : List Verdict) :
    allVerdict (xs ++ ys) =
      Verdict.and (allVerdict xs) (allVerdict ys) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, allVerdict]
      cases allVerdict ys <;> rfl
  | cons v vs ih =>
      simp only [List.cons_append, allVerdict, ih]
      cases v <;> cases allVerdict vs <;> cases allVerdict ys <;> rfl

/-- The typing-coherence obligations of a definition, decomposed
into the components of `Typing.graphVerdict`: identity
consistency, carried type terms, boundary output types, and
successor edge types. Each is a determinate judgment over the
concrete graph, carried ground; the obligation names the
definition, since typing coherence is a graph judgment, not one
operation's. -/
def typingObligations (d : Definition) : List ResidualObligation :=
  let types := d.graph.boundary.inputs ++
    Typing.regionTypedDefs d.graph.body
  [⟨.typeConsistency, d.id, verdictFormula
      (Typing.consistencyVerdict types)⟩,
   ⟨.carriedTypeTerms, d.id, verdictFormula
      (allVerdict (types.map (fun p => Typing.typeTermVerdict p.2)))⟩,
   ⟨.boundaryOutputTypes, d.id, verdictFormula
      (allVerdict (d.graph.boundary.outputs.map (fun p =>
        Verdict.and (Typing.typeTermVerdict p.2)
          (Typing.typeMatchVerdict types p.1 p.2))))⟩,
   ⟨.successorEdgeTypes, d.id, verdictFormula
      (allVerdict (Typing.regionSuccessorVerdicts types
        d.graph.body))⟩]

/-- Typing carriage is exact: the conjunction of the named typing
obligations evaluates to the typing verdict itself, in all three
values and under every oracle. A conflicting identity, a
wrong-sort type term, or a mismatched successor edge rejects the
residual exactly as it rejects typing coherence; an unresolved
type term or a successor naming a block outside its region stays
`unknown` in both. -/
theorem typingObligations_eval (oracle : Oracle) (d : Definition) :
    (andFormula ((typingObligations d).map
        ResidualObligation.formula)).eval
        (fun _ => none) oracle =
      Typing.graphVerdict d.graph := by
  unfold typingObligations Typing.graphVerdict
  rw [eval_andFormula]
  simp only [List.map_cons, List.map_nil, eval_verdictFormula,
    allVerdict, allVerdict_append]
  cases Typing.consistencyVerdict
      (d.graph.boundary.inputs ++
        Typing.regionTypedDefs d.graph.body) <;>
    cases allVerdict
      ((d.graph.boundary.inputs ++
        Typing.regionTypedDefs d.graph.body).map
        (fun p => Typing.typeTermVerdict p.2)) <;>
    cases allVerdict
      (d.graph.boundary.outputs.map (fun p =>
        Verdict.and (Typing.typeTermVerdict p.2)
          (Typing.typeMatchVerdict
            (d.graph.boundary.inputs ++
              Typing.regionTypedDefs d.graph.body) p.1 p.2))) <;>
    cases allVerdict
      (Typing.regionSuccessorVerdicts
        (d.graph.boundary.inputs ++
          Typing.regionTypedDefs d.graph.body) d.graph.body) <;> rfl

/-- Every typing obligation of a typing-coherent definition
accepts: typing acceptance is componentwise, and ground carriage
preserves it. -/
theorem typingObligation_eval_accept_of_typing
    {d : Definition} {obligation : ResidualObligation}
    (hmem : obligation ∈ typingObligations d)
    (h : Typing.graphVerdict d.graph = .accept) (oracle : Oracle) :
    obligation.formula.eval (fun _ => none) oracle = .accept := by
  have hconj := typingObligations_eval oracle d
  rw [h] at hconj
  rw [eval_andFormula, List.map_map, allVerdict_accept_iff] at hconj
  exact hconj _ (List.mem_map.mpr ⟨obligation, hmem, rfl⟩)

/-- A definite rejection among obligation formulas rejects their
conjunction, and rejection of the conjunction is rejection of one
named obligation: Kleene conjunction neither manufactures nor
hides a definite rejection. -/
theorem obligations_reject_iff {oracle : Oracle}
    {obligations : List ResidualObligation} :
    (andFormula (obligations.map
        ResidualObligation.formula)).eval (fun _ => none) oracle =
        .reject ↔
      ∃ obligation ∈ obligations,
        obligation.formula.eval (fun _ => none) oracle =
          .reject := by
  rw [eval_andFormula, allVerdict_reject_iff]
  constructor
  · intro h
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp h
    obtain ⟨obligation, hobligation, rfl⟩ := List.mem_map.mp hf
    exact ⟨obligation, hobligation, hfe⟩
  · rintro ⟨obligation, hobligation, hreject⟩
    exact List.mem_map.mpr
      ⟨obligation.formula,
       List.mem_map.mpr ⟨obligation, hobligation, rfl⟩,
       hreject⟩

/-- Acceptance of an obligation conjunction is acceptance of every
named obligation. -/
theorem obligations_accept_iff {oracle : Oracle}
    {obligations : List ResidualObligation} :
    (andFormula (obligations.map
        ResidualObligation.formula)).eval (fun _ => none) oracle =
        .accept ↔
      ∀ obligation ∈ obligations,
        obligation.formula.eval (fun _ => none) oracle =
          .accept := by
  rw [eval_andFormula, List.map_map, allVerdict_accept_iff]
  constructor
  · intro h obligation hobligation
    exact h _ (List.mem_map.mpr ⟨obligation, hobligation, rfl⟩)
  · intro h v hv
    obtain ⟨obligation, hobligation, rfl⟩ := List.mem_map.mp hv
    exact h obligation hobligation

theorem foldr_and_accept {vs : List Verdict} {init : Verdict}
    (h : vs.foldr Verdict.and init = .accept) :
    init = .accept ∧ ∀ v ∈ vs, v = .accept := by
  induction vs with
  | nil => exact ⟨h, fun v hv => by simp at hv⟩
  | cons v vs ih =>
      simp only [List.foldr_cons, Verdict.and_accept_iff] at h
      obtain ⟨hinit, hall⟩ := ih h.2
      exact ⟨hinit, fun w hw => by
        rw [List.mem_cons] at hw
        cases hw with
        | inl hw => rw [hw]; exact h.1
        | inr hw => exact hall w hw⟩

theorem foldr_and_reject {vs : List Verdict} {init : Verdict}
    (h : vs.foldr Verdict.and init = .reject) :
    init = .reject ∨ .reject ∈ vs := by
  induction vs with
  | nil => exact Or.inl h
  | cons v vs ih =>
      simp only [List.foldr_cons, Verdict.and_reject_iff] at h
      cases h with
      | inl h => exact Or.inr (by simp [h])
      | inr h =>
          cases ih h with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (List.mem_cons_of_mem v h)

/-- The local shape verdict of one region, mirroring the local
part of `Graph.regionShapeVerdict`: a definite local violation
rejects, an unknown kind or a missing declaration is `unknown`,
and neither is decided by an oracle or a fuel budget. -/
def localShapeVerdict (env : Environment) (kind : RegionKind)
    (blocks : List Block) : Verdict :=
  if (kind == .graph && blocks.length > 1) ||
      decide (¬ (blocks.map Block.id).Nodup) ||
      blocks.any (fun b => b.ops.any (fun op =>
        op.successors.any (fun s => s.fst ∉ blocks.map Block.id)))
  then .reject
  else if kind == .unknown ||
      blocks.any (fun b => b.ops.any (fun op =>
        (env.lookup op.decl).isNone))
  then .unknown else .accept

mutual

/-- Structural shape obligations of a region: its local shape
obligation, attributed to the enclosing operation or definition,
and the shape obligations of every nested region. Fuel-free, so
the record names violations at any depth. -/
def regionShapeObligations (env : Environment) (owner : CtorId) :
    Region → List ResidualObligation
  | ⟨kind, blocks⟩ =>
      ⟨.regionShape, owner,
        verdictFormula (localShapeVerdict env kind blocks)⟩ ::
        blocks.flatMap (blockShapeObligations env)

def blockShapeObligations (env : Environment) :
    Block → List ResidualObligation
  | ⟨_, _, ops⟩ => ops.flatMap (opShapeObligations env)

def opShapeObligations (env : Environment) :
    Operation → List ResidualObligation
  | ⟨decl, _, _, _, _, _, _, regions⟩ =>
      regions.flatMap (regionShapeObligations env decl)

end

/-- Every shape obligation of an accepted region accepts, at the
fuel that accepted it: acceptance reaches every nested region, so
no local obligation is left undecided. -/
theorem regionShapeObligation_eval_accept_of_shape_accept
    {env : Environment} {oracle : Oracle} :
    ∀ (fuel : Nat) (owner : CtorId) (r : Region),
      Graph.regionShapeVerdict env fuel r = .accept →
      ∀ obligation ∈ regionShapeObligations env owner r,
        obligation.formula.eval (fun _ => none) oracle =
          .accept := by
  intro fuel
  induction fuel with
  | zero =>
      intro owner r h
      simp [Graph.regionShapeVerdict] at h
  | succ fuel ih =>
      intro owner r h obligation hobligation
      obtain ⟨kind, blocks⟩ := r
      unfold Graph.regionShapeVerdict at h
      split at h
      · simp at h
      · rename_i hviolation
        obtain ⟨hlocal, hnested⟩ := foldr_and_accept h
        simp only [regionShapeObligations, List.mem_cons,
          List.mem_flatMap] at hobligation
        cases hobligation with
        | inl hobligation =>
            subst hobligation
            rw [eval_verdictFormula]
            unfold localShapeVerdict
            simp only [hviolation, if_false]
            exact hlocal
        | inr hobligation =>
            obtain ⟨b, hb, hobligation⟩ := hobligation
            obtain ⟨bid, args, ops⟩ := b
            simp only [blockShapeObligations, List.mem_flatMap]
              at hobligation
            obtain ⟨op, hop, hobligation⟩ := hobligation
            obtain ⟨decl, operands, results, properties,
              inherentAttrs, discardableAttrs, successors,
              regions⟩ := op
            simp only [opShapeObligations, List.mem_flatMap]
              at hobligation
            obtain ⟨r, hr, hobligation⟩ := hobligation
            apply ih decl r _ obligation hobligation
            apply hnested
            exact List.mem_flatMap.mpr
              ⟨(⟨bid, args, ops⟩ : Block), hb,
               List.mem_flatMap.mpr
                 ⟨(⟨decl, operands, results, properties,
                     inherentAttrs, discardableAttrs, successors,
                     regions⟩ : Operation), hop,
                  List.mem_map.mpr ⟨r, hr, rfl⟩⟩⟩

/-- A rejected region shape rejects a named shape obligation:
the definite violation is local or nested, and the record names
the region that carries it. -/
theorem exists_regionShapeObligation_reject_of_shape_reject
    {env : Environment} {oracle : Oracle} :
    ∀ (fuel : Nat) (owner : CtorId) (r : Region),
      Graph.regionShapeVerdict env fuel r = .reject →
      ∃ obligation ∈ regionShapeObligations env owner r,
        obligation.formula.eval (fun _ => none) oracle =
          .reject := by
  intro fuel
  induction fuel with
  | zero =>
      intro owner r h
      simp [Graph.regionShapeVerdict] at h
  | succ fuel ih =>
      intro owner r h
      obtain ⟨kind, blocks⟩ := r
      unfold Graph.regionShapeVerdict at h
      split at h
      · rename_i hviolation
        refine ⟨⟨.regionShape, owner,
          verdictFormula (localShapeVerdict env kind blocks)⟩,
          by simp [regionShapeObligations], ?_⟩
        rw [eval_verdictFormula]
        unfold localShapeVerdict
        simp only [hviolation, if_true]
      · rename_i hviolation
        cases foldr_and_reject h with
        | inl hlocal =>
            split at hlocal <;> simp at hlocal
        | inr hnested =>
            obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp hnested
            obtain ⟨bid, args, ops⟩ := b
            obtain ⟨op, hop, hw⟩ := List.mem_flatMap.mp hv
            obtain ⟨decl, operands, results, properties,
              inherentAttrs, discardableAttrs, successors,
              regions⟩ := op
            obtain ⟨r, hr, hrve⟩ := List.mem_map.mp hw
            obtain ⟨obligation, hobligation, hreject⟩ :=
              ih decl r hrve
            refine ⟨obligation, ?_, hreject⟩
            simp only [regionShapeObligations, List.mem_cons,
              List.mem_flatMap]
            exact Or.inr ⟨(⟨bid, args, ops⟩ : Block), hb, by
              simp only [blockShapeObligations, List.mem_flatMap]
              exact ⟨(⟨decl, operands, results, properties,
                  inherentAttrs, discardableAttrs, successors,
                  regions⟩ : Operation), hop, by
                simp only [opShapeObligations, List.mem_flatMap]
                exact ⟨r, hr, hobligation⟩⟩⟩

/-- The structural obligations of a definition: duplicate
definitions, undefined uses, and the shape obligations of the
body region. The first two are unfueled in the structural
judgment itself; the shape obligations are fuel-free here. -/
def structuralObligations (env : Environment) (d : Definition) :
    List ResidualObligation :=
  let defs := d.graph.boundary.inputs.map Prod.fst ++
    Graph.regionDefs d.graph.body
  let uses := Graph.regionUses d.graph.body ++
    d.graph.boundary.outputs.map Prod.fst
  [⟨.duplicateDefinitions, d.id,
     verdictFormula (if defs.Nodup then .accept else .reject)⟩,
   ⟨.undefinedUses, d.id,
     verdictFormula
       (if uses.any (fun u => u ∉ defs) then .reject
        else .accept)⟩] ++
    regionShapeObligations env d.id d.graph.body

/-- Every structural obligation of a structurally accepted
definition accepts. -/
theorem structuralObligation_eval_accept_of_structural_accept
    {env : Environment} {oracle : Oracle} {fuel : Nat}
    {d : Definition}
    (h : Graph.structuralVerdict env fuel d.graph = .accept)
    (obligation : ResidualObligation)
    (hobligation : obligation ∈ structuralObligations env d) :
    obligation.formula.eval (fun _ => none) oracle = .accept := by
  have hnodup := Graph.structuralVerdict_accept_defs_nodup h
  have hshape := Graph.structuralVerdict_accept_shape h
  have hundefined :
      ((Graph.regionUses d.graph.body ++
          d.graph.boundary.outputs.map Prod.fst).any
          (fun u => u ∉ d.graph.boundary.inputs.map Prod.fst ++
            Graph.regionDefs d.graph.body)) = false := by
    unfold Graph.structuralVerdict at h
    dsimp only at h
    rw [if_neg (not_not_intro hnodup)] at h
    split at h
    · simp at h
    · rename_i hc
      exact Bool.eq_false_iff.mpr hc
  unfold structuralObligations at hobligation
  dsimp only at hobligation
  obtain hobligation | hobligation :=
    List.mem_append.mp hobligation
  · obtain rfl | hobligation := List.mem_cons.mp hobligation
    · rw [eval_verdictFormula, if_pos hnodup]
    · obtain rfl | hobligation := List.mem_cons.mp hobligation
      · rw [eval_verdictFormula,
          if_neg (Bool.eq_false_iff.mp hundefined)]
      · simp at hobligation
  · exact regionShapeObligation_eval_accept_of_shape_accept
      fuel d.id d.graph.body hshape obligation hobligation

/-- A structurally rejected definition rejects a named structural
obligation: duplicate definition, undefined use, or a region
shape violation, whichever the judgment found. -/
theorem exists_structuralObligation_reject_of_structural_reject
    {env : Environment} {oracle : Oracle} {fuel : Nat}
    {d : Definition}
    (h : Graph.structuralVerdict env fuel d.graph = .reject) :
    ∃ obligation ∈ structuralObligations env d,
      obligation.formula.eval (fun _ => none) oracle =
        .reject := by
  unfold Graph.structuralVerdict at h
  dsimp only at h
  split at h
  · rename_i hnodup
    refine ⟨⟨.duplicateDefinitions, d.id,
      verdictFormula
        (if (d.graph.boundary.inputs.map Prod.fst ++
            Graph.regionDefs d.graph.body).Nodup
         then .accept else .reject)⟩, by
      simp [structuralObligations], ?_⟩
    rw [eval_verdictFormula, if_neg hnodup]
  · split at h
    · rename_i hundefined
      refine ⟨⟨.undefinedUses, d.id,
        verdictFormula
          (if (Graph.regionUses d.graph.body ++
              d.graph.boundary.outputs.map Prod.fst).any
              (fun u => u ∉ d.graph.boundary.inputs.map Prod.fst ++
                Graph.regionDefs d.graph.body)
           then .reject else .accept)⟩, by
        simp [structuralObligations], ?_⟩
      rw [eval_verdictFormula, if_pos hundefined]
    · obtain ⟨obligation, hobligation, hreject⟩ :=
        exists_regionShapeObligation_reject_of_shape_reject
          fuel d.id d.graph.body h
      exact ⟨obligation,
        List.mem_append_right _ hobligation, hreject⟩

/-- Structural carriage is exact exactly where the structural
verdict is decided: the obligation conjunction equals the
structural verdict in both decided values. At fuel too small to
reach a violation the verdict is `unknown` and the fuel-free
obligations may already reject; no equality is claimed there. -/
theorem structuralObligations_eval_eq_of_ne_unknown
    {env : Environment} {oracle : Oracle} {fuel : Nat}
    {d : Definition}
    (h : Graph.structuralVerdict env fuel d.graph ≠ .unknown) :
    (andFormula ((structuralObligations env d).map
        ResidualObligation.formula)).eval (fun _ => none) oracle =
      Graph.structuralVerdict env fuel d.graph := by
  cases hv : Graph.structuralVerdict env fuel d.graph with
  | accept =>
      rw [obligations_accept_iff.mpr
        (fun obligation hobligation =>
          structuralObligation_eval_accept_of_structural_accept
            hv obligation hobligation)]
  | reject =>
      obtain ⟨obligation, hobligation, hreject⟩ :=
        exists_structuralObligation_reject_of_structural_reject hv
      rw [obligations_reject_iff.mpr
        ⟨obligation, hobligation, hreject⟩]
  | unknown => exact absurd hv h

mutual

/-- Dominance obligations of a region, mirroring
`Dominance.regionVerdict` component for component without its
fuel: an unknown kind is one named unknown obligation, a
multi-block graph region rejects, and otherwise every operation
contributes its use obligation under exactly the visibility the
dominance judgment computes at that point, with nested regions
judged under the visibility at their parent operation. -/
def dominanceRegionObligations :
    Region → CtorId → List ValueId → List ResidualObligation
  | ⟨.unknown, _⟩, owner, _ =>
      [⟨.unknownKindScope, owner, verdictFormula .unknown⟩]
  | ⟨.graph, blocks⟩, owner, outer =>
      if blocks.length > 1 then
        [⟨.regionShape, owner, verdictFormula .reject⟩]
      else
        blocks.flatMap (fun b => dominanceBlockObligations b owner
          (outer ++
            (Dominance.topLevelDefs ⟨.graph, blocks⟩).map
              Prod.fst))
  | ⟨.ssacfg, blocks⟩, owner, outer =>
      blocks.flatMap (fun b => dominanceSsaBlockObligations b
        owner ⟨.ssacfg, blocks⟩ outer)

def dominanceBlockObligations :
    Block → CtorId → List ValueId → List ResidualObligation
  | ⟨_, _, ops⟩, owner, visible =>
      ops.flatMap (fun op =>
        dominanceOpObligations op owner visible)

def dominanceSsaBlockObligations :
    Block → CtorId → Region → List ValueId →
      List ResidualObligation
  | ⟨bid, _, ops⟩, owner, r, outer =>
      ⟨.blockReachability, owner,
        verdictFormula
          (if bid ∈ Dominance.reachable r none then .accept
           else .reject)⟩ ::
        dominanceSsaOpsObligations ops owner r outer bid 0

/-- SSACFG operation obligations by position, recursing over the
operation list with its index: the same components the dominance
judgment enumerates by `zipIdx`, in the same order. -/
def dominanceSsaOpsObligations :
    List Operation → CtorId → Region → List ValueId → BlockId →
      Nat → List ResidualObligation
  | [], _, _, _, _, _ => []
  | op :: ops, owner, r, outer, bid, idx =>
      dominanceOpObligations op owner
          (Dominance.visibleAt r outer bid (idx + 1)) ++
        dominanceSsaOpsObligations ops owner r outer bid (idx + 1)

def dominanceOpObligations :
    Operation → CtorId → List ValueId → List ResidualObligation
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩, _, visible =>
      ⟨.dominanceUses, decl,
        verdictFormula (allVerdict (Dominance.useVerdicts visible
          ⟨decl, operands, results, properties, inherentAttrs,
            discardableAttrs, successors, regions⟩))⟩ ::
        regions.flatMap (fun r =>
          dominanceRegionObligations r decl visible)

end

/-- Membership in the positional SSACFG obligations is membership
at a `zipIdx` position, as the dominance judgment enumerates it. -/
theorem mem_dominanceSsaOpsObligations :
    ∀ (ops : List Operation) (owner : CtorId) (r : Region)
      (outer : List ValueId) (bid : BlockId) (idx : Nat)
      (obligation : ResidualObligation),
      obligation ∈ dominanceSsaOpsObligations ops owner r outer
          bid idx ↔
        ∃ p ∈ ops.zipIdx idx,
          obligation ∈ dominanceOpObligations p.1 owner
            (Dominance.visibleAt r outer bid (p.2 + 1)) := by
  intro ops
  induction ops with
  | nil =>
      intro owner r outer bid idx obligation
      simp [dominanceSsaOpsObligations]
  | cons op ops ih =>
      intro owner r outer bid idx obligation
      simp only [dominanceSsaOpsObligations, List.mem_append,
        ih owner r outer bid (idx + 1) obligation]
      constructor
      · rintro (h | ⟨p, hp, h⟩)
        · exact ⟨(op, idx), by simp, h⟩
        · exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
      · rintro ⟨p, hp, h⟩
        have hp' : p ∈ (op, idx) :: ops.zipIdx (idx + 1) := hp
        rw [List.mem_cons] at hp'
        obtain hp | hp := hp'
        · obtain ⟨pop, pidx⟩ := p
          simp only [Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact Or.inl h
        · exact Or.inr ⟨p, hp, h⟩

/-- Every dominance obligation of an accepted region accepts, at
the fuel that accepted it: acceptance decides every use, every
block reachability, and every nested region. -/
theorem dominanceObligation_eval_accept_of_region_accept
    {oracle : Oracle} :
    ∀ (fuel : Nat) (owner : CtorId) (outer : List ValueId)
      (r : Region),
      Dominance.regionVerdict fuel outer r = .accept →
      ∀ obligation ∈ dominanceRegionObligations r owner outer,
        obligation.formula.eval (fun _ => none) oracle =
          .accept := by
  intro fuel
  induction fuel with
  | zero =>
      intro owner outer r h
      simp [Dominance.regionVerdict] at h
  | succ fuel ih =>
      intro owner outer r h obligation hobligation
      obtain ⟨kind, blocks⟩ := r
      cases kind with
      | unknown => simp [Dominance.regionVerdict] at h
      | graph =>
          unfold Dominance.regionVerdict at h
          dsimp only at h
          split at h
          · simp at h
          · rename_i hblocks
            have hall := allVerdict_accept_iff.mp h
            simp only [dominanceRegionObligations, hblocks,
              if_false, List.mem_flatMap] at hobligation
            obtain ⟨b, hb, hobligation⟩ := hobligation
            obtain ⟨bid, args, ops⟩ := b
            simp only [dominanceBlockObligations, List.mem_flatMap]
              at hobligation
            obtain ⟨op, hop, hobligation⟩ := hobligation
            obtain ⟨decl, operands, results, properties,
              inherentAttrs, discardableAttrs, successors,
              regions⟩ := op
            simp only [dominanceOpObligations, List.mem_cons,
              List.mem_flatMap] at hobligation
            have hcomponents : ∀ v ∈ Dominance.useVerdicts
                (outer ++ (Dominance.topLevelDefs
                  ⟨.graph, blocks⟩).map Prod.fst)
                ⟨decl, operands, results, properties,
                  inherentAttrs, discardableAttrs, successors,
                  regions⟩ ++
                regions.map (Dominance.regionVerdict fuel
                  (outer ++ (Dominance.topLevelDefs
                    ⟨.graph, blocks⟩).map Prod.fst)),
                v = .accept := by
              intro v hv
              apply hall
              exact List.mem_flatMap.mpr
                ⟨(⟨bid, args, ops⟩ : Block), hb,
                 List.mem_flatMap.mpr
                   ⟨(⟨decl, operands, results, properties,
                       inherentAttrs, discardableAttrs, successors,
                       regions⟩ : Operation), hop, hv⟩⟩
            cases hobligation with
            | inl hobligation =>
                subst hobligation
                rw [eval_verdictFormula, allVerdict_accept_iff]
                intro v hv
                exact hcomponents v (List.mem_append_left _ hv)
            | inr hobligation =>
                obtain ⟨r, hr, hobligation⟩ := hobligation
                apply ih decl _ r _ obligation hobligation
                exact hcomponents _
                  (List.mem_append_right _
                    (List.mem_map.mpr ⟨r, hr, rfl⟩))
      | ssacfg =>
          have hall := allVerdict_accept_iff.mp h
          simp only [dominanceRegionObligations, List.mem_flatMap]
            at hobligation
          obtain ⟨b, hb, hobligation⟩ := hobligation
          obtain ⟨bid, args, ops⟩ := b
          rw [dominanceSsaBlockObligations] at hobligation
          obtain hobligation | hobligation :=
            List.mem_cons.mp hobligation
          · subst hobligation
            rw [eval_verdictFormula]
            have hall' := allVerdict_accept_iff.mp h
            apply hall'
            exact List.mem_flatMap.mpr
              ⟨(⟨bid, args, ops⟩ : Block), hb, by simp⟩
          have hcomponents : ∀ v ∈
              (if bid ∈ Dominance.reachable ⟨.ssacfg, blocks⟩ none
               then Verdict.accept else Verdict.reject) ::
              ops.zipIdx.flatMap (fun p =>
                Dominance.useVerdicts
                  (Dominance.visibleAt ⟨.ssacfg, blocks⟩ outer bid
                    (p.2 + 1)) p.1 ++
                p.1.regions.map (Dominance.regionVerdict fuel
                  (Dominance.visibleAt ⟨.ssacfg, blocks⟩ outer bid
                    (p.2 + 1)))),
              v = .accept := by
            intro v hv
            apply hall
            exact List.mem_flatMap.mpr
              ⟨(⟨bid, args, ops⟩ : Block), hb, hv⟩
          obtain ⟨p, hp, hobligation⟩ :=
            (mem_dominanceSsaOpsObligations ops owner
              ⟨.ssacfg, blocks⟩ outer bid 0 obligation).mp
              hobligation
          obtain ⟨op, idx⟩ := p
          obtain ⟨decl, operands, results, properties,
            inherentAttrs, discardableAttrs, successors,
            regions⟩ := op
          simp only [dominanceOpObligations, List.mem_cons,
            List.mem_flatMap] at hobligation
          have hcomponents' : ∀ v ∈ Dominance.useVerdicts
              (Dominance.visibleAt ⟨.ssacfg, blocks⟩ outer bid
                (idx + 1))
              ⟨decl, operands, results, properties,
                inherentAttrs, discardableAttrs, successors,
                regions⟩ ++
              regions.map (Dominance.regionVerdict fuel
                (Dominance.visibleAt ⟨.ssacfg, blocks⟩ outer
                  bid (idx + 1))),
              v = .accept := by
            intro v hv
            apply hcomponents
            exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr
                ⟨(⟨decl, operands, results, properties,
                    inherentAttrs, discardableAttrs, successors,
                    regions⟩, idx), hp, hv⟩)
          cases hobligation with
          | inl hobligation =>
              subst hobligation
              rw [eval_verdictFormula, allVerdict_accept_iff]
              intro v hv
              exact hcomponents' v (List.mem_append_left _ hv)
          | inr hobligation =>
              obtain ⟨r, hr, hobligation⟩ := hobligation
              apply ih decl _ r _ obligation hobligation
              exact hcomponents' _
                (List.mem_append_right _
                  (List.mem_map.mpr ⟨r, hr, rfl⟩))

/-- A rejected dominance region rejects a named dominance
obligation: an unreachable block, a use its definition does not
dominate, a multi-block graph region, or a nested region's
violation, whichever the judgment found. -/
theorem exists_dominanceObligation_reject_of_region_reject
    {oracle : Oracle} :
    ∀ (fuel : Nat) (owner : CtorId) (outer : List ValueId)
      (r : Region),
      Dominance.regionVerdict fuel outer r = .reject →
      ∃ obligation ∈ dominanceRegionObligations r owner outer,
        obligation.formula.eval (fun _ => none) oracle =
          .reject := by
  intro fuel
  induction fuel with
  | zero =>
      intro owner outer r h
      simp [Dominance.regionVerdict] at h
  | succ fuel ih =>
      intro owner outer r h
      obtain ⟨kind, blocks⟩ := r
      cases kind with
      | unknown => simp [Dominance.regionVerdict] at h
      | graph =>
          unfold Dominance.regionVerdict at h
          dsimp only at h
          split at h
          · rename_i hblocks
            refine ⟨⟨.regionShape, owner,
              verdictFormula .reject⟩, by
              simp [dominanceRegionObligations, hblocks], ?_⟩
            rw [eval_verdictFormula]
          · rename_i hblocks
            rw [allVerdict_reject_iff] at h
            obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp h
            obtain ⟨bid, args, ops⟩ := b
            obtain ⟨op, hop, hv⟩ := List.mem_flatMap.mp hv
            obtain ⟨decl, operands, results, properties,
              inherentAttrs, discardableAttrs, successors,
              regions⟩ := op
            rw [List.mem_append] at hv
            cases hv with
            | inl hv =>
                refine ⟨⟨.dominanceUses, decl,
                  verdictFormula (allVerdict
                    (Dominance.useVerdicts
                      (outer ++ (Dominance.topLevelDefs
                        ⟨.graph, blocks⟩).map Prod.fst)
                      ⟨decl, operands, results, properties,
                        inherentAttrs, discardableAttrs, successors,
                        regions⟩))⟩, ?_, ?_⟩
                · simp only [dominanceRegionObligations, hblocks,
                    if_false, List.mem_flatMap]
                  exact ⟨(⟨bid, args, ops⟩ : Block), hb, by
                    simp only [dominanceBlockObligations,
                      List.mem_flatMap]
                    exact ⟨(⟨decl, operands, results, properties,
                        inherentAttrs, discardableAttrs, successors,
                        regions⟩ : Operation), hop, by
                      simp [dominanceOpObligations]⟩⟩
                · rw [eval_verdictFormula, allVerdict_reject_iff]
                  exact hv
            | inr hv =>
                obtain ⟨r, hr, hrve⟩ := List.mem_map.mp hv
                obtain ⟨obligation, hobligation, hreject⟩ :=
                  ih decl _ r hrve
                refine ⟨obligation, ?_, hreject⟩
                simp only [dominanceRegionObligations, hblocks,
                  if_false, List.mem_flatMap]
                exact ⟨(⟨bid, args, ops⟩ : Block), hb, by
                  simp only [dominanceBlockObligations,
                    List.mem_flatMap]
                  exact ⟨(⟨decl, operands, results, properties,
                      inherentAttrs, discardableAttrs, successors,
                      regions⟩ : Operation), hop, by
                    simp only [dominanceOpObligations,
                      List.mem_cons, List.mem_flatMap]
                    exact Or.inr ⟨r, hr, hobligation⟩⟩⟩
      | ssacfg =>
          unfold Dominance.regionVerdict at h
          dsimp only at h
          rw [allVerdict_reject_iff] at h
          obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp h
          obtain ⟨bid, args, ops⟩ := b
          rw [List.mem_cons] at hv
          cases hv with
          | inl hv =>
              refine ⟨⟨.blockReachability, owner,
                verdictFormula
                  (if bid ∈ Dominance.reachable ⟨.ssacfg, blocks⟩
                      none
                   then .accept else .reject)⟩, ?_, ?_⟩
              · simp only [dominanceRegionObligations,
                  List.mem_flatMap]
                exact ⟨(⟨bid, args, ops⟩ : Block), hb, by
                  simp [dominanceSsaBlockObligations]⟩
              · rw [eval_verdictFormula]
                exact hv.symm
          | inr hv =>
              obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp hv
              obtain ⟨op, idx⟩ := p
              obtain ⟨decl, operands, results, properties,
                inherentAttrs, discardableAttrs, successors,
                regions⟩ := op
              rw [List.mem_append] at hv
              cases hv with
              | inl hv =>
                  refine ⟨⟨.dominanceUses, decl,
                    verdictFormula (allVerdict
                      (Dominance.useVerdicts
                        (Dominance.visibleAt ⟨.ssacfg, blocks⟩
                          outer bid (idx + 1))
                        ⟨decl, operands, results, properties,
                          inherentAttrs, discardableAttrs,
                          successors, regions⟩))⟩, ?_, ?_⟩
                  · simp only [dominanceRegionObligations,
                      List.mem_flatMap]
                    exact ⟨(⟨bid, args, ops⟩ : Block), hb, by
                      rw [dominanceSsaBlockObligations]
                      exact List.mem_cons_of_mem _
                        ((mem_dominanceSsaOpsObligations ops owner
                          ⟨.ssacfg, blocks⟩ outer bid 0 _).mpr
                          ⟨(⟨decl, operands, results, properties,
                              inherentAttrs, discardableAttrs,
                              successors, regions⟩, idx), hp, by
                            simp [dominanceOpObligations]⟩)⟩
                  · rw [eval_verdictFormula, allVerdict_reject_iff]
                    exact hv
              | inr hv =>
                  obtain ⟨r, hr, hrve⟩ := List.mem_map.mp hv
                  obtain ⟨obligation, hobligation, hreject⟩ :=
                    ih decl _ r hrve
                  refine ⟨obligation, ?_, hreject⟩
                  simp only [dominanceRegionObligations,
                    List.mem_flatMap]
                  exact ⟨(⟨bid, args, ops⟩ : Block), hb, by
                    rw [dominanceSsaBlockObligations]
                    exact List.mem_cons_of_mem _
                      ((mem_dominanceSsaOpsObligations ops owner
                        ⟨.ssacfg, blocks⟩ outer bid 0 _).mpr
                        ⟨(⟨decl, operands, results, properties,
                            inherentAttrs, discardableAttrs, successors,
                            regions⟩, idx), hp, by
                          simp only [dominanceOpObligations,
                            List.mem_cons, List.mem_flatMap]
                          exact Or.inr ⟨r, hr, hobligation⟩⟩)⟩

/-- The boundary-output scope verdict of one output, mirroring
`Dominance.outputVerdict`: a forwarded boundary input accepts, an
undefined output rejects, and a defined SSACFG output must be
visible at every exit block, with no exit leaving it `unknown`. -/
def dominanceOutputVerdict (g : Graph) (v : ValueId) : Verdict :=
  Dominance.outputVerdict g v

/-- The dominance obligations of a definition: the body region's
dominance obligations under the boundary inputs, and one
boundary-output scope obligation per output. -/
def dominanceObligations (d : Definition) :
    List ResidualObligation :=
  dominanceRegionObligations d.graph.body d.id
      (d.graph.boundary.inputs.map Prod.fst) ++
    d.graph.boundary.outputs.map (fun o =>
      ⟨.boundaryOutputScope, d.id,
        verdictFormula (dominanceOutputVerdict d.graph o.1)⟩)

theorem dominanceGraphVerdict_eq (fuel : Nat) (g : Graph) :
    Dominance.graphVerdict fuel g =
      Verdict.and
        (Dominance.regionVerdict fuel
          (g.boundary.inputs.map Prod.fst) g.body)
        (allVerdict (g.boundary.outputs.map
          (fun o => dominanceOutputVerdict g o.1))) := rfl

/-- Every dominance obligation of a dominance-accepted definition
accepts. -/
theorem dominanceObligation_eval_accept_of_dominance_accept
    {oracle : Oracle} {fuel : Nat} {d : Definition}
    (h : Dominance.graphVerdict fuel d.graph = .accept)
    (obligation : ResidualObligation)
    (hobligation : obligation ∈ dominanceObligations d) :
    obligation.formula.eval (fun _ => none) oracle = .accept := by
  rw [dominanceGraphVerdict_eq, Verdict.and_accept_iff] at h
  obtain hobligation | hobligation :=
    List.mem_append.mp hobligation
  · exact dominanceObligation_eval_accept_of_region_accept fuel
      d.id _ d.graph.body h.1 obligation hobligation
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hobligation
    rw [eval_verdictFormula]
    exact allVerdict_accept_iff.mp h.2 _
      (List.mem_map.mpr ⟨o, ho, rfl⟩)

/-- A dominance-rejected definition rejects a named dominance
obligation. -/
theorem exists_dominanceObligation_reject_of_dominance_reject
    {oracle : Oracle} {fuel : Nat} {d : Definition}
    (h : Dominance.graphVerdict fuel d.graph = .reject) :
    ∃ obligation ∈ dominanceObligations d,
      obligation.formula.eval (fun _ => none) oracle =
        .reject := by
  rw [dominanceGraphVerdict_eq, Verdict.and_reject_iff] at h
  cases h with
  | inl h =>
      obtain ⟨obligation, hobligation, hreject⟩ :=
        exists_dominanceObligation_reject_of_region_reject fuel
          d.id _ d.graph.body h
      exact ⟨obligation, List.mem_append_left _ hobligation,
        hreject⟩
  | inr h =>
      rw [allVerdict_reject_iff] at h
      obtain ⟨o, ho, hove⟩ := List.mem_map.mp h
      refine ⟨⟨.boundaryOutputScope, d.id,
        verdictFormula (dominanceOutputVerdict d.graph o.1)⟩,
        List.mem_append_right _
          (List.mem_map.mpr ⟨o, ho, rfl⟩), ?_⟩
      rw [eval_verdictFormula]
      exact hove

/-- Dominance carriage is exact exactly where the dominance
verdict is decided: the obligation conjunction equals the
dominance verdict in both decided values. At fuel too small to
reach a violation, or with an output no exit yields,
the verdict is `unknown` and no equality is claimed; the
obligations may already reject in the first case and stay
`unknown` in the second, as the judgment does. -/
theorem dominanceObligations_eval_eq_of_ne_unknown
    {oracle : Oracle} {fuel : Nat} {d : Definition}
    (h : Dominance.graphVerdict fuel d.graph ≠ .unknown) :
    (andFormula ((dominanceObligations d).map
        ResidualObligation.formula)).eval (fun _ => none) oracle =
      Dominance.graphVerdict fuel d.graph := by
  cases hv : Dominance.graphVerdict fuel d.graph with
  | accept =>
      rw [obligations_accept_iff.mpr
        (fun obligation hobligation =>
          dominanceObligation_eval_accept_of_dominance_accept
            hv obligation hobligation)]
  | reject =>
      obtain ⟨obligation, hobligation, hreject⟩ :=
        exists_dominanceObligation_reject_of_dominance_reject hv
      rw [obligations_reject_iff.mpr
        ⟨obligation, hobligation, hreject⟩]
  | unknown => exact absurd hv h

/-- The trait obligations of one operation instance, one named
ground obligation per component of `WellFormed.traitObligations`,
in component order. The components are Kleene implications from
recorded membership under the ancestor chain the nesting
supplies, so ground carriage is exact in all three values: a
known-present trait with a violated obligation rejects, and an
unrecorded trait with a violated obligation stays `unknown`,
neither borrowing acceptance nor manufacturing rejection. -/
def traitObligations (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    List ResidualObligation :=
  (WellFormed.traitObligations ctx types
    ((ctx.environment.lookup op.decl).map Declaration.schema)
    ancestors op).map (fun v =>
      ⟨.traitObligation, op.decl, verdictFormula v⟩)

/-- Trait carriage is exact: the conjunction of the named trait
obligations evaluates to the trait-obligation verdict itself,
in all three values and under every oracle. -/
theorem traitObligations_eval (oracle : Oracle)
    (ctx : DeclarationContext) (types : List (ValueId × Term))
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    (andFormula ((traitObligations ctx types ancestors op).map
        ResidualObligation.formula)).eval
        (fun _ => none) oracle =
      WellFormed.traitObligationsVerdict ctx types
        ((ctx.environment.lookup op.decl).map Declaration.schema)
        ancestors op := by
  unfold traitObligations WellFormed.traitObligationsVerdict
  rw [eval_andFormula, List.map_map, List.map_map]
  congr 1
  exact (List.map_congr_left
    (fun v _ => eval_verdictFormula oracle v)).trans
    (List.map_id' _)

/-- The obligations of one declared forwarding edge against a
terminator instance: the dropped prefix must be present, and
the remaining operands must satisfy each declared target
separately. The kind names the parent, region index, dropped
count, and target, so a rejection or unknown traces to the
edge and target that produced it; an undetermined target is
`unknown`, never skipped, and a multi-target edge's targets do
not discharge each other. -/
def yieldEdgeObligations (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat)
    (e : Yield.Edge) (op : Operation) :
    List ResidualObligation :=
  ⟨.yieldDropPrefix (parent.map Operation.decl) regionIndex
      e.dropOperands, op.decl, verdictFormula
      (if op.operands.length < e.dropOperands then .reject
       else .accept)⟩ ::
    e.targets.map (fun t =>
      ⟨.yieldForwarding (parent.map Operation.decl) regionIndex
          e.dropOperands t, op.decl, verdictFormula
          (match Yield.resolveTarget parent t with
           | none => .unknown
           | some target => Yield.yieldVerdict types target
               (op.operands.drop e.dropOperands))⟩)

/-- Edge carriage is exact: the conjunction of the named edge
obligations evaluates to the edge verdict itself, in all three
values and under every oracle. A missing dropped prefix
rejects even when the edge declares no target; a present
prefix neither accepts nor rejects any target on its own. -/
theorem yieldEdgeObligations_eval (oracle : Oracle)
    (types : List (ValueId × Term)) (parent : Option Operation)
    (regionIndex : Nat) (e : Yield.Edge) (op : Operation) :
    (andFormula ((yieldEdgeObligations types parent regionIndex
        e op).map ResidualObligation.formula)).eval
        (fun _ => none) oracle =
      Yield.edgeVerdict types parent e op.operands := by
  unfold yieldEdgeObligations Yield.edgeVerdict
  rw [eval_andFormula]
  by_cases hdrop : op.operands.length < e.dropOperands
  · simp [hdrop, allVerdict, Verdict.and, eval_verdictFormula]
  · simp only [hdrop, if_false, List.map_cons, List.map_map,
      Function.comp_def, eval_verdictFormula, allVerdict]
    cases allVerdict (e.targets.map (fun t =>
      match Yield.resolveTarget parent t with
      | none => Verdict.unknown
      | some target => Yield.yieldVerdict types target
          (op.operands.drop e.dropOperands))) <;> rfl

/-- Conjunction over a flat-mapped obligation family, when each
member's conjunction is known: neither a member nor its
rejection is dropped or duplicated by the flattening. -/
theorem allVerdict_flatMap_obligations {α : Type}
    {oracle : Oracle} {l : List α}
    {f : α → List ResidualObligation} {g : α → List Verdict}
    (h : ∀ a ∈ l,
      allVerdict ((f a).map (fun o =>
        o.formula.eval (fun _ => none) oracle)) =
        allVerdict (g a)) :
    allVerdict ((l.flatMap f).map (fun o =>
        o.formula.eval (fun _ => none) oracle)) =
      allVerdict (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons, List.map_append,
        allVerdict_append]
      rw [h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

mutual

/-- Yield obligations of a region held by the given parent at
the given index, mirroring the forwarding traversal: only
immediate terminators forward across this boundary, and a
terminator nested deeper is judged under its own holder. -/
def yieldRegionObligations (registry : List Yield.Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat) :
    Region → List ResidualObligation
  | ⟨_, blocks⟩ => blocks.flatMap
      (yieldBlockObligations registry types parent regionIndex)
termination_by region => 2 * (Yield.regionUnits region).length
decreasing_by
    have h := Yield.length_flatMap_le_of_mem
      (f := Yield.blockUnits) ‹_›
    simp [Yield.regionUnits, List.length_flatMap] at h ⊢; omega

def yieldBlockObligations (registry : List Yield.Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat) :
    Block → List ResidualObligation
  | ⟨_, _, ops⟩ => ops.flatMap
      (yieldOpObligations registry types parent regionIndex)
termination_by block => 2 * (Yield.blockUnits block).length
decreasing_by
    have h := Yield.length_flatMap_le_of_mem
      (f := Yield.opUnits) ‹_›
    simp [Yield.blockUnits, List.length_flatMap] at h ⊢; omega

/-- Yield obligations of one operation: one named obligation
set per declared edge matching this terminator under its
holder, then the obligations of its nested regions under
their own indices. An operation matching no declared edge
contributes no obligation here; its forwarding obligation
remains at the interface boundary, not silently accepted. -/
def yieldOpObligations (registry : List Yield.Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat) :
    Operation → List ResidualObligation
  | op =>
      (registry.filter (fun e => e.matches
          (parent.map Operation.decl) regionIndex
          op.decl)).flatMap
        (fun e => yieldEdgeObligations types parent
          regionIndex e op) ++
        yieldRegionsObligations registry types op 0 op.regions
termination_by op => 2 * (Yield.opUnits op).length
decreasing_by
    rename_i op; rw [Yield.opUnits_eq]
    simp [List.length_flatMap]; omega

def yieldRegionsObligations (registry : List Yield.Edge)
    (types : List (ValueId × Term)) (parent : Operation) :
    Nat → List Region → List ResidualObligation
  | _, [] => []
  | index, region :: regions =>
      yieldRegionObligations registry types (some parent)
          index region ++
        yieldRegionsObligations registry types parent
          (index + 1) regions
termination_by _ regions =>
  2 * (regions.flatMap Yield.regionUnits).length + 1
decreasing_by
    · have h : (Yield.regionUnits region).length =
          (List.map (fun a => (Yield.blockUnits a).length)
            region.blocks).sum + 1 := by
        rw [Yield.regionUnits_eq]; simp [List.length_flatMap]
      simp only [List.flatMap_cons, List.length_append]
      omega
    · simp only [List.flatMap_cons, List.length_append]
      rw [Yield.regionUnits_eq]; simp

end

/-- Yield carriage is exact at every depth: the conjunction of
the named per-edge obligations of a region evaluates to the
region's forwarding verdict itself, in all three values and
under every oracle. The traversal neither adds an edge the
registry does not declare nor drops one it does. -/
theorem yieldRegionObligations_eval (oracle : Oracle)
    (registry : List Yield.Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat)
    (r : Region) :
    (andFormula ((yieldRegionObligations registry types parent
        regionIndex r).map ResidualObligation.formula)).eval
        (fun _ => none) oracle =
      allVerdict (Yield.regionVerdicts registry types parent
        regionIndex r) := by
  rw [eval_andFormula, List.map_map]
  induction parent, regionIndex, r using
      Yield.regionVerdicts.induct
    (motive2 := fun parent regionIndex b =>
      allVerdict ((yieldBlockObligations registry types parent
          regionIndex b).map ((fun f =>
            f.eval (fun _ => none) oracle) ∘
            ResidualObligation.formula)) =
        allVerdict (Yield.blockVerdicts registry types parent
          regionIndex b))
    (motive3 := fun parent regionIndex op =>
      allVerdict ((yieldOpObligations registry types parent
          regionIndex op).map ((fun f =>
            f.eval (fun _ => none) oracle) ∘
            ResidualObligation.formula)) =
        allVerdict (Yield.opVerdicts registry types parent
          regionIndex op))
    (motive4 := fun parent regionIndex regions =>
      allVerdict ((yieldRegionsObligations registry types
          parent regionIndex regions).map ((fun f =>
            f.eval (fun _ => none) oracle) ∘
            ResidualObligation.formula)) =
        allVerdict (Yield.regionsVerdicts registry types parent
          regionIndex regions)) with
  | case1 parent regionIndex kind blocks ih =>
      simp only [yieldRegionObligations, Yield.regionVerdicts]
      exact allVerdict_flatMap_obligations ih
  | case2 parent regionIndex id args ops ih =>
      simp only [yieldBlockObligations, Yield.blockVerdicts]
      exact allVerdict_flatMap_obligations ih
  | case3 parent regionIndex op _ ih =>
      simp only [yieldOpObligations, Yield.opVerdicts,
        List.map_append, allVerdict_append]
      rw [ih]
      congr 1
      -- Per-edge conjunctions are the edge verdicts, so the
      -- flat-mapped obligations conjoin to the mapped edge
      -- verdicts: rejection and unknown are preserved member
      -- by member.
      have hedge : ∀ e,
            allVerdict ((yieldEdgeObligations types parent
                regionIndex e op).map ((fun f =>
                  f.eval (fun _ => none) oracle) ∘
                  ResidualObligation.formula)) =
              Yield.edgeVerdict types parent e op.operands := by
          intro e
          have h := yieldEdgeObligations_eval oracle types
            parent regionIndex e op
          rwa [eval_andFormula, List.map_map] at h
      induction registry.filter (fun e => e.matches
            (parent.map Operation.decl) regionIndex op.decl) with
      | nil => rfl
      | cons e es ihes =>
            simp only [List.flatMap_cons, List.map_append,
              List.map_cons, allVerdict_append, allVerdict]
            rw [hedge e, ihes]
  | case4 parent regionIndex =>
      simp [yieldRegionsObligations, Yield.regionsVerdicts,
        allVerdict]
  | case5 parent regionIndex region regions ih1 ih2 =>
      simp only [yieldRegionsObligations,
        Yield.regionsVerdicts, List.map_append,
        allVerdict_append, ih1, ih2]

/-- The yield obligations of a definition under a registry:
the per-edge obligations of its body, with operand types
carried as in the graph judgment. -/
def yieldObligations (registry : List Yield.Edge)
    (d : Definition) : List ResidualObligation :=
  yieldRegionObligations registry
    (d.graph.boundary.inputs ++
      Typing.regionTypedDefs d.graph.body) none 0 d.graph.body

/-- Definition-level yield carriage is exact: the conjunction
of the named per-edge obligations evaluates to the graph's
yield verdict under the same registry, in all three values.
Exactness is registry-relative; a terminator the registry
does not declare is judged by neither side. -/
theorem yieldObligations_eval (oracle : Oracle)
    (registry : List Yield.Edge) (d : Definition) :
    (andFormula ((yieldObligations registry d).map
        ResidualObligation.formula)).eval
        (fun _ => none) oracle =
      Yield.graphVerdict registry d.graph := by
  unfold yieldObligations Yield.graphVerdict
  exact yieldRegionObligations_eval oracle registry _ none 0 _

/-- Every yield obligation of a yield-accepting definition
accepts, and a definite yield rejection rejects a named
per-edge obligation: acceptance and rejection are both
componentwise over the named edges. -/
theorem yieldObligation_eval_accept_of_yield_accept
    {registry : List Yield.Edge} {d : Definition}
    {obligation : ResidualObligation}
    (hmem : obligation ∈ yieldObligations registry d)
    (h : Yield.graphVerdict registry d.graph = .accept)
    (oracle : Oracle) :
    obligation.formula.eval (fun _ => none) oracle =
      .accept := by
  have hconj := yieldObligations_eval oracle registry d
  rw [h] at hconj
  exact (obligations_accept_iff.mp hconj) obligation hmem

theorem exists_yieldObligation_reject_of_yield_reject
    {registry : List Yield.Edge} {d : Definition}
    (h : Yield.graphVerdict registry d.graph = .reject)
    (oracle : Oracle) :
    ∃ obligation ∈ yieldObligations registry d,
      obligation.formula.eval (fun _ => none) oracle =
        .reject := by
  have hconj := yieldObligations_eval oracle registry d
  rw [h] at hconj
  exact obligations_reject_iff.mp hconj

/-- The residual obligations of one operation instance against
its declaration: the whole-operation formula, one
ground-instantiated obligation per slot kind, the named
conformance obligations, region-kind agreement, and the trait
obligations. A missing declaration contributes the named opaque
obligation and the trait obligations, but no slot or
region-kind obligations, since no schema declares slots or
kinds to judge against; nested regions contribute their own
obligations separately. -/
def opObligations (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    List ResidualObligation :=
  (match ctx.environment.lookup op.decl with
   | none =>
       [⟨.missingDeclaration, op.decl,
         .opaque
           ⟨"missing-declaration:" ++ op.decl.dialect ++ "." ++
               op.decl.name,
            [.wholeOp], "residual derivation"⟩⟩]
   | some d =>
       [⟨.wholeOp, op.decl, d.schema.formula⟩,
        ⟨.operandSlots, op.decl,
          segmentedPortsResidual d.schema "operandSegmentSizes"
            d.schema.operands
            (op.operands.map (Typing.typeOf? types)) op⟩,
        ⟨.resultSlots, op.decl,
          segmentedPortsResidual d.schema "resultSegmentSizes"
            d.schema.results
            (op.results.map (fun p => some p.2)) op⟩,
        ⟨.propertyValues, op.decl,
          attrResidual d.schema.properties op.properties⟩,
        ⟨.inherentAttrValues, op.decl,
          attrResidual d.schema.inherentAttrs op.inherentAttrs⟩,
        ⟨.regionSlots, op.decl,
          bindingResidual RegionSlot.arity
            (fun slot _ => slot.constraint)
            d.schema.regions op.regions⟩,
        ⟨.successorSlots, op.decl,
          bindingResidual SuccessorSlot.arity
            (fun slot _ => slot.constraint)
            d.schema.successors op.successors⟩,
        ⟨.regionKindAgreement, op.decl, verdictFormula
          (regionKindsVerdict d.schema.regions op.regions)⟩] ++
       conformanceObligations
         (Linalg.knownDiscardable d.structured) d.schema op) ++
    traitObligations ctx types ancestors op

mutual

/-- Residual obligations of a region: its entry-predecessor
obligation, attributed to the enclosing operation or definition,
and its blocks' obligations, under the enclosing judgment's
terminator exemption for this region. -/
def regionObligations (ctx : DeclarationContext)
    (types : List (ValueId × Term)) : Region →
    WellFormed.Ancestors → Verdict → CtorId →
    List ResidualObligation
  | ⟨kind, blocks⟩, ancestors, noTerminator, owner =>
      ⟨.entryPredecessor, owner, verdictFormula
        (WellFormed.entryPredecessorVerdict ⟨kind, blocks⟩)⟩ ::
        blocks.flatMap (fun b => blockObligations ctx types b
          ancestors (blocks.length == 1) noTerminator owner)

/-- Residual obligations of a block: its terminator-discipline
obligation and its operations' obligations. -/
def blockObligations (ctx : DeclarationContext)
    (types : List (ValueId × Term)) : Block →
    WellFormed.Ancestors → Bool → Verdict → CtorId →
    List ResidualObligation
  | ⟨bid, args, ops⟩, ancestors, singleBlock, noTerminator,
      owner =>
      ⟨.terminatorDiscipline, owner, verdictFormula
        (WellFormed.blockVerdict ctx singleBlock noTerminator
          ⟨bid, args, ops⟩)⟩ ::
        ops.flatMap (fun op =>
          opObligationsDeep ctx types op ancestors)

/-- Residual obligations of an operation and, recursively, of
every operation in its nested regions, under the ancestor chain
and terminator exemption the graph judgment computes there. -/
def opObligationsDeep (ctx : DeclarationContext)
    (types : List (ValueId × Term)) : Operation →
    WellFormed.Ancestors → List ResidualObligation
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩, ancestors =>
      opObligations ctx types ancestors
          ⟨decl, operands, results, properties, inherentAttrs,
            discardableAttrs, successors, regions⟩ ++
        regions.flatMap (fun r => regionObligations ctx types r
          (decl :: ancestors.1, ancestors.2)
          (ctx.traitVerdict decl WellFormed.noTerminatorTraitId)
          decl)

end

theorem opObligationsDeep_eq (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    opObligationsDeep ctx types op ancestors =
      opObligations ctx types ancestors op ++
        op.regions.flatMap (fun r =>
          regionObligations ctx types r
            (op.decl :: ancestors.1, ancestors.2)
            (ctx.traitVerdict op.decl
              WellFormed.noTerminatorTraitId) op.decl) := by
  cases op
  simp [opObligationsDeep]

namespace Definition

/-- The residual obligations of a definition: the named internal
obligations of the unfolded graph, with operand types carried by
the boundary inputs and the graph's own typed definitions, as in
the graph judgment, together with the graph's typing-coherence,
structural, dominance, and per-edge yield obligations under
the registry the graph judgment consumes, and the context's
own well-formedness obligation. `noTerminator` is the enclosing
judgment's terminator exemption for the composite operation,
carried as a parameter because the definition does not declare
it. -/
def residualObligations (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) :
    List ResidualObligation :=
  regionObligations ctx
    (d.graph.boundary.inputs ++
      Typing.regionTypedDefs d.graph.body)
    d.graph.body ([], false) noTerminator d.id ++
    typingObligations d ++
    structuralObligations ctx.environment d ++
    dominanceObligations d ++
    yieldObligations Yield.defaultRegistry d ++
    [⟨.contextWellFormed, d.id,
      verdictFormula ctx.wellFormedVerdict⟩]

/-- The residual formula of a definition: the conjunction of its
residual obligations. -/
def residualFormula (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) : Formula :=
  andFormula ((d.residualObligations ctx noTerminator).map
    ResidualObligation.formula)

/-- The residual projection: the port projection with the residual
formula in place of `top`. Boundary slots are unchanged; what
changes is that internal declared constraints now judge the
instance. -/
def residualProjection (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) : OpSchema :=
  { d.portProjection with
    formula := residualFormula ctx noTerminator d }

end Definition

/-- Every residual obligation of an accepted region accepts:
entry-predecessor and terminator discipline, slot satisfaction,
whole-operation formulas, binding obligations, region-kind
agreement, and trait obligations of every internal operation at
every depth are discharged by the region judgment's acceptance.
Typing, structural, dominance, yield, and context obligations
are carried separately. -/
theorem regionObligations_eval_accept_of_regionVerdict
    {ctx : DeclarationContext} {oracle : Oracle} :
    ∀ (fuel : Nat) (noTerminator : Verdict)
      (types : List (ValueId × Term))
      (ancestors : WellFormed.Ancestors) (owner : CtorId)
      (r : Region),
      WellFormed.regionVerdict ctx oracle types ancestors fuel
        noTerminator r = .accept →
      ∀ obligation ∈
        regionObligations ctx types r ancestors noTerminator
          owner,
        obligation.formula.eval (fun _ => none) oracle =
          .accept := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      intro noTerminator types ancestors owner r h obligation
        hobligation
      cases fuel with
      | zero => simp [WellFormed.regionVerdict] at h
      | succ fuel =>
          have hall := allVerdict_accept_iff.mp h
          obtain ⟨kind, blocks⟩ := r
          simp only [regionObligations, List.mem_cons,
            List.mem_flatMap] at hobligation
          cases hobligation with
          | inl hobligation =>
              subst hobligation
              rw [eval_verdictFormula]
              exact hall _ (by simp)
          | inr hobligation =>
              obtain ⟨b, hb, hobligation⟩ := hobligation
              obtain ⟨bid, args, ops⟩ := b
              simp only [blockObligations, List.mem_cons,
                List.mem_flatMap] at hobligation
              cases hobligation with
              | inl hobligation =>
                  subst hobligation
                  rw [eval_verdictFormula]
                  apply hall
                  simp only [List.mem_append, List.mem_cons]
                  exact Or.inl (Or.inr (List.mem_map.mpr
                    ⟨(⟨bid, args, ops⟩ : Block), hb, rfl⟩))
              | inr hobligation =>
                  obtain ⟨op, hop, hobligation⟩ := hobligation
                  have hopv : WellFormed.opVerdict ctx oracle types
                      ancestors fuel op = .accept := by
                    apply hall
                    simp only [List.mem_append, List.mem_cons]
                    exact Or.inr (List.mem_flatMap.mpr
                      ⟨(⟨bid, args, ops⟩ : Block), hb,
                       List.mem_map.mpr ⟨op, hop, rfl⟩⟩)
                  cases fuel with
                  | zero => simp [WellFormed.opVerdict] at hopv
                  | succ fuel =>
                      unfold WellFormed.opVerdict at hopv
                      have hdeclared :=
                        (Verdict.and_accept_iff.mp hopv).1
                      have htraits :=
                        (Verdict.and_accept_iff.mp
                          (Verdict.and_accept_iff.mp hopv).2).1
                      have hregions :=
                        (Verdict.and_accept_iff.mp
                          (Verdict.and_accept_iff.mp hopv).2).2
                      simp only [opObligationsDeep_eq,
                        List.mem_append, List.mem_flatMap]
                        at hobligation
                      cases hobligation with
                      | inl hobligation =>
                          unfold opObligations at hobligation
                          obtain hobligation | hobligation :=
                            List.mem_append.mp hobligation
                          · cases hlookup :
                                ctx.environment.lookup op.decl with
                            | none =>
                                simp [hlookup] at hdeclared
                            | some d =>
                                simp only [hlookup,
                                  List.mem_append] at hobligation
                                have hinstanceAccept :=
                                  Satisfaction.instanceVerdictWith_accept_iff.mp
                                    (by simpa [hlookup]
                                      using hdeclared)
                                have hinstance :=
                                  hinstanceAccept.2.2
                                cases hobligation with
                                | inr hobligation =>
                                    exact
                                      conformanceObligation_eval_accept_of_conformance
                                        hobligation
                                        hinstanceAccept.1 oracle
                                | inl hobligation =>
                                simp only [List.mem_cons,
                                  List.not_mem_nil, or_false]
                                  at hobligation
                                obtain ⟨hoperands, hresults,
                                  hproperties, hinherent,
                                  hregionSlots, hsuccessorSlots,
                                  hwhole⟩ :=
                                  Satisfaction.opVerdict_accept_iff.mp
                                    hinstance
                                rcases hobligation with
                                  rfl | rfl | rfl | rfl | rfl |
                                  rfl | rfl | rfl
                                · exact hwhole
                                · exact
                                    segmentedPortsResidual_accept_of
                                    oracle d.schema
                                    "operandSegmentSizes"
                                    d.schema.operands
                                    (op.operands.map
                                      (Typing.typeOf? types))
                                    op hoperands
                                · exact
                                    segmentedPortsResidual_accept_of
                                    oracle d.schema
                                    "resultSegmentSizes"
                                    d.schema.results
                                    (op.results.map
                                      (fun p => some p.2))
                                    op hresults
                                · rw [eval_attrResidual]
                                  exact hproperties
                                · rw [eval_attrResidual]
                                  exact hinherent
                                · exact
                                    bindingResidual_accept_of_bindingsVerdict
                                    (fun slot _ => rfl)
                                    d.schema.regions op.regions
                                    hregionSlots
                                · exact
                                    bindingResidual_accept_of_bindingsVerdict
                                    (fun slot _ => rfl)
                                    d.schema.successors
                                    op.successors hsuccessorSlots
                                · rw [eval_verdictFormula]
                                  exact hinstanceAccept.2.1
                          · -- Trait obligations: each component
                            -- accepts because their conjunction
                            -- does.
                            unfold traitObligations at hobligation
                            obtain ⟨v, hv, rfl⟩ :=
                              List.mem_map.mp hobligation
                            rw [eval_verdictFormula]
                            exact allVerdict_accept_iff.mp
                              htraits v hv
                      | inr hobligation =>
                          obtain ⟨r, hr, hobligation⟩ :=
                            hobligation
                          have hrVerdict :
                              WellFormed.regionVerdict ctx oracle
                                types
                                (op.decl :: ancestors.1,
                                  ancestors.2) fuel
                                (ctx.traitVerdict op.decl
                                  WellFormed.noTerminatorTraitId)
                                r = .accept :=
                            allVerdict_accept_iff.mp hregions _
                              (List.mem_map.mpr ⟨r, hr, rfl⟩)
                          exact ih fuel (by omega) _ types _ _
                            r hrVerdict obligation hobligation

/-- An accepted region verdict together with accepted typing
coherence, structural shape, dominance, yield forwarding, and
context well-formedness accepts the residual formula: every
named obligation accepts, so their conjunction accepts. No
hypothesis alone suffices now that all obligation families
are carried. -/
theorem residualFormula_eval_accept_of_regionVerdict
    {ctx : DeclarationContext} {oracle : Oracle} {fuel : Nat}
    {noTerminator : Verdict} {d : Definition}
    (h : WellFormed.regionVerdict ctx oracle
        (d.graph.boundary.inputs ++
          Typing.regionTypedDefs d.graph.body)
        ([], false) fuel noTerminator d.graph.body = .accept)
    (htyping : Typing.graphVerdict d.graph = .accept)
    (hstructural :
      Graph.structuralVerdict ctx.environment fuel d.graph =
        .accept)
    (hdominance : Dominance.graphVerdict fuel d.graph =
      .accept)
    (hyield : Yield.graphVerdict Yield.defaultRegistry d.graph =
      .accept)
    (hcontext : ctx.wellFormedVerdict = .accept) :
    (d.residualFormula ctx noTerminator).eval
        (fun _ => none) oracle =
      .accept := by
  unfold Definition.residualFormula
  rw [obligations_accept_iff]
  intro obligation hobligation
  unfold Definition.residualObligations at hobligation
  obtain hobligation | hobligation :=
    List.mem_append.mp hobligation
  · obtain hobligation | hobligation :=
      List.mem_append.mp hobligation
    · obtain hobligation | hobligation :=
        List.mem_append.mp hobligation
      · obtain hobligation | hobligation :=
          List.mem_append.mp hobligation
        · obtain hobligation | hobligation :=
            List.mem_append.mp hobligation
          · exact regionObligations_eval_accept_of_regionVerdict
              fuel noTerminator _ ([], false) d.id d.graph.body h
              obligation hobligation
          · exact typingObligation_eval_accept_of_typing
              hobligation htyping oracle
        · exact
            structuralObligation_eval_accept_of_structural_accept
            hstructural obligation hobligation
      · exact dominanceObligation_eval_accept_of_dominance_accept
          hdominance obligation hobligation
    · exact yieldObligation_eval_accept_of_yield_accept
        hobligation hyield oracle
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
      at hobligation
    subst hobligation
    rw [eval_verdictFormula]
    exact hcontext

/-- The residual projection refines the port projection: carrying
internal obligations only shrinks acceptance and grows rejection. -/
theorem Definition.residualProjection_refines_projection
    (ctx : DeclarationContext) (noTerminator : Verdict)
    (d : Definition) :
    SchemaRefines (d.residualProjection ctx noTerminator)
      d.portProjection := by
  show SchemaRefines
    { d.portProjection with
      formula := d.residualFormula ctx noTerminator }
    { d.portProjection with formula := .top }
  apply SchemaRefines.of_formulaRefines
  intro env oracle
  exact ⟨fun _ => Formula.eval_top env oracle,
    fun h => by simp [Formula.eval] at h⟩

/-- Under fuel adequacy, the use judgment refines the residual
projection. Acceptance of a use accepts the residual, because the
unfolded graph accepted; rejection by the residual projection
rejects the use, either through the shared boundary components or
through a rejected internal obligation, which the adequate graph
judgment cannot accept or leave undecided. -/
theorem Definition.use_refines_residualProjection
    {ctx : DeclarationContext} {fuel : Nat}
    {noTerminator : Verdict} {d : Definition}
    (hadequate : ∀ oracle,
      WellFormed.regionVerdict ctx oracle
          (d.graph.boundary.inputs ++
            Typing.regionTypedDefs d.graph.body)
          ([], false) fuel noTerminator d.graph.body ≠
        .unknown ∧
      Graph.structuralVerdict ctx.environment fuel d.graph ≠
        .unknown ∧
      Dominance.graphVerdict fuel d.graph ≠ .unknown) :
    VerdictRefines
      (fun oracle types op =>
        d.useVerdict ctx oracle fuel noTerminator types op)
      (fun oracle types op =>
        Satisfaction.instanceVerdict oracle types
          (d.residualProjection ctx noTerminator) op) := by
  intro oracle types op
  constructor
  · intro huse
    obtain ⟨-, hgraph, hprojection⟩ :=
      Definition.useVerdict_accept_iff.mp huse
    have hresidual :
        (d.residualFormula ctx noTerminator).eval
            (fun _ => none) oracle = .accept :=
      residualFormula_eval_accept_of_regionVerdict
        (WellFormed.graphVerdict_accept hgraph).2.2.2.2.2
        (WellFormed.graphVerdict_accept hgraph).2.2.2.1
        (WellFormed.graphVerdict_accept hgraph).2.1
        (WellFormed.graphVerdict_accept hgraph).2.2.1
        (WellFormed.graphVerdict_accept hgraph).2.2.2.2.1
        (WellFormed.graphVerdict_accept hgraph).1
    obtain ⟨hconf, hkind, hsat⟩ :=
      Satisfaction.instanceVerdict_accept_iff.mp hprojection
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
      Satisfaction.opVerdict_accept_iff.mp hsat
    apply Satisfaction.instanceVerdict_accept_iff.mpr
    refine ⟨hconf, hkind, ?_⟩
    apply Satisfaction.opVerdict_accept_iff.mpr
    exact ⟨h1, h2, h3, h4, h5, h6, hresidual⟩
  · intro hresidualInstance
    have hprojectionReject :
        Satisfaction.instanceVerdict oracle types
            d.portProjection op = .reject →
          d.useVerdict ctx oracle fuel noTerminator types op =
            .reject :=
      (Definition.use_refines_projection ctx fuel noTerminator
        d oracle types op).2
    rcases Satisfaction.instanceVerdict_reject_iff.mp
        hresidualInstance with hconf | hkind | hsat
    · apply hprojectionReject
      exact Satisfaction.instanceVerdict_reject_iff.mpr (Or.inl hconf)
    · apply hprojectionReject
      exact Satisfaction.instanceVerdict_reject_iff.mpr
        (Or.inr (Or.inl hkind))
    · rcases Satisfaction.opVerdict_reject_iff.mp hsat with
        h1 | h2 | h3 | h4 | h5 | h6 | h7
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr (Or.inl h1))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inl h2)))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inr (Or.inl h3))))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))))
      · apply hprojectionReject
        exact Satisfaction.instanceVerdict_reject_iff.mpr
          (Or.inr (Or.inr
            (Satisfaction.opVerdict_reject_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl h6)))))))))
      · -- The residual formula itself rejects, so a named
        -- obligation rejects. Each obligation family turns that
        -- rejection into rejection of its graph component: slot
        -- obligations through the region judgment (adequacy
        -- excludes its unknown), typing and context obligations
        -- through exact carriage, and structural and dominance
        -- obligations through exact carriage at decided
        -- verdicts (adequacy excludes their fuel unknowns).
        apply Definition.use_reject_of_graph_reject
        have h7' : (andFormula
            ((d.residualObligations ctx noTerminator).map
            ResidualObligation.formula)).eval (fun _ => none)
            oracle = .reject := h7
        obtain ⟨obligation, hobligation, hreject⟩ :=
          obligations_reject_iff.mp h7'
        unfold Definition.residualObligations at hobligation
        obtain hobligation | hobligation :=
          List.mem_append.mp hobligation
        · obtain hobligation | hobligation :=
            List.mem_append.mp hobligation
          · obtain hobligation | hobligation :=
              List.mem_append.mp hobligation
            · obtain hobligation | hobligation :=
                List.mem_append.mp hobligation
              · obtain hobligation | hobligation :=
                  List.mem_append.mp hobligation
                · by_cases hregion :
                      WellFormed.regionVerdict ctx oracle
                        (d.graph.boundary.inputs ++
                          Typing.regionTypedDefs d.graph.body)
                        ([], false) fuel noTerminator d.graph.body =
                        .accept
                  · have haccept :=
                      regionObligations_eval_accept_of_regionVerdict
                        fuel noTerminator _ ([], false) d.id
                        d.graph.body hregion obligation hobligation
                    rw [hreject] at haccept
                    simp at haccept
                  · have hregionReject :
                        WellFormed.regionVerdict ctx oracle
                          (d.graph.boundary.inputs ++
                            Typing.regionTypedDefs d.graph.body)
                          ([], false) fuel noTerminator d.graph.body =
                          .reject := by
                      cases hv : WellFormed.regionVerdict ctx oracle
                          (d.graph.boundary.inputs ++
                            Typing.regionTypedDefs d.graph.body)
                          ([], false) fuel noTerminator d.graph.body with
                      | accept => exact absurd hv hregion
                      | reject => rfl
                      | unknown =>
                          exact absurd hv (hadequate oracle).1
                    unfold WellFormed.graphVerdict
                    exact allVerdict_reject_of_mem (by simp)
                      hregionReject
                · have htypingReject :
                      Typing.graphVerdict d.graph = .reject := by
                    have hconj := obligations_reject_iff.mpr
                      ⟨obligation, hobligation, hreject⟩
                    rw [typingObligations_eval] at hconj
                    exact hconj
                  unfold WellFormed.graphVerdict
                  exact allVerdict_reject_of_mem (by simp)
                    htypingReject
              · have hstructuralReject :
                    Graph.structuralVerdict ctx.environment fuel
                        d.graph = .reject := by
                  have hconj := obligations_reject_iff.mpr
                    ⟨obligation, hobligation, hreject⟩
                  rw [structuralObligations_eval_eq_of_ne_unknown
                    (hadequate oracle).2.1] at hconj
                  exact hconj
                unfold WellFormed.graphVerdict
                exact allVerdict_reject_of_mem (by simp)
                  hstructuralReject
            · have hdominanceReject :
                  Dominance.graphVerdict fuel d.graph = .reject := by
                have hconj := obligations_reject_iff.mpr
                  ⟨obligation, hobligation, hreject⟩
                rw [dominanceObligations_eval_eq_of_ne_unknown
                  (hadequate oracle).2.2] at hconj
                exact hconj
              unfold WellFormed.graphVerdict
              exact allVerdict_reject_of_mem (by simp)
                hdominanceReject
          · have hyieldReject :
                Yield.graphVerdict Yield.defaultRegistry
                    d.graph = .reject := by
              have hconj := obligations_reject_iff.mpr
                ⟨obligation, hobligation, hreject⟩
              rw [yieldObligations_eval] at hconj
              exact hconj
            unfold WellFormed.graphVerdict
            exact allVerdict_reject_of_mem (by simp)
              hyieldReject

        · simp only [List.mem_cons, List.not_mem_nil, or_false]
            at hobligation
          subst hobligation
          rw [eval_verdictFormula] at hreject
          unfold WellFormed.graphVerdict
          exact allVerdict_reject_of_mem (by simp) hreject

/-- A rejected residual obligation rejects the residual formula:
the conjunction neither hides a definite obligation rejection nor
needs the remaining obligations decided. -/
theorem Definition.residualFormula_reject_of_mem
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {d : Definition}
    {oracle : Oracle} {obligation : ResidualObligation}
    (hmem : obligation ∈
      d.residualObligations ctx noTerminator)
    (h : obligation.formula.eval (fun _ => none) oracle =
      .reject) :
    (d.residualFormula ctx noTerminator).eval
        (fun _ => none) oracle =
      .reject := by
  unfold Definition.residualFormula
  rw [eval_andFormula]
  exact allVerdict_reject_of_mem
    (List.mem_map.mpr ⟨obligation.formula,
      List.mem_map.mpr ⟨obligation, hmem, rfl⟩, rfl⟩) h

/-- If every residual obligation accepts, the residual formula
accepts. -/
theorem Definition.residualFormula_accept_of_forall
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {d : Definition} {oracle : Oracle}
    (h : ∀ obligation ∈
        d.residualObligations ctx noTerminator,
      obligation.formula.eval (fun _ => none) oracle = .accept) :
    (d.residualFormula ctx noTerminator).eval
        (fun _ => none) oracle =
      .accept := by
  unfold Definition.residualFormula
  rw [eval_andFormula, List.map_map, allVerdict_accept_iff]
  intro v hv
  obtain ⟨obligation, hobligation, rfl⟩ := List.mem_map.mp hv
  exact h obligation hobligation

-- Variables occurring in a term: the parameters a boundary
-- instance may assign when the term is a boundary type.
mutual

def Term.vars : Term → List Nat
  | .ctor _ _ params => Term.varsList params
  | .var v => [v]
  | .int _ => []
  | .str _ => []

def Term.varsList : List Term → List Nat
  | [] => []
  | t :: ts => t.vars ++ Term.varsList ts

end

/-- A boundary assignment: terms for the variables occurring in
a definition's boundary types, supplied by the boundary
instance at a use site. It assigns nothing else; restriction
to boundary variables is by construction in
`Definition.instantiate`. -/
abbrev BoundaryAssignment := Nat → Option Term

namespace Definition

/-- The variables a boundary instance of this definition may
assign: those occurring in its boundary input and output
types. -/
def boundaryVars (d : Definition) : List Nat :=
  (d.graph.boundary.inputs ++ d.graph.boundary.outputs).flatMap
    (fun p => p.2.vars)

/-- An assignment restricted to the boundary variables:
internal-only variables read as unassigned whatever the caller
supplied, so a boundary instance cannot decide an internal
unknown in the body's place. -/
def restrictedAssignment (d : Definition)
    (env : BoundaryAssignment) : BoundaryAssignment :=
  fun v => if v ∈ d.boundaryVars then env v else none

theorem restrictedAssignment_of_not_mem {d : Definition}
    {env : BoundaryAssignment} {v : Nat}
    (h : v ∉ d.boundaryVars) :
    d.restrictedAssignment env v = none := by
  simp [restrictedAssignment, h]

theorem restrictedAssignment_of_mem {d : Definition}
    {env : BoundaryAssignment} {v : Nat}
    (h : v ∈ d.boundaryVars) :
    d.restrictedAssignment env v = env v := by
  simp [restrictedAssignment, h]

end Definition

-- Substitute an assignment through the carried terms of a
-- region: block argument types, result types, and attribute
-- values at every depth. Identities, operands, and successors
-- are untouched; instantiation changes terms, not structure.
mutual

def Region.instantiateTerms (env : BoundaryAssignment) :
    Region → Region
  | ⟨kind, blocks⟩ =>
      ⟨kind, blocks.map (Block.instantiateTerms env)⟩

def Block.instantiateTerms (env : BoundaryAssignment) :
    Block → Block
  | ⟨id, args, ops⟩ =>
      ⟨id, args.map (fun p => (p.1, p.2.subst env)),
       ops.map (Operation.instantiateTerms env)⟩

def Operation.instantiateTerms (env : BoundaryAssignment) :
    Operation → Operation
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩ =>
      ⟨decl, operands,
       results.map (fun p => (p.1, p.2.subst env)),
       properties.map (fun p => (p.1, p.2.subst env)),
       inherentAttrs.map (fun p => (p.1, p.2.subst env)),
       discardableAttrs.map (fun p => (p.1, p.2.subst env)),
       successors,
       regions.map (Region.instantiateTerms env)⟩

end

private theorem map_pair_subst_none {α : Type}
    (ps : List (α × Term)) :
    ps.map (fun p => (p.1, p.2.subst (fun _ => none))) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, t⟩ := p
      simp [Term.subst_none, ih]

mutual

/-- The empty assignment instantiates nothing: ground carriage
is the empty boundary instance, not a separate judgment. -/
theorem Region.instantiateTerms_none :
    ∀ r : Region, r.instantiateTerms (fun _ => none) = r
  | ⟨kind, blocks⟩ => by
      simp only [Region.instantiateTerms,
        Block.instantiateTerms_none_list blocks]

theorem Block.instantiateTerms_none_list :
    ∀ bs : List Block,
      bs.map (Block.instantiateTerms (fun _ => none)) = bs
  | [] => rfl
  | b :: bs => by
      simp only [List.map_cons,
        Block.instantiateTerms_none b,
        Block.instantiateTerms_none_list bs]

theorem Block.instantiateTerms_none :
    ∀ b : Block, b.instantiateTerms (fun _ => none) = b
  | ⟨id, args, ops⟩ => by
      simp only [Block.instantiateTerms, map_pair_subst_none,
        Operation.instantiateTerms_none_list ops]

theorem Operation.instantiateTerms_none_list :
    ∀ ops : List Operation,
      ops.map (Operation.instantiateTerms (fun _ => none)) = ops
  | [] => rfl
  | op :: ops => by
      simp only [List.map_cons,
        Operation.instantiateTerms_none op,
        Operation.instantiateTerms_none_list ops]

theorem Operation.instantiateTerms_none :
    ∀ op : Operation,
      op.instantiateTerms (fun _ => none) = op
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩ => by
      simp only [Operation.instantiateTerms,
        map_pair_subst_none,
        Region.instantiateTerms_none_list regions]

theorem Region.instantiateTerms_none_list :
    ∀ rs : List Region,
      rs.map (Region.instantiateTerms (fun _ => none)) = rs
  | [] => rfl
  | r :: rs => by
      simp only [List.map_cons,
        Region.instantiateTerms_none r,
        Region.instantiateTerms_none_list rs]

end

namespace Definition

/-- The definition at a boundary assignment: boundary types
and every carried term in the body instantiated by the
assignment restricted to boundary variables. The body
structure is unchanged; what the instance supplies is terms
for the boundary parameters, and internal obligations are
then judged on the instantiated body, not frozen at the
declared boundary. -/
def instantiate (env : BoundaryAssignment) (d : Definition) :
    Definition :=
  let env' := d.restrictedAssignment env
  ⟨d.id,
   ⟨⟨d.graph.boundary.inputs.map
        (fun p => (p.1, p.2.subst env')),
      d.graph.boundary.outputs.map
        (fun p => (p.1, p.2.subst env'))⟩,
    d.graph.body.instantiateTerms env'⟩,
   d.provenance⟩

/-- The empty assignment is the declared boundary itself. -/
theorem instantiate_none (d : Definition) :
    d.instantiate (fun _ => none) = d := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  show (⟨id,
    ⟨⟨inputs.map (fun p => (p.1, p.2.subst
          (restrictedAssignment
            ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩
            (fun _ => none)))),
      outputs.map (fun p => (p.1, p.2.subst
          (restrictedAssignment
            ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩
            (fun _ => none))))⟩,
     body.instantiateTerms
       (restrictedAssignment
         ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩
         (fun _ => none))⟩,
    provenance⟩ : Definition) = _
  have henv : restrictedAssignment
      ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩
      (fun _ => none) = (fun _ => none) := by
    funext v
    simp [restrictedAssignment]
  rw [henv, map_pair_subst_none, map_pair_subst_none,
    Region.instantiateTerms_none]

/-- Residual obligations at a boundary assignment: the named
obligations of the instantiated body. Each obligation family
carriage theorem applies to the instantiated definition
verbatim, so parameterization neither gains nor loses a
verdict beyond what the assignment itself decides. -/
def residualObligationsAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (d : Definition) : List ResidualObligation :=
  (d.instantiate env).residualObligations ctx noTerminator

/-- The residual formula at a boundary assignment. -/
def residualFormulaAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (d : Definition) : Formula :=
  (d.instantiate env).residualFormula ctx noTerminator

/-- The residual projection at a boundary assignment: the
instantiated boundary ports with the parameterized residual
formula. This is a family of schemas indexed by boundary
instance, not yet one schema carrying the assignment
variables in its slots. -/
def residualProjectionAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (d : Definition) : OpSchema :=
  (d.instantiate env).residualProjection ctx noTerminator

/-- At the empty assignment the parameterized residual is the
ground residual, obligation for obligation. -/
theorem residualObligationsAt_none (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) :
    d.residualObligationsAt ctx noTerminator (fun _ => none) =
      d.residualObligations ctx noTerminator := by
  simp [residualObligationsAt, instantiate_none]

theorem residualFormulaAt_none (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) :
    d.residualFormulaAt ctx noTerminator (fun _ => none) =
      d.residualFormula ctx noTerminator := by
  simp [residualFormulaAt, instantiate_none]

theorem residualProjectionAt_none (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) :
    d.residualProjectionAt ctx noTerminator (fun _ => none) =
      d.residualProjection ctx noTerminator := by
  simp [residualProjectionAt, instantiate_none]

/-- A rejected parameterized obligation rejects the
parameterized residual formula: assignment decides boundary
parameters, it does not hide a definite rejection. -/
theorem residualFormulaAt_reject_of_mem
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {d : Definition}
    {oracle : Oracle} {obligation : ResidualObligation}
    (hmem : obligation ∈
      d.residualObligationsAt ctx noTerminator env)
    (h : obligation.formula.eval (fun _ => none) oracle =
      .reject) :
    (d.residualFormulaAt ctx noTerminator env).eval
        (fun _ => none) oracle = .reject :=
  residualFormula_reject_of_mem hmem h

/-- If every parameterized obligation accepts, the
parameterized residual formula accepts. -/
theorem residualFormulaAt_accept_of_forall
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {d : Definition}
    {oracle : Oracle}
    (h : ∀ obligation ∈
        d.residualObligationsAt ctx noTerminator env,
      obligation.formula.eval (fun _ => none) oracle =
        .accept) :
    (d.residualFormulaAt ctx noTerminator env).eval
        (fun _ => none) oracle = .accept :=
  residualFormula_accept_of_forall h

end Definition

/-! ## Internal variables as named existential residuals

Internal variables are retained, not eliminated. The formula
language has no existential connective, so eliminating a variable
in general would either choose a favorable witness and manufacture
acceptance, or demand every witness and manufacture rejection;
only a variable defined by an equality obligation admits exact
elimination, under the total-environment presentation below.
Retention is existential and two-sided, as in the predecessor
system's boundary equivalence: some internal witness accepts, or
every internal witness rejects, and the middle — no witness
accepts, some witness is undecided — stays `unknown` rather than
collapsing to either side.

A witness is an assignment to the internal variables only, and
the residual at a witness is re-derived from the instantiated
body, exactly as at a boundary assignment. Re-derivation, rather
than evaluating the ground residual formula under a witness
environment, is what keeps ground-carried obligations honest: a
verdict frozen as `unknownFormula` at derivation time cannot be
decided by assigning its sentinel variable, and a declaration
formula's free parameters — which are not body variables and
which no witness may choose — stay undecided. Boundary and
internal assignments compose by simultaneous substitution over
disjoint domains, so a boundary term mentioning an internal
variable name is inserted verbatim and is not captured by the
witness. Presenting the retained variables in one schema at a
use site requires renaming them apart from the use site's
names; that hygiene is discharged for the derived record by
uniform shift below, while deriving the renamed record from a
renamed definition remains named. -/

mutual

/-- The terms a region carries: block argument types, result
types, and attribute values at every depth. These are the terms
instantiation substitutes through, so their variables are the
variables a boundary assignment or an internal witness can
decide. -/
def Region.carriedTerms : Region → List Term
  | ⟨_, blocks⟩ => blocks.flatMap Block.carriedTerms

def Block.carriedTerms : Block → List Term
  | ⟨_, args, ops⟩ =>
      args.map Prod.snd ++ ops.flatMap Operation.carriedTerms

def Operation.carriedTerms : Operation → List Term
  | ⟨_, _, results, properties, inherentAttrs, discardableAttrs,
      _, regions⟩ =>
      results.map Prod.snd ++ properties.map Prod.snd ++
        inherentAttrs.map Prod.snd ++
        discardableAttrs.map Prod.snd ++
        regions.flatMap Region.carriedTerms

end

namespace Definition

/-- The variables occurring in the body's carried terms. -/
def bodyVars (d : Definition) : List Nat :=
  (d.graph.body.carriedTerms.flatMap Term.vars).eraseDup

/-- The internal variables of a definition: body variables that
are not boundary variables. They are retained as named
existential residuals; a boundary instance cannot assign them,
and the derivation does not eliminate them. -/
def internalVars (d : Definition) : List Nat :=
  d.bodyVars.filter (fun v => v ∉ d.boundaryVars)

theorem mem_internalVars {d : Definition} {v : Nat} :
    v ∈ d.internalVars ↔
      v ∈ d.bodyVars ∧ v ∉ d.boundaryVars := by
  simp [internalVars]

theorem internalVars_not_mem_boundary {d : Definition}
    {v : Nat} (h : v ∈ d.internalVars) :
    v ∉ d.boundaryVars :=
  (mem_internalVars.mp h).2

/-- Boundary and internal assignments composed over their
disjoint domains: a boundary variable reads the boundary
assignment, an internal variable reads the witness, and every
other variable reads as unassigned whatever either caller
supplied. Simultaneous substitution over this environment is
what prevents capture of a boundary term mentioning an internal
variable name. -/
def combinedAssignment (d : Definition)
    (env witness : BoundaryAssignment) : BoundaryAssignment :=
  fun v =>
    if v ∈ d.boundaryVars then env v
    else if v ∈ d.internalVars then witness v
    else none

theorem combinedAssignment_of_mem_boundary {d : Definition}
    {env witness : BoundaryAssignment} {v : Nat}
    (h : v ∈ d.boundaryVars) :
    d.combinedAssignment env witness v = env v := by
  simp [combinedAssignment, h]

theorem combinedAssignment_of_mem_internal {d : Definition}
    {env witness : BoundaryAssignment} {v : Nat}
    (h : v ∈ d.internalVars) :
    d.combinedAssignment env witness v = witness v := by
  simp [combinedAssignment, internalVars_not_mem_boundary h, h]

theorem combinedAssignment_of_not_mem {d : Definition}
    {env witness : BoundaryAssignment} {v : Nat}
    (hb : v ∉ d.boundaryVars) (hi : v ∉ d.internalVars) :
    d.combinedAssignment env witness v = none := by
  simp [combinedAssignment, hb, hi]

/-- The definition at a boundary assignment and an internal
witness, substituted simultaneously: boundary types and body
carried terms instantiate by the combined assignment, and
neither assignment is substituted into the other's terms. -/
def instantiateWith (env witness : BoundaryAssignment)
    (d : Definition) : Definition :=
  let env' := d.combinedAssignment env witness
  ⟨d.id,
   ⟨⟨d.graph.boundary.inputs.map
        (fun p => (p.1, p.2.subst env')),
      d.graph.boundary.outputs.map
        (fun p => (p.1, p.2.subst env'))⟩,
    d.graph.body.instantiateTerms env'⟩,
   d.provenance⟩

/-- With no witness, combined instantiation is boundary
instantiation: retaining internal variables changes nothing
until a witness is supplied. -/
theorem instantiateWith_none_witness
    (env : BoundaryAssignment) (d : Definition) :
    d.instantiateWith env (fun _ => none) =
      d.instantiate env := by
  have henv : d.combinedAssignment env (fun _ => none) =
      d.restrictedAssignment env := by
    funext v
    by_cases hb : v ∈ d.boundaryVars
    · rw [combinedAssignment_of_mem_boundary hb,
        restrictedAssignment_of_mem hb]
    · by_cases hi : v ∈ d.internalVars
      · rw [combinedAssignment_of_mem_internal hi,
          restrictedAssignment_of_not_mem hb]
      · rw [combinedAssignment_of_not_mem hb hi,
          restrictedAssignment_of_not_mem hb]
  simp [instantiateWith, instantiate, henv]

theorem instantiateWith_none_none (d : Definition) :
    d.instantiateWith (fun _ => none) (fun _ => none) = d := by
  rw [instantiateWith_none_witness, instantiate_none]

/-- A witness is determined by its values on the internal
variables: values elsewhere, including on boundary variables,
decide nothing. -/
theorem instantiateWith_witness_ext {d : Definition}
    {env w₁ w₂ : BoundaryAssignment}
    (h : ∀ v ∈ d.internalVars, w₁ v = w₂ v) :
    d.instantiateWith env w₁ = d.instantiateWith env w₂ := by
  have henv : d.combinedAssignment env w₁ =
      d.combinedAssignment env w₂ := by
    funext v
    by_cases hb : v ∈ d.boundaryVars
    · rw [combinedAssignment_of_mem_boundary hb,
        combinedAssignment_of_mem_boundary hb]
    · by_cases hi : v ∈ d.internalVars
      · rw [combinedAssignment_of_mem_internal hi,
          combinedAssignment_of_mem_internal hi, h v hi]
      · rw [combinedAssignment_of_not_mem hb hi,
          combinedAssignment_of_not_mem hb hi]
  simp [instantiateWith, henv]

/-- Residual obligations at a boundary assignment and an
internal witness: the named obligations of the simultaneously
instantiated body, re-derived rather than evaluated under a
witness environment. -/
def residualObligationsAtWith (ctx : DeclarationContext)
    (noTerminator : Verdict) (env witness : BoundaryAssignment)
    (d : Definition) : List ResidualObligation :=
  (d.instantiateWith env witness).residualObligations ctx
    noTerminator

/-- The residual formula at a boundary assignment and an
internal witness. -/
def residualFormulaAtWith (ctx : DeclarationContext)
    (noTerminator : Verdict) (env witness : BoundaryAssignment)
    (d : Definition) : Formula :=
  (d.instantiateWith env witness).residualFormula ctx
    noTerminator

theorem residualFormulaAtWith_none_witness
    (ctx : DeclarationContext) (noTerminator : Verdict)
    (env : BoundaryAssignment) (d : Definition) :
    d.residualFormulaAtWith ctx noTerminator env
        (fun _ => none) =
      d.residualFormulaAt ctx noTerminator env := by
  simp [residualFormulaAtWith, residualFormulaAt,
    instantiateWith_none_witness]

/-- Existential acceptance of the retained internal variables
at a boundary assignment: some witness for the internal
variables makes the re-derived residual accept. This is a
statement about the body, not a verdict the boundary instance
or the oracle supplies. -/
def residualExistsAcceptsAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (oracle : Oracle) (d : Definition) : Prop :=
  ∃ witness,
    (d.residualFormulaAtWith ctx noTerminator env witness).eval
        (fun _ => none) oracle = .accept

/-- Universal rejection of the retained internal variables at
a boundary assignment: every witness makes the re-derived
residual reject. Neither this nor existential acceptance need
hold; the undecided middle is `unknown`, not a collapse to
either side. -/
def residualAllRejectAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (oracle : Oracle) (d : Definition) : Prop :=
  ∀ witness,
    (d.residualFormulaAtWith ctx noTerminator env witness).eval
        (fun _ => none) oracle = .reject

/-- Ground acceptance is existential acceptance with the empty
witness: retention never loses an acceptance ground carriage
already had. -/
theorem residualExistsAcceptsAt_of_formulaAt_accept
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {oracle : Oracle}
    {d : Definition}
    (h : (d.residualFormulaAt ctx noTerminator env).eval
        (fun _ => none) oracle = .accept) :
    d.residualExistsAcceptsAt ctx noTerminator env oracle := by
  refine ⟨fun _ => none, ?_⟩
  rwa [residualFormulaAtWith_none_witness]

/-- Universal rejection rejects the ground residual, at the
empty witness: a definite rejection no witness escapes is
already a rejection with no witness supplied. -/
theorem residualFormulaAt_reject_of_allRejectAt
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {oracle : Oracle}
    {d : Definition}
    (h : d.residualAllRejectAt ctx noTerminator env oracle) :
    (d.residualFormulaAt ctx noTerminator env).eval
        (fun _ => none) oracle = .reject := by
  have hw := h (fun _ => none)
  rwa [residualFormulaAtWith_none_witness] at hw

/-- The two sides exclude each other: an accepting witness is
a witness universal rejection would have to reject. -/
theorem not_allRejectAt_of_existsAcceptsAt
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {oracle : Oracle}
    {d : Definition}
    (h : d.residualExistsAcceptsAt ctx noTerminator env oracle) :
    ¬ d.residualAllRejectAt ctx noTerminator env oracle := by
  obtain ⟨witness, hw⟩ := h
  intro hall
  rw [hall witness] at hw
  simp at hw

end Definition

/-- The principal residual as one named record: the residual
projection schema, its named obligations, and the internal
variables retained as existential residuals. The schema alone
does not present the internal variables; carrying them beside
it, named, is the modeling decision — eliminating them into
the schema formula is exact only for equality-defined
variables, under total environments. -/
structure PrincipalResidual where
  schema : OpSchema
  obligations : List ResidualObligation
  internalVars : List Nat

/-- Derive the principal residual record of a definition. -/
def Definition.principalResidual (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) :
    PrincipalResidual where
  schema := d.residualProjection ctx noTerminator
  obligations := d.residualObligations ctx noTerminator
  internalVars := d.internalVars

theorem Definition.principalResidual_internalVars
    (ctx : DeclarationContext) (noTerminator : Verdict)
    (d : Definition) :
    (d.principalResidual ctx noTerminator).internalVars =
      d.internalVars :=
  rfl

theorem Definition.principalResidual_schema
    (ctx : DeclarationContext) (noTerminator : Verdict)
    (d : Definition) :
    (d.principalResidual ctx noTerminator).schema =
      d.residualProjection ctx noTerminator :=
  rfl

/-! ## Equality-defined internal variable elimination

An internal variable defined by an equality obligation
`v = t`, with `v` not occurring in `t`, can be eliminated from
the presented obligation record by substituting `t` for `v`
throughout: no obligation formula then mentions `v`, and the
record's retained internal variables drop it. The equivalence
is two-sided — existential acceptance and universal rejection
over environments agreeing on the boundary variables, as in
the predecessor system's `elimTermEq` — but only over total
environments, which assign a ground term to every variable.
Totality is not a technicality. Over partial environments
elimination manufactures universal rejection: obligations
`v = i32` and `v = i64` are `unknown` at the empty
environment, while their elimination rejects there, so the
partial-witness semantics of `residualAllRejectAt` is not
identified with this presentation equivalence. Total witnesses
for re-derivation are justified below — a retained variable
denotes a carried term, and a partial witness is the absence
of a value, not a value — with the partial semantics retained
as one-sided approximations and total universal rejection
strictly stronger. Identifying re-derived and presented
verdicts family by family is taken up below, with the
remaining families named there, as do presenting the record as one
schema whose slots carry the assignment variables, and
automatic recognition and iterated elimination over several
definitions, in `Essence.ResidualElim`. Elimination here is
one variable at a time, by a supplied membership proof. -/

/-- The single-variable substitution environment. -/
def varSubst (v : Nat) (t : Term) : Nat → Option Term :=
  fun u => if u = v then some t else none

/-- An environment updated at one variable. -/
def updateEnv (env : Nat → Option Term) (v : Nat) (t : Term) :
    Nat → Option Term :=
  fun u => if u = v then some t else env u

theorem updateEnv_of_mem_ne {env : Nat → Option Term}
    {v u : Nat} {t : Term} (h : u ≠ v) :
    updateEnv env v t u = env u := by
  simp [updateEnv, h]

theorem updateEnv_self {env : Nat → Option Term} {v : Nat}
    {t : Term} : updateEnv env v t v = some t := by
  simp [updateEnv]

theorem updateEnv_eq_of_env_eq {env : Nat → Option Term}
    {v : Nat} {t : Term} (h : env v = some t) :
    updateEnv env v t = env := by
  funext u
  by_cases hu : u = v
  · subst hu
    rw [updateEnv_self, h]
  · exact updateEnv_of_mem_ne hu

mutual

/-- Term equality decided by `Term.beq` is equality: a ground
equality obligation that accepts identifies its two sides. -/
theorem Term.beq_eq : ∀ {a b : Term}, Term.beq a b = true → a = b
  | .ctor s₁ id₁ ps₁, .ctor s₂ id₂ ps₂, h => by
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hps⟩ := h
      rw [Term.beqList_eq hps]
  | .var a, .var b, h => by simpa [Term.beq] using h
  | .int a, .int b, h => by simpa [Term.beq] using h
  | .str a, .str b, h => by simpa [Term.beq] using h
  | .ctor _ _ _, .var _, h => by simp [Term.beq] at h
  | .ctor _ _ _, .int _, h => by simp [Term.beq] at h
  | .ctor _ _ _, .str _, h => by simp [Term.beq] at h
  | .var _, .ctor _ _ _, h => by simp [Term.beq] at h
  | .var _, .int _, h => by simp [Term.beq] at h
  | .var _, .str _, h => by simp [Term.beq] at h
  | .int _, .ctor _ _ _, h => by simp [Term.beq] at h
  | .int _, .var _, h => by simp [Term.beq] at h
  | .int _, .str _, h => by simp [Term.beq] at h
  | .str _, .ctor _ _ _, h => by simp [Term.beq] at h
  | .str _, .var _, h => by simp [Term.beq] at h
  | .str _, .int _, h => by simp [Term.beq] at h

theorem Term.beqList_eq :
    ∀ {ps qs : List Term}, Term.beqList ps qs = true → ps = qs
  | [], [], _ => rfl
  | p :: ps, q :: qs, h => by
      simp only [Term.beqList, Bool.and_eq_true] at h
      rw [Term.beq_eq h.1, Term.beqList_eq h.2]
  | [], _ :: _, h => by simp [Term.beqList] at h
  | _ :: _, [], h => by simp [Term.beqList] at h

end

/- Substituting one variable and then an environment is
substituting the environment updated at that variable with
the defining term's value under it. -/
mutual

theorem Term.subst_varSubst_subst (env : Nat → Option Term)
    (v : Nat) (t : Term) :
    ∀ s : Term, (s.subst (varSubst v t)).subst env =
      s.subst (updateEnv env v (t.subst env))
  | .ctor sort id ps => by
      simp only [Term.subst, List.map_map]
      congr 1
      exact Term.subst_varSubst_subst_list env v t ps
  | .var u => by
      by_cases hu : u = v
      · subst hu
        simp [Term.subst, varSubst, updateEnv]
      · simp [Term.subst, varSubst, updateEnv, hu]
  | .int n => by simp [Term.subst]
  | .str s => by simp [Term.subst]

theorem Term.subst_varSubst_subst_list (env : Nat → Option Term)
    (v : Nat) (t : Term) :
    ∀ ps : List Term,
      ps.map ((Term.subst env) ∘ (Term.subst (varSubst v t))) =
        ps.map (Term.subst (updateEnv env v (t.subst env)))
  | [] => rfl
  | p :: ps => by
      simp [Function.comp, Term.subst_varSubst_subst env v t p,
        Term.subst_varSubst_subst_list env v t ps]

end

theorem Term.mem_varsList {v : Nat} :
    ∀ {ps : List Term}, v ∈ Term.varsList ps ↔
      ∃ p ∈ ps, v ∈ p.vars
  | [] => by simp [Term.varsList]
  | p :: ps => by
      simp only [Term.varsList, List.mem_append, List.mem_cons,
        exists_prop]
      constructor
      · rintro (h | h)
        · exact ⟨p, Or.inl rfl, h⟩
        · obtain ⟨q, hq, hv⟩ := Term.mem_varsList.mp h
          exact ⟨q, Or.inr hq, hv⟩
      · rintro ⟨q, (rfl | hq), hv⟩
        · exact Or.inl hv
        · exact Or.inr (Term.mem_varsList.mpr ⟨q, hq, hv⟩)

/- After substituting `t` for `v`, an occurrence of `v` can
only come from `t` itself. -/
mutual

theorem Term.mem_vars_subst_varSubst {v : Nat} {t : Term} :
    ∀ {s : Term}, v ∈ (s.subst (varSubst v t)).vars →
      v ∈ t.vars
  | .ctor _ _ ps, h => by
      simp only [Term.subst, Term.vars] at h
      exact Term.mem_varsList_subst_varSubst h
  | .var u, h => by
      by_cases hu : u = v
      · subst hu
        simpa [Term.subst, varSubst] using h
      · simp [Term.subst, varSubst, hu, Term.vars] at h
        exact absurd h.symm hu
  | .int _, h => by simp [Term.subst, Term.vars] at h
  | .str _, h => by simp [Term.subst, Term.vars] at h

theorem Term.mem_varsList_subst_varSubst {v : Nat} {t : Term} :
    ∀ {ps : List Term},
      v ∈ Term.varsList (ps.map (Term.subst (varSubst v t))) →
        v ∈ t.vars
  | [], h => by simp [Term.varsList] at h
  | p :: ps, h => by
      simp only [List.map_cons, Term.varsList, List.mem_append]
        at h
      cases h with
      | inl h => exact Term.mem_vars_subst_varSubst h
      | inr h => exact Term.mem_varsList_subst_varSubst h

end

/-- Substitute a defining term for one variable throughout a
formula. Opaque predicates are unchanged: their dependency
scope is recorded data, not a term occurrence. -/
def Formula.substVar (v : Nat) (t : Term) : Formula → Formula
  | .top => .top
  | .bot => .bot
  | .eq lhs rhs =>
      .eq (lhs.subst (varSubst v t)) (rhs.subst (varSubst v t))
  | .check pred arg => .check pred (arg.subst (varSubst v t))
  | .opaque pred => .opaque pred
  | .and lhs rhs => .and (lhs.substVar v t) (rhs.substVar v t)
  | .or lhs rhs => .or (lhs.substVar v t) (rhs.substVar v t)
  | .not inner => .not (inner.substVar v t)
  | .agree lhs rhs =>
      .agree (lhs.substVar v t) (rhs.substVar v t)

/-- The variables occurring in a formula's terms. -/
def Formula.vars : Formula → List Nat
  | .top => []
  | .bot => []
  | .eq lhs rhs => lhs.vars ++ rhs.vars
  | .check _ arg => arg.vars
  | .opaque _ => []
  | .and lhs rhs => lhs.vars ++ rhs.vars
  | .or lhs rhs => lhs.vars ++ rhs.vars
  | .not inner => inner.vars
  | .agree lhs rhs => lhs.vars ++ rhs.vars

/-- Evaluating a substituted formula is evaluating the original
under the environment updated at the eliminated variable with
the defining term's value. No verdict is gained or lost. -/
theorem Formula.eval_substVar (env : Nat → Option Term)
    (oracle : Oracle) (v : Nat) (t : Term) :
    ∀ f : Formula, (f.substVar v t).eval env oracle =
      f.eval (updateEnv env v (t.subst env)) oracle := by
  intro f
  induction f with
  | top => rfl
  | bot => rfl
  | eq lhs rhs =>
      simp [Formula.substVar, Formula.eval,
        Term.subst_varSubst_subst]
  | check pred arg =>
      simp [Formula.substVar, Formula.eval,
        Term.subst_varSubst_subst]
  | «opaque» pred => rfl
  | «and» lhs rhs ihl ihr =>
      simp [Formula.substVar, Formula.eval, ihl, ihr]
  | «or» lhs rhs ihl ihr =>
      simp [Formula.substVar, Formula.eval, ihl, ihr]
  | «not» inner ih =>
      simp [Formula.substVar, Formula.eval, ih]
  | agree lhs rhs ihl ihr =>
      simp [Formula.substVar, Formula.eval, ihl, ihr]

/-- Eliminating a variable that does not occur in its defining
term leaves no occurrence of it in the formula. -/
theorem Formula.not_mem_vars_substVar {v : Nat} {t : Term}
    (hv : v ∉ t.vars) :
    ∀ f : Formula, v ∉ (f.substVar v t).vars := by
  intro f
  induction f with
  | top => simp [Formula.substVar, Formula.vars]
  | bot => simp [Formula.substVar, Formula.vars]
  | eq lhs rhs =>
      simp only [Formula.substVar, Formula.vars,
        List.mem_append, not_or]
      exact ⟨fun h => hv (Term.mem_vars_subst_varSubst h),
        fun h => hv (Term.mem_vars_subst_varSubst h)⟩
  | check pred arg =>
      simp only [Formula.substVar, Formula.vars]
      exact fun h => hv (Term.mem_vars_subst_varSubst h)
  | «opaque» pred => simp [Formula.substVar, Formula.vars]
  | «and» lhs rhs ihl ihr =>
      simp [Formula.substVar, Formula.vars, ihl, ihr]
  | «or» lhs rhs ihl ihr =>
      simp [Formula.substVar, Formula.vars, ihl, ihr]
  | «not» inner ih =>
      simp [Formula.substVar, Formula.vars, ih]
  | agree lhs rhs ihl ihr =>
      simp [Formula.substVar, Formula.vars, ihl, ihr]

/-- A total environment assigns a ground term to every
variable, so every equality and check it judges is decided. -/
def totalEnv (env : Nat → Option Term) : Prop :=
  ∀ v, ∃ t, env v = some t ∧ t.isGround = true

mutual

theorem Term.isGround_subst_of_total {env : Nat → Option Term}
    (h : totalEnv env) :
    ∀ s : Term, (s.subst env).isGround = true
  | .ctor _ _ ps => by
      simp only [Term.subst, Term.isGround]
      exact Term.isGround_subst_of_total_list h ps
  | .var u => by
      obtain ⟨t, ht, hground⟩ := h u
      simp [Term.subst, ht, hground]
  | .int _ => by simp [Term.subst, Term.isGround]
  | .str _ => by simp [Term.subst, Term.isGround]

theorem Term.isGround_subst_of_total_list
    {env : Nat → Option Term} (h : totalEnv env) :
    ∀ ps : List Term,
      (ps.map (Term.subst env)).all Term.isGround = true
  | [] => rfl
  | p :: ps => by
      simp [Term.isGround_subst_of_total h p,
        Term.isGround_subst_of_total_list h ps]

end

theorem totalEnv_update {env : Nat → Option Term} {v : Nat}
    {t : Term} (h : totalEnv env) :
    totalEnv (updateEnv env v (t.subst env)) := by
  intro u
  by_cases hu : u = v
  · subst hu
    exact ⟨t.subst env, updateEnv_self,
      Term.isGround_subst_of_total h t⟩
  · obtain ⟨s, hs, hground⟩ := h u
    exact ⟨s, by rw [updateEnv_of_mem_ne hu, hs], hground⟩

/-- Agreement on the boundary variables: an internal
assignment may differ elsewhere, never at the boundary. -/
def agreeOnVars (vars : List Nat)
    (env₀ env : Nat → Option Term) : Prop :=
  ∀ v ∈ vars, env v = env₀ v

theorem agreeOnVars_update {boundary : List Nat}
    {env₀ env : Nat → Option Term} {v : Nat} {t : Term}
    (hv : v ∉ boundary) (h : agreeOnVars boundary env₀ env) :
    agreeOnVars boundary env₀
      (updateEnv env v (t.subst env)) := by
  intro u hu
  rw [updateEnv_of_mem_ne (by intro heq; subst heq; exact hv hu)]
  exact h u hu

/-- Existential acceptance of an obligation record over total
environments agreeing on the boundary variables. -/
abbrev obligationsExistsAcceptsTotal (boundary : List Nat)
    (oracle : Oracle) (env₀ : Nat → Option Term)
    (obligations : List ResidualObligation) : Prop :=
  ∃ env, totalEnv env ∧ agreeOnVars boundary env₀ env ∧
    (andFormula (obligations.map
      ResidualObligation.formula)).eval env oracle = .accept

/-- Universal rejection of an obligation record over total
environments agreeing on the boundary variables. -/
abbrev obligationsAllRejectTotal (boundary : List Nat)
    (oracle : Oracle) (env₀ : Nat → Option Term)
    (obligations : List ResidualObligation) : Prop :=
  ∀ env, totalEnv env → agreeOnVars boundary env₀ env →
    (andFormula (obligations.map
      ResidualObligation.formula)).eval env oracle = .reject

/-- Two-sided boundary equivalence of obligation records:
existential acceptance and universal rejection agree at every
total boundary environment and every oracle. Neither side
alone is equivalence; the undecided middle is what both
sides together pin down. -/
abbrev obligationsBoundaryEquiv (boundary : List Nat)
    (obligations₁ obligations₂ : List ResidualObligation) :
    Prop :=
  (∀ oracle env₀, totalEnv env₀ →
    (obligationsExistsAcceptsTotal boundary oracle env₀
        obligations₁ ↔
      obligationsExistsAcceptsTotal boundary oracle env₀
        obligations₂)) ∧
  (∀ oracle env₀, totalEnv env₀ →
    (obligationsAllRejectTotal boundary oracle env₀
        obligations₁ ↔
      obligationsAllRejectTotal boundary oracle env₀
        obligations₂))

/-- Eliminate one variable from every obligation formula,
keeping each obligation's kind and operation. -/
def eliminateObligations (v : Nat) (t : Term)
    (obligations : List ResidualObligation) :
    List ResidualObligation :=
  obligations.map (fun o =>
    ⟨o.kind, o.op, o.formula.substVar v t⟩)

theorem eval_andFormula_env (env : Nat → Option Term)
    (oracle : Oracle) (fs : List Formula) :
    (andFormula fs).eval env oracle =
      allVerdict (fs.map (fun f => f.eval env oracle)) := by
  induction fs with
  | nil => simp [andFormula, Formula.eval, allVerdict]
  | cons f fs ih =>
      simp only [andFormula, List.foldr_cons, Formula.eval,
        List.map_cons, allVerdict] at ih ⊢
      rw [ih]

/-- The eliminated record evaluates as the original under the
environment updated at the eliminated variable. -/
theorem eval_eliminateObligations (env : Nat → Option Term)
    (oracle : Oracle) (v : Nat) (t : Term)
    (obligations : List ResidualObligation) :
    (andFormula ((eliminateObligations v t obligations).map
        ResidualObligation.formula)).eval env oracle =
      (andFormula (obligations.map
        ResidualObligation.formula)).eval
        (updateEnv env v (t.subst env)) oracle := by
  rw [eval_andFormula_env, eval_andFormula_env]
  congr 1
  simp only [eliminateObligations, List.map_map]
  apply List.map_congr_left
  intro o _
  exact Formula.eval_substVar env oracle v t o.formula

/-- An accepting equality obligation under a total environment
identifies the variable's value with the defining term's. -/
theorem eq_var_accept_imp {env : Nat → Option Term}
    {oracle : Oracle} {v : Nat} {t : Term}
    (htotal : totalEnv env)
    (h : (Formula.eq (.var v) t).eval env oracle = .accept) :
    env v = some (t.subst env) := by
  obtain ⟨a, ha, haground⟩ := htotal v
  have hground : (t.subst env).isGround = true :=
    Term.isGround_subst_of_total htotal t
  by_cases hb : a.beq (t.subst env) = true
  · rw [ha, Term.beq_eq hb]
  · simp [Formula.eval, Term.subst, ha, haground, hground,
      hb] at h

/-- A defining equality whose sides differ under a total
environment rejects: totality decides the equality, it does
not leave it undecided. -/
theorem eq_var_reject_of_ne {env : Nat → Option Term}
    {oracle : Oracle} {v : Nat} {t : Term}
    (htotal : totalEnv env)
    (h : env v ≠ some (t.subst env)) :
    (Formula.eq (.var v) t).eval env oracle = .reject := by
  obtain ⟨a, ha, haground⟩ := htotal v
  have hground : (t.subst env).isGround = true :=
    Term.isGround_subst_of_total htotal t
  have hb : a.beq (t.subst env) = false := by
    by_contra hb
    simp only [Bool.not_eq_false] at hb
    exact h (by rw [ha, Term.beq_eq hb])
  simp [Formula.eval, Term.subst, ha, haground, hground, hb]

/-- Equality-defined elimination is exact, two-sided: when an
obligation defines an internal variable by equality with a
term not mentioning it, substituting that term throughout the
record preserves existential acceptance and universal
rejection over total environments agreeing on the boundary,
and no eliminated obligation mentions the variable. The
defining obligation is what licenses the substitution; a
variable with no such obligation is retained, not eliminated
by choosing a favorable value. -/
theorem obligations_eliminateEqVar_boundaryEquiv
    {boundary : List Nat} {obligations : List ResidualObligation}
    {v : Nat} {t : Term}
    (hmem : ∃ o ∈ obligations,
      o.formula = Formula.eq (.var v) t)
    (hvboundary : v ∉ boundary) :
    obligationsBoundaryEquiv boundary obligations
      (eliminateObligations v t obligations) := by
  obtain ⟨o, ho, hformula⟩ := hmem
  constructor
  · intro oracle env0
    intro htotal0
    constructor
    · rintro ⟨env, htotal, hagree, haccept⟩
      refine ⟨env, htotal, hagree, ?_⟩
      rw [eval_eliminateObligations]
      have heq : (Formula.eq (.var v) t).eval env oracle =
          .accept := by
        have hall : ∀ obligation ∈ obligations,
            obligation.formula.eval env oracle = .accept := by
          rw [eval_andFormula_env, List.map_map,
            allVerdict_accept_iff] at haccept
          intro obligation hobligation
          exact haccept _
            (List.mem_map.mpr ⟨obligation, hobligation, rfl⟩)
        rw [← hformula]
        exact hall o ho
      rw [updateEnv_eq_of_env_eq
        (eq_var_accept_imp htotal heq)]
      exact haccept
    · rintro ⟨env, htotal, hagree, haccept⟩
      rw [eval_eliminateObligations] at haccept
      exact ⟨updateEnv env v (t.subst env),
        totalEnv_update htotal,
        agreeOnVars_update hvboundary hagree, haccept⟩
  · intro oracle env0 htotal0
    constructor
    · intro hall env htotal hagree
      rw [eval_eliminateObligations]
      exact hall _ (totalEnv_update htotal)
        (agreeOnVars_update hvboundary hagree)
    · intro hall env htotal hagree
      by_cases heq : env v = some (t.subst env)
      · have hreject := hall env htotal hagree
        rwa [eval_eliminateObligations,
          updateEnv_eq_of_env_eq heq] at hreject
      · rw [eval_andFormula_env, allVerdict_reject_iff]
        exact List.mem_map.mpr
          ⟨o.formula, List.mem_map.mpr ⟨o, ho, rfl⟩, by
            rw [hformula]
            exact eq_var_reject_of_ne htotal heq⟩

/-- Eliminated obligations do not mention the eliminated
variable when the defining term does not. -/
theorem eliminateObligations_not_mem_vars {v : Nat} {t : Term}
    (hv : v ∉ t.vars) (obligations : List ResidualObligation) :
    ∀ o ∈ eliminateObligations v t obligations,
      v ∉ o.formula.vars := by
  intro o ho
  obtain ⟨o', _, rfl⟩ := List.mem_map.mp ho
  exact Formula.not_mem_vars_substVar hv o'.formula

/-- The principal residual with one equality-defined internal
variable eliminated from its obligations and retained
variables. The schema's formula is the eliminated record's
conjunction; its slots are unchanged boundary presentation,
so slot-constraint freedom from the eliminated variable is a
separate obligation for a derived record, not claimed here. -/
def PrincipalResidual.eliminateEqVar (v : Nat) (t : Term)
    (r : PrincipalResidual) : PrincipalResidual where
  schema := { r.schema with
    formula := andFormula
      ((eliminateObligations v t r.obligations).map
        ResidualObligation.formula) }
  obligations := eliminateObligations v t r.obligations
  internalVars := r.internalVars.erase v

theorem PrincipalResidual.eliminateEqVar_internalVars
    (v : Nat) (t : Term) (r : PrincipalResidual) :
    (r.eliminateEqVar v t).internalVars =
      r.internalVars.erase v :=
  rfl

/-- Elimination applied to a definition's residual: an
internal variable defined by an equality obligation among
the residual obligations eliminates with two-sided boundary
equivalence at the definition's boundary variables. -/
theorem Definition.principalResidual_eliminateEqVar_equiv
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {d : Definition} {v : Nat} {t : Term}
    (hv : v ∈ d.internalVars)
    (hmem : ∃ o ∈ d.residualObligations ctx noTerminator,
      o.formula = Formula.eq (.var v) t) :
    obligationsBoundaryEquiv d.boundaryVars
      (d.principalResidual ctx noTerminator).obligations
      ((d.principalResidual ctx noTerminator).eliminateEqVar
        v t).obligations :=
  obligations_eliminateEqVar_boundaryEquiv hmem
    (Definition.internalVars_not_mem_boundary hv)

/-- Partial environments do not admit the same elimination:
the original obligations are undecided at the empty
environment while the eliminated record rejects there, so
eliminating under partial-witness semantics would manufacture
universal rejection. Totality in the equivalence above is the
stated boundary, not a proof convenience. -/
example :
    let i32 : Term := .ctor .type ⟨"builtin", "i32"⟩ []
    let i64 : Term := .ctor .type ⟨"builtin", "i64"⟩ []
    let obligations : List ResidualObligation :=
      [⟨.wholeOp, ⟨"example", "inner"⟩, .eq (.var 2) i32⟩,
       ⟨.wholeOp, ⟨"example", "inner"⟩, .eq (.var 2) i64⟩]
    (andFormula (obligations.map
        ResidualObligation.formula)).eval (fun _ => none)
        (fun _ => .unknown) = .unknown ∧
      (andFormula ((eliminateObligations 2 i32
          obligations).map ResidualObligation.formula)).eval
          (fun _ => none) (fun _ => .unknown) = .reject := by
  constructor <;>
    simp [andFormula, Formula.eval, eliminateObligations,
      Formula.substVar, Term.subst, varSubst, Term.isGround,
      Term.beq, Term.beqList, Verdict.and]

/-! ## Total witnesses for re-derivation

An internal variable denotes a term the body carries; a partial
witness that leaves it unassigned is not a value for it, but the
absence of one. The principal semantics therefore quantifies
over total witnesses — a ground term for every retained internal
variable — exactly as the presentation equivalence above
quantifies over total environments. The two total semantics are
the same quantification discipline on the two sides of the
record: re-derivation substitutes the witness into the body and
re-derives obligations, presentation evaluates the derived
obligations under a total environment. Their verdicts are
identified family by family below: ground-carried components
re-derive after substitution, while presentation evaluation
leaves their frozen verdicts as derived, so the identification
is a refinement statement about each obligation family, not a
definitional equality, and it is not manufactured here.

The partial-witness semantics is retained as the two one-sided
approximations it is. Existential acceptance over total
witnesses implies existential acceptance over partial witnesses,
since a total witness is a witness; universal rejection over
partial witnesses implies universal rejection over total
witnesses, since total witnesses are among the partial ones.
Neither converse is claimed. Universal rejection over total
witnesses does not imply universal rejection over partial
witnesses: the empty witness is partial, and a body whose
internal variable is constrained to two different ground terms
is undecided there while every total witness rejects one
constraint or the other. That strictness is the same phenomenon
that blocks elimination under partial environments, now stated
for re-derivation itself; it is why totality is the principal
semantics rather than a proof convenience. -/

namespace Definition

/-- A total witness assigns a ground term to every retained
internal variable. Values elsewhere decide nothing, as
`instantiateWith_witness_ext` states. -/
def totalWitness (d : Definition)
    (witness : BoundaryAssignment) : Prop :=
  ∀ v ∈ d.internalVars, ∃ t, witness v = some t ∧
    t.isGround = true

/-- Existential acceptance over total witnesses: some ground
assignment to the retained internal variables makes the
re-derived residual accept. -/
def residualExistsAcceptsTotalAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (oracle : Oracle) (d : Definition) : Prop :=
  ∃ witness, d.totalWitness witness ∧
    (d.residualFormulaAtWith ctx noTerminator env witness).eval
        (fun _ => none) oracle = .accept

/-- Universal rejection over total witnesses: every ground
assignment to the retained internal variables makes the
re-derived residual reject. The undecided middle — no total
witness accepts, some total witness is undecided — stays
`unknown`, as on the partial side. -/
def residualAllRejectTotalAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (oracle : Oracle) (d : Definition) : Prop :=
  ∀ witness, d.totalWitness witness →
    (d.residualFormulaAtWith ctx noTerminator env witness).eval
        (fun _ => none) oracle = .reject

/-- Total existential acceptance is partial existential
acceptance: a total witness is a witness, and retention over
partial witnesses never loses an acceptance a ground
assignment earns. -/
theorem residualExistsAcceptsAt_of_totalAt
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {oracle : Oracle}
    {d : Definition}
    (h : d.residualExistsAcceptsTotalAt ctx noTerminator env
      oracle) :
    d.residualExistsAcceptsAt ctx noTerminator env oracle := by
  obtain ⟨witness, _, haccept⟩ := h
  exact ⟨witness, haccept⟩

/-- Partial universal rejection is total universal rejection:
total witnesses are among the witnesses partial universal
rejection already rejects. The converse is false in general,
as the specification example below fixes. -/
theorem residualAllRejectTotalAt_of_allRejectAt
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {oracle : Oracle}
    {d : Definition}
    (h : d.residualAllRejectAt ctx noTerminator env oracle) :
    d.residualAllRejectTotalAt ctx noTerminator env oracle :=
  fun witness _ => h witness

/-- The total sides exclude each other: an accepting total
witness is a total witness universal rejection would have to
reject. -/
theorem not_allRejectTotalAt_of_existsAcceptsTotalAt
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {oracle : Oracle}
    {d : Definition}
    (h : d.residualExistsAcceptsTotalAt ctx noTerminator env
      oracle) :
    ¬ d.residualAllRejectTotalAt ctx noTerminator env oracle := by
  obtain ⟨witness, htotal, haccept⟩ := h
  intro hall
  rw [hall witness htotal] at haccept
  simp at haccept

end Definition

/-- Existential acceptance of an obligation record over partial
environments agreeing on the boundary variables. -/
abbrev obligationsExistsAcceptsPartial (boundary : List Nat)
    (oracle : Oracle) (env₀ : Nat → Option Term)
    (obligations : List ResidualObligation) : Prop :=
  ∃ env, agreeOnVars boundary env₀ env ∧
    (andFormula (obligations.map
      ResidualObligation.formula)).eval env oracle = .accept

/-- Universal rejection of an obligation record over partial
environments agreeing on the boundary variables. -/
abbrev obligationsAllRejectPartial (boundary : List Nat)
    (oracle : Oracle) (env₀ : Nat → Option Term)
    (obligations : List ResidualObligation) : Prop :=
  ∀ env, agreeOnVars boundary env₀ env →
    (andFormula (obligations.map
      ResidualObligation.formula)).eval env oracle = .reject

/-- On the presentation side the same one-sided implications
hold: total existential acceptance is partial existential
acceptance, and partial universal rejection is total universal
rejection. Elimination equivalence is stated over the total
side because that is the side a retained variable's values
live on. -/
theorem obligationsExistsAcceptsPartial_of_total
    {boundary : List Nat} {oracle : Oracle}
    {env₀ : Nat → Option Term}
    {obligations : List ResidualObligation}
    (h : obligationsExistsAcceptsTotal boundary oracle env₀
      obligations) :
    obligationsExistsAcceptsPartial boundary oracle env₀
      obligations := by
  obtain ⟨env, _, hagree, haccept⟩ := h
  exact ⟨env, hagree, haccept⟩

theorem obligationsAllRejectTotal_of_partial
    {boundary : List Nat} {oracle : Oracle}
    {env₀ : Nat → Option Term}
    {obligations : List ResidualObligation}
    (h : obligationsAllRejectPartial boundary oracle env₀
      obligations) :
    obligationsAllRejectTotal boundary oracle env₀
      obligations :=
  fun env _ hagree => h env hagree

/-- Equality-defined elimination preserves the total-witness
presentation semantics of a definition's residual record, on
both sides: existential acceptance and universal rejection
over total environments agreeing on the boundary variables are
unchanged by eliminating the defined variable. This is the
presentation half of the total semantics; the re-derivation
half quantifies over total witnesses of the body, and
identifying the two verdicts family by family is taken up
below. -/
theorem Definition.principalResidual_eliminateEqVar_total
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {d : Definition} {v : Nat} {t : Term}
    (hv : v ∈ d.internalVars)
    (hmem : ∃ o ∈ d.residualObligations ctx noTerminator,
      o.formula = Formula.eq (.var v) t) :
    (∀ oracle env₀, totalEnv env₀ →
      (obligationsExistsAcceptsTotal d.boundaryVars oracle env₀
          (d.principalResidual ctx noTerminator).obligations ↔
        obligationsExistsAcceptsTotal d.boundaryVars oracle env₀
          ((d.principalResidual ctx noTerminator).eliminateEqVar
            v t).obligations)) ∧
    (∀ oracle env₀, totalEnv env₀ →
      (obligationsAllRejectTotal d.boundaryVars oracle env₀
          (d.principalResidual ctx noTerminator).obligations ↔
        obligationsAllRejectTotal d.boundaryVars oracle env₀
          ((d.principalResidual ctx noTerminator).eliminateEqVar
            v t).obligations)) :=
  d.principalResidual_eliminateEqVar_equiv hv hmem

/-- Total universal rejection does not imply partial universal
rejection, on either side. The record constraining one variable
to two different ground terms rejects under every total
environment and is undecided at the empty partial environment;
identifying the two universal semantics would manufacture the
rejection partial semantics does not have, or lose the
rejection total semantics does. -/
example :
    let i32 : Term := .ctor .type ⟨"builtin", "i32"⟩ []
    let i64 : Term := .ctor .type ⟨"builtin", "i64"⟩ []
    let obligations : List ResidualObligation :=
      [⟨.wholeOp, ⟨"example", "inner"⟩, .eq (.var 2) i32⟩,
       ⟨.wholeOp, ⟨"example", "inner"⟩, .eq (.var 2) i64⟩]
    obligationsAllRejectTotal [] (fun _ => .unknown)
        (fun _ => none) obligations ∧
      ¬ obligationsAllRejectPartial [] (fun _ => .unknown)
        (fun _ => none) obligations := by
  constructor
  · intro env htotal _
    obtain ⟨t, ht, _⟩ := htotal 2
    rw [eval_andFormula_env, allVerdict_reject_iff]
    by_cases h32 : t =
        .ctor .type ⟨"builtin", "i32"⟩ []
    · refine List.mem_map.mpr
        ⟨(Formula.eq (.var 2)
            (.ctor .type ⟨"builtin", "i64"⟩ [])), ?_, ?_⟩
      · simp
      · apply eq_var_reject_of_ne htotal
        rw [ht, h32]
        simp [Term.subst]
    · refine List.mem_map.mpr
        ⟨(Formula.eq (.var 2)
            (.ctor .type ⟨"builtin", "i32"⟩ [])), ?_, ?_⟩
      · simp
      · apply eq_var_reject_of_ne htotal
        rw [ht]
        simp [Term.subst, h32]
  · intro hall
    have hempty := hall (fun _ => none) (fun v hv => by simp at hv)
    simp [andFormula, Formula.eval, Term.subst, Term.isGround,
      Verdict.and] at hempty

/-! ## Presented and re-derived verdicts, obligation family by family

Presentation evaluates the derived obligation record under an
environment; re-derivation substitutes boundary and witness
assignments into the body and derives the record again, then
evaluates it under the empty environment. The two verdicts are
identified here family by family, and the identification is
conditional where it must be. A declared constraint may mention
parameters beyond the self variable; those parameters are not
boundary or retained internal variables, and a presentation
environment that assigns them decides what re-derivation leaves
undecided. Silence on declared constraint parameters is
therefore a hypothesis of the formula-family identifications,
not a default: renaming declared parameters apart from
boundary, internal, and use-site names discharges it by
construction for a renamed constraint, as shown at the end of
this module; the identifications here keep the hypothesis so
they also cover records presented unrenamed.
Ground families need no silence: their presented verdict is
their frozen verdict under every environment. Their re-derived
verdict is a recomputation after substitution, so equality
there is invariance or decided-value preservation per family,
not presentation exactness; the families where that
recomputation is not yet identified are named at the end of
this section. -/

mutual

/-- Substitution depends only on the environment's values at
the term's variables. -/
theorem Term.subst_ext_of_agree_vars
    {env₁ env₂ : Nat → Option Term} :
    ∀ {t : Term},
      (∀ v ∈ t.vars, env₁ v = env₂ v) →
      t.subst env₁ = t.subst env₂
  | .ctor _ _ ps, h => by
      simp only [Term.subst, Term.vars] at h ⊢
      congr 1
      exact Term.subst_ext_of_agree_vars_list ps
        (fun v hv => h v hv)
  | .var v, h => by
      simp only [Term.vars, List.mem_cons,
        List.not_mem_nil, or_false] at h
      simp [Term.subst, h v rfl]
  | .int _, _ => by simp [Term.subst]
  | .str _, _ => by simp [Term.subst]

theorem Term.subst_ext_of_agree_vars_list
    {env₁ env₂ : Nat → Option Term} :
    ∀ (ps : List Term),
      (∀ v ∈ Term.varsList ps, env₁ v = env₂ v) →
      ps.map (Term.subst env₁) = ps.map (Term.subst env₂)
  | [], _ => rfl
  | p :: ps, h => by
      simp only [List.map_cons, Term.varsList, List.mem_append]
        at h ⊢
      rw [Term.subst_ext_of_agree_vars
          (fun v hv => h v (Or.inl hv)),
        Term.subst_ext_of_agree_vars_list ps
          (fun v hv => h v (Or.inr hv))]

end

/-- Formula evaluation depends only on the environment's values
at the formula's variables. Opaque leaves depend on the oracle
alone, as their recorded dependency scope states. -/
theorem Formula.eval_ext_of_agree_vars
    {env₁ env₂ : Nat → Option Term} {oracle : Oracle} :
    ∀ {f : Formula},
      (∀ v ∈ f.vars, env₁ v = env₂ v) →
      f.eval env₁ oracle = f.eval env₂ oracle := by
  intro f
  induction f with
  | top => intro _; rfl
  | bot => intro _; rfl
  | eq lhs rhs =>
      intro h
      simp only [Formula.vars, List.mem_append] at h
      simp only [Formula.eval,
        Term.subst_ext_of_agree_vars
          (fun v hv => h v (Or.inl hv)),
        Term.subst_ext_of_agree_vars
          (fun v hv => h v (Or.inr hv))]
  | check pred arg =>
      intro h
      simp only [Formula.vars] at h
      simp only [Formula.eval,
        Term.subst_ext_of_agree_vars h]
  | «opaque» _ => intro _; rfl
  | «and» lhs rhs ihl ihr =>
      intro h
      simp only [Formula.vars, List.mem_append] at h
      simp only [Formula.eval,
        ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]
  | «or» lhs rhs ihl ihr =>
      intro h
      simp only [Formula.vars, List.mem_append] at h
      simp only [Formula.eval,
        ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]
  | «not» inner ih =>
      intro h
      simp only [Formula.vars] at h
      simp only [Formula.eval, ih h]
  | agree lhs rhs ihl ihr =>
      intro h
      simp only [Formula.vars, List.mem_append] at h
      simp only [Formula.eval,
        ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]

/-- Instantiation commutes with presentation evaluation:
evaluating a slot constraint instantiated at a carried term
under a presentation environment is evaluating the constraint
with the self variable bound to the carried term's presented
value and every other variable read from the environment.
Re-derivation binds the self variable to the substituted
carried term and reads nothing else, so the two agree exactly
when the environment is silent on the constraint's other
parameters. -/
theorem Formula.eval_instantiate_env (env : Nat → Option Term)
    (oracle : Oracle) (term : Term) :
    ∀ f : Formula,
      (f.instantiate term).eval env oracle =
        f.eval (updateEnv env Satisfaction.selfVar
          (term.subst env)) oracle := by
  intro f
  induction f with
  | top => rfl
  | bot => rfl
  | eq lhs rhs =>
      have hself : Satisfaction.selfEnv term =
          varSubst Satisfaction.selfVar term := rfl
      simp only [Formula.instantiate, Formula.eval, hself,
        Term.subst_varSubst_subst]
  | check pred arg =>
      have hself : Satisfaction.selfEnv term =
          varSubst Satisfaction.selfVar term := rfl
      simp only [Formula.instantiate, Formula.eval, hself,
        Term.subst_varSubst_subst]
  | «opaque» _ => rfl
  | «and» lhs rhs ihl ihr =>
      simp [Formula.instantiate, Formula.eval, ihl, ihr]
  | «or» lhs rhs ihl ihr =>
      simp [Formula.instantiate, Formula.eval, ihl, ihr]
  | «not» inner ih =>
      simp [Formula.instantiate, Formula.eval, ih]
  | agree lhs rhs ihl ihr =>
      simp [Formula.instantiate, Formula.eval, ihl, ihr]

/-- Silence on a constraint's parameters beyond the self
variable identifies presented and re-derived slot checks: the
presented check of a carried term is the re-derived check of
its substituted term. Without silence the presentation
environment decides a declared parameter re-derivation leaves
undecided, and no equality is claimed. -/
theorem Formula.instantiate_presented_eq_rederived
    {env : Nat → Option Term} {oracle : Oracle}
    {constraint : Formula} {term : Term}
    (hsilent : ∀ v ∈ constraint.vars,
      v ≠ Satisfaction.selfVar → env v = none) :
    (constraint.instantiate term).eval env oracle =
      (constraint.instantiate (term.subst env)).eval
        (fun _ => none) oracle := by
  rw [Formula.eval_instantiate_env, Formula.eval_instantiate_env]
  apply Formula.eval_ext_of_agree_vars
  intro v hv
  by_cases hself : v = Satisfaction.selfVar
  · subst hself
    simp [updateEnv, Term.subst_none]
  · rw [updateEnv_of_mem_ne hself, hsilent v hv hself]
    simp [updateEnv, hself]

/-- Attribute values: presented and re-derived verdicts agree
under silence on declared constraint parameters. The presented
record instantiates each declared constraint at the carried
value and evaluates under the environment; re-derivation
substitutes the environment through the carried values first.
Duplicate declared names stay `unknown` on both sides, and a
present name with no declared slot rejects on both. -/
theorem attrResidual_presented_eq_rederived
    {env : Nat → Option Term} {oracle : Oracle}
    {slots : List AttrSlot} {present : List (String × Term)}
    (hsilent : ∀ slot ∈ slots, ∀ v ∈ slot.constraint.vars,
      v ≠ Satisfaction.selfVar → env v = none) :
    (attrResidual slots present).eval env oracle =
      (attrResidual slots
        (present.map (fun p => (p.1, p.2.subst env)))).eval
        (fun _ => none) oracle := by
  unfold attrResidual
  by_cases hdup : ¬ (slots.map AttrSlot.name).Nodup
  · simp [hdup, eval_unknownFormula_env]
  · simp only [hdup, if_false]
    rw [eval_andFormula_env, eval_andFormula]
    simp only [List.map_map, Function.comp_apply]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    cases hfind : slots.find? (fun s => s.name = p.1) with
    | none => rfl
    | some slot =>
        have hslot : slot ∈ slots :=
          List.mem_of_find?_eq_some hfind
        exact Formula.instantiate_presented_eq_rederived
          (hsilent slot hslot)

/-- Port checks: presented and re-derived verdicts agree under
silence on the slot constraint's parameters. A missing carried
type stays `unknown` on both sides; presentation does not
invent one and re-derivation does not lose the absence. -/
theorem portFormula_presented_eq_rederived
    {env : Nat → Option Term} {oracle : Oracle}
    {slot : PortSlot} {term : Option Term}
    (hsilent : ∀ v ∈ slot.constraint.vars,
      v ≠ Satisfaction.selfVar → env v = none) :
    (portFormula slot term).eval env oracle =
      Satisfaction.portCheck oracle slot
        (term.map (Term.subst env)) := by
  cases term with
  | none =>
      simp [portFormula, eval_unknownFormula_env,
        Satisfaction.portCheck]
  | some term =>
      simp only [portFormula, Option.map_some,
        Satisfaction.portCheck]
      rw [← Formula.eval_instantiate oracle (term.subst env)
        slot.constraint]
      exact Formula.instantiate_presented_eq_rederived hsilent

/-- Binding formulas under a presentation environment, mirroring
`slotBindingFormulas_eval`: evaluation neither adds nor drops a
feasible binding, whatever environment the checks are read
under. -/
theorem slotBindingFormulas_eval_env {α β : Type}
    {arityOf : α → SlotArity} {checkF : α → β → Formula}
    {checkV : α → β → Verdict} {env : Nat → Option Term}
    {oracle : Oracle}
    (hcheck : ∀ slot item,
      (checkF slot item).eval env oracle = checkV slot item) :
    ∀ (slots : List α) (items : List β),
      (slotBindingFormulas arityOf checkF slots items).map
          (fun f => f.eval env oracle) =
        slotBindingVerdicts arityOf checkV slots items := by
  intro slots
  induction slots with
  | nil =>
      intro items
      cases items <;> rfl
  | cons slot rest ih =>
      intro items
      cases harity : arityOf slot with
      | single =>
          cases items with
          | nil =>
              simp [slotBindingFormulas, slotBindingVerdicts, harity]
          | cons r rs =>
              simp only [slotBindingFormulas, slotBindingVerdicts,
                harity]
              rw [← ih rs, List.map_map, List.map_map]
              apply List.map_congr_left
              intro f _
              simp [Formula.eval, hcheck]
      | optional =>
          cases items with
          | nil =>
              simp [slotBindingFormulas, slotBindingVerdicts, harity,
                ih]
          | cons r rs =>
              simp only [slotBindingFormulas, slotBindingVerdicts,
                harity]
              rw [List.map_append, ih (r :: rs)]
              congr 1
              rw [← ih rs, List.map_map, List.map_map]
              apply List.map_congr_left
              intro f _
              simp [Formula.eval, hcheck]
      | variadic =>
          simp only [slotBindingFormulas, slotBindingVerdicts, harity,
            List.map_flatMap]
          apply List.flatMap_congr
          intro k _
          rw [← ih (items.drop k), List.map_map, List.map_map]
          apply List.map_congr_left
          intro f _
          simp only [Function.comp_apply, Formula.eval,
            eval_andFormula_env, List.map_map]
          congr 2
          apply List.map_congr_left
          intro item _
          exact hcheck slot item
      | variadicOfVariadic n =>
          simp only [slotBindingFormulas, slotBindingVerdicts, harity,
            List.map_flatMap]
          apply List.flatMap_congr
          intro k _
          rw [← ih (items.drop k), List.map_map, List.map_map]
          apply List.map_congr_left
          intro f _
          simp only [Function.comp_apply, Formula.eval,
            eval_andFormula_env, List.map_map]
          congr 2
          apply List.map_congr_left
          intro item _
          exact hcheck slot item

/-- Binding carriage under a presentation environment is exact:
the presented binding residual evaluates to the binding verdict
of the presented checks, split bindings staying `unknown`. -/
theorem bindingResidual_eval_env {α β : Type}
    {arityOf : α → SlotArity} {checkF : α → β → Formula}
    {checkV : α → β → Verdict} {env : Nat → Option Term}
    {oracle : Oracle}
    (hcheck : ∀ slot item,
      (checkF slot item).eval env oracle = checkV slot item)
    (slots : List α) (items : List β) :
    (bindingResidual arityOf checkF slots items).eval env oracle =
      bindingsVerdict
        (slotBindingVerdicts arityOf checkV slots items) := by
  unfold bindingResidual
  cases hforms : slotBindingFormulas arityOf checkF slots items with
  | nil =>
      have hmap := slotBindingFormulas_eval_env (arityOf := arityOf)
        hcheck slots items
      rw [hforms] at hmap
      simp only [List.map_nil] at hmap
      rw [← hmap]
      rfl
  | cons f fs =>
      rw [eval_foldl_agree, Verdict.foldl_agree_eq_unanimous]
      have hmap := slotBindingFormulas_eval_env (arityOf := arityOf)
        hcheck slots items
      rw [hforms] at hmap
      simp only [List.map_cons] at hmap
      rw [← hmap]
      rfl

/-- Region and successor slot bindings: the check is the slot
constraint itself and the items are structure substitution does
not touch, so presented and re-derived verdicts agree under
silence on the constraints' variables. No self variable is
bound here, so silence covers every constraint variable. -/
theorem bindingResidual_presented_eq_rederived {α β : Type}
    {arityOf : α → SlotArity} {constraintOf : α → Formula}
    {env : Nat → Option Term} {oracle : Oracle}
    {slots : List α} {items : List β}
    (hsilent : ∀ slot, ∀ v ∈ (constraintOf slot).vars,
      env v = none) :
    (bindingResidual arityOf (fun slot _ => constraintOf slot)
        slots items).eval env oracle =
      (bindingResidual arityOf (fun slot _ => constraintOf slot)
        slots items).eval (fun _ => none) oracle := by
  rw [bindingResidual_eval_env
      (checkV := fun slot _ =>
        (constraintOf slot).eval (fun _ => none) oracle),
    bindingResidual_eval
      (checkV := fun slot _ =>
        (constraintOf slot).eval (fun _ => none) oracle)]
  · intro slot _
    rfl
  · intro slot _
    apply Formula.eval_ext_of_agree_vars
    intro v hv
    rw [hsilent slot v hv]

/-- Whole-operation formulas: presented and re-derived verdicts
agree under silence on the schema formula's variables. The
formula is declaration data, unchanged by substitution into the
body; only a presentation environment assigning its parameters
could decide what re-derivation leaves undecided. -/
theorem wholeOp_presented_eq_rederived
    {env : Nat → Option Term} {oracle : Oracle}
    {formula : Formula}
    (hsilent : ∀ v ∈ formula.vars, env v = none) :
    formula.eval env oracle =
      formula.eval (fun _ => none) oracle :=
  Formula.eval_ext_of_agree_vars (fun v hv => hsilent v hv)

/-- Missing declarations need no silence: the named opaque
obligation's verdict is the oracle's under every environment,
presented and re-derived alike. -/
theorem missingDeclaration_presented_eq_rederived
    (env : Nat → Option Term) (oracle : Oracle)
    (pred : OpaquePred) :
    (Formula.opaque pred).eval env oracle =
      (Formula.opaque pred).eval (fun _ => none) oracle :=
  rfl

/-- Ground families presented exactly: every obligation whose
formula is a carried verdict — conformance, typing, structural,
dominance, trait, terminator, entry-predecessor, region-kind,
yield, and context obligations — evaluates under any
presentation environment to the verdict derivation froze.
Presentation neither decides their undecided components nor
overturns their decided ones. Their re-derived verdicts are
recomputations after substitution; identifying those with the
frozen verdicts is invariance for the structure-only families
and decided-value preservation for the term-dependent ones,
and remains named below where not yet proved. -/
theorem groundObligation_presented_eq_frozen
    {env : Nat → Option Term} {oracle : Oracle}
    {obligation : ResidualObligation} {v : Verdict}
    (h : obligation.formula = verdictFormula v) :
    obligation.formula.eval env oracle = v := by
  rw [h]
  exact eval_verdictFormula_env env oracle v

/-- Silence is necessary, not a proof convenience: a declared
parameter assigned by the presentation environment accepts
presented while re-derivation, which substitutes nothing for
it, stays undecided. Identifying the two without silence or
renaming would manufacture that acceptance. -/
example :
    let i32 : Term := .ctor .type ⟨"builtin", "i32"⟩ []
    (Formula.eq (.var 1) i32).eval
        (fun v => if v = 1 then some i32 else none)
        (fun _ => .unknown) = .accept ∧
      (Formula.eq (.var 1) i32).eval (fun _ => none)
        (fun _ => .unknown) = .unknown := by
  constructor <;>
    simp [Formula.eval, Term.subst, Term.isGround, Term.beq,
      Term.beqList]

/-- A frozen undecided ground component stays undecided under a
total presentation environment: totality assigns boundary and
retained variables, and ground carriage is not among the
things it decides. -/
example :
    (verdictFormula .unknown).eval
        (fun _ => some (.ctor .type ⟨"builtin", "i32"⟩ []))
        (fun _ => .accept) = .unknown :=
  eval_verdictFormula_env _ _ _

mutual

/-- Substitution by an environment silent on a term's variables
fixes the term. -/
theorem Term.subst_eq_self_of_silent
    {env : Nat → Option Term} :
    ∀ {t : Term}, (∀ v ∈ t.vars, env v = none) →
      t.subst env = t
  | .ctor s id ps, h => by
      simp only [Term.subst, Term.vars] at h ⊢
      rw [Term.subst_eq_self_of_silent_list ps h]
  | .var v, h => by
      simp only [Term.vars, List.mem_cons, List.not_mem_nil,
        or_false] at h
      simp [Term.subst, h v rfl]
  | .int _, _ => by simp [Term.subst]
  | .str _, _ => by simp [Term.subst]

theorem Term.subst_eq_self_of_silent_list
    {env : Nat → Option Term} :
    ∀ (ps : List Term),
      (∀ v ∈ Term.varsList ps, env v = none) →
      ps.map (Term.subst env) = ps
  | [], _ => rfl
  | p :: ps, h => by
      simp only [List.map_cons, Term.varsList, List.mem_append]
        at h ⊢
      rw [Term.subst_eq_self_of_silent
          (fun v hv => h v (Or.inl hv)),
        Term.subst_eq_self_of_silent_list ps
          (fun v hv => h v (Or.inr hv))]

end

/-- Binding verdicts over mapped items are binding verdicts over
the items with the composed check: mapping items neither adds
nor drops a feasible binding. -/
theorem slotBindingVerdicts_map_items {α β γ : Type}
    {arityOf : α → SlotArity} {check : α → γ → Verdict}
    {f : β → γ} :
    ∀ (slots : List α) (items : List β),
      slotBindingVerdicts arityOf check slots (items.map f) =
        slotBindingVerdicts arityOf
          (fun slot item => check slot (f item)) slots items := by
  intro slots
  induction slots with
  | nil =>
      intro items
      cases items <;> rfl
  | cons slot rest ih =>
      intro items
      cases harity : arityOf slot with
      | single =>
          cases items with
          | nil => simp [slotBindingVerdicts, harity]
          | cons r rs =>
              simp only [List.map_cons, slotBindingVerdicts,
                harity, ih rs]
      | optional =>
          cases items with
          | nil =>
              simp only [List.map_nil, slotBindingVerdicts, harity,
                List.append_nil]
              exact ih []
          | cons r rs =>
              have hih := ih (r :: rs)
              simp only [List.map_cons] at hih
              simp only [List.map_cons, slotBindingVerdicts, harity,
                hih, ih rs]
      | variadic =>
          simp only [slotBindingVerdicts, harity, List.length_map]
          apply List.flatMap_congr
          intro k _
          rw [← List.map_drop, ih (items.drop k)]
          simp only [List.map_take, List.map_map, Function.comp_def]
      | variadicOfVariadic n =>
          simp only [slotBindingVerdicts, harity, List.length_map]
          apply List.flatMap_congr
          intro k _
          rw [← List.map_drop, ih (items.drop k)]
          simp only [List.map_take, List.map_map, Function.comp_def]

/-- Segment runs over mapped terms are the mapped runs. -/
theorem Satisfaction.segmentRuns_map {f : Option Term → Option Term} :
    ∀ (sizes : List Int) (terms : List (Option Term)),
      Satisfaction.segmentRuns sizes (terms.map f) =
        (Satisfaction.segmentRuns sizes terms).map
          (List.map f)
  | [], _ => rfl
  | n :: rest, terms => by
      simp only [Satisfaction.segmentRuns, List.map_cons,
        List.map_take]
      rw [← List.map_drop, Satisfaction.segmentRuns_map rest (terms.drop n.toNat)]

theorem List.zip_map_right {α β γ δ : Type} {g : β → γ}
    {h : α × γ → δ} :
    ∀ (xs : List α) (ys : List β),
      (xs.zip (ys.map g)).map h =
        (xs.zip ys).map (fun p => h (p.1, g p.2)) := by
  intro xs
  induction xs with
  | nil => intro ys; rfl
  | cons x xs ih =>
      intro ys
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih ys]

/-- Instantiation substitutes through inherent attribute values
and touches no attribute name, so the segment-size entries of
the instantiated operation are the substituted entries. -/
theorem Operation.inherentAttrs_filter_instantiateTerms
    (env : BoundaryAssignment) (op : Operation)
    (name : String) :
    ((op.instantiateTerms env).inherentAttrs.filter
        (fun p => p.1 = name)) =
      (op.inherentAttrs.filter (fun p => p.1 = name)).map
        (fun p => (p.1, p.2.subst env)) := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  simp only [Operation.instantiateTerms, List.filter_map,
    Function.comp_def]

/-- Segmented bindings, presented against re-derived, exactly:
under silence on the slot constraints' parameters the presented
size-vector formula decides as re-derivation from the
substituted instance decides, in all three values. A size term
the environment grounds is decoded by the formula's alternatives
exactly as re-derivation decodes it; a size term it does not
ground stays `unknown` on both sides. No gap hypothesis is
needed, because the accepting size vectors are finitely
enumerated from the declaration and the instance count. -/
theorem segmentedPortsResidual_presented_eq_rederived
    {env : Nat → Option Term} {oracle : Oracle}
    {schema : OpSchema} {segmentName : String}
    {slots : List PortSlot} {terms : List (Option Term)}
    {op : Operation}
    (hsilent : ∀ slot : PortSlot, ∀ v ∈ slot.constraint.vars,
      v ≠ Satisfaction.selfVar → env v = none) :
    (segmentedPortsResidual schema segmentName slots terms
        op).eval env oracle =
      (segmentedPortsResidual schema segmentName slots
          (terms.map (Option.map (Term.subst env)))
          (op.instantiateTerms env)).eval (fun _ => none)
          oracle := by
  unfold segmentedPortsResidual
  by_cases hdeclared :
      segmentName ∈ schema.inherentAttrs.map AttrSlot.name
  · rw [if_neg (by simpa using hdeclared),
      if_neg (by simpa using hdeclared),
      Operation.inherentAttrs_filter_instantiateTerms]
    cases hfilter :
        op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | nil => simp [hfilter, Formula.eval]
    | cons p ps =>
        cases ps with
        | cons q qs => simp [hfilter, Formula.eval]
        | nil =>
            obtain ⟨n, term⟩ := p
            simp only [hfilter, List.map_cons, List.map_nil,
              List.length_map]
            rw [segmentSizesFormula_eval (checkV := fun sizes =>
              allVerdict ((slots.zip
                (Satisfaction.segmentRuns sizes
                  (terms.map (Option.map
                    (Term.subst env))))).map
                (fun (slot, run) =>
                  allVerdict (run.map
                    (Satisfaction.portCheck oracle slot))))),
              segmentSizesFormula_eval (checkV := fun sizes =>
              allVerdict ((slots.zip
                (Satisfaction.segmentRuns sizes
                  (terms.map (Option.map
                    (Term.subst env))))).map
                (fun (slot, run) =>
                  allVerdict (run.map
                    (Satisfaction.portCheck oracle slot)))))]
            · rw [Term.subst_none]
            · intro sizes
              rw [eval_andFormula, List.map_map]
              congr 1
              apply List.map_congr_left
              intro x _
              obtain ⟨slot, run⟩ := x
              show (andFormula
                  (run.map (portFormula slot))).eval
                  (fun _ => none) oracle = _
              rw [eval_andFormula, List.map_map]
              congr 1
              apply List.map_congr_left
              intro t _
              exact eval_portFormula oracle slot t
            · intro sizes
              rw [eval_andFormula_env, List.map_map,
                Satisfaction.segmentRuns_map, List.zip_map_right]
              congr 1
              apply List.map_congr_left
              intro x _
              obtain ⟨slot, run⟩ := x
              simp only [Function.comp_apply]
              show (andFormula
                  (run.map (portFormula slot))).eval env oracle =
                allVerdict ((run.map
                  (Option.map (Term.subst env))).map
                  (Satisfaction.portCheck oracle slot))
              rw [eval_andFormula_env, List.map_map, List.map_map]
              congr 1
              apply List.map_congr_left
              intro t _
              simp only [Function.comp_apply]
              exact portFormula_presented_eq_rederived
                (hsilent slot)

  · rw [if_pos hdeclared, if_pos hdeclared,
      bindingResidual_eval_env
        (checkV := fun (slot : PortSlot) (term : Option Term) =>
          Satisfaction.portCheck oracle slot
            (term.map (Term.subst env))),
      bindingResidual_eval
        (checkV := Satisfaction.portCheck oracle)]
    · congr 1
      exact (slotBindingVerdicts_map_items slots terms).symm
    · intro slot term
      exact eval_portFormula oracle slot term
    · intro slot term
      exact portFormula_presented_eq_rederived (hsilent slot)

/-- Decided presented segmented verdicts are re-derived
verdicts, as the equality itself states. -/
theorem segmentedPortsResidual_rederived_of_presented_decided
    {env : Nat → Option Term} {oracle : Oracle}
    {schema : OpSchema} {segmentName : String}
    {slots : List PortSlot} {terms : List (Option Term)}
    {op : Operation} {v : Verdict}
    (hsilent : ∀ slot : PortSlot, ∀ v ∈ slot.constraint.vars,
      v ≠ Satisfaction.selfVar → env v = none)
    (h : (segmentedPortsResidual schema segmentName slots terms
        op).eval env oracle = v) :
    (segmentedPortsResidual schema segmentName slots
        (terms.map (Option.map (Term.subst env)))
        (op.instantiateTerms env)).eval (fun _ => none) oracle =
      v := by
  rw [← segmentedPortsResidual_presented_eq_rederived hsilent]
  exact h

/-- The segmented count obligation, presented against
re-derived, exactly: its size-vector formula decides as the
segmented count verdict of the substituted instance decides, in
all three values and without a gap hypothesis. -/
theorem segmentedCountResidual_presented_eq_rederived
    {env : Nat → Option Term} {oracle : Oracle}
    {schema : OpSchema} {segmentName : String}
    {arities : List SlotArity} {actual : Nat} {op : Operation} :
    (segmentedCountResidual schema segmentName arities actual
        op).eval env oracle =
      segmentedCountVerdict schema segmentName arities actual
        (op.instantiateTerms env) := by
  unfold segmentedCountResidual segmentedCountVerdict
  by_cases hdeclared :
      segmentName ∈ schema.inherentAttrs.map AttrSlot.name
  · rw [if_neg (by simpa using hdeclared),
      if_neg (by simpa using hdeclared),
      Operation.inherentAttrs_filter_instantiateTerms]
    cases hfilter :
        op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | nil => simp [hfilter, Formula.eval]
    | cons p ps =>
        cases ps with
        | cons q qs => simp [hfilter, Formula.eval]
        | nil =>
            obtain ⟨n, term⟩ := p
            simp only [hfilter, List.map_cons, List.map_nil]
            rw [segmentSizesFormula_eval
              (checkV := fun _ => Verdict.accept)]
            · by_cases hg : (term.subst env).isGround = true
              · rw [if_neg (by simp [hg]), if_neg (by simp [hg])]
                cases segmentSizes? (term.subst env) with
                | none => rfl
                | some sizes =>
                    cases hbind : segmentBindingVerdict arities
                        sizes actual <;> simp [hbind]
              · have hg' : (term.subst env).isGround = false := by
                  cases h : (term.subst env).isGround with
                  | false => rfl
                  | true => exact absurd h hg
                rw [if_pos (by simp [hg']), if_pos (by simp [hg'])]
            · intro sizes
              rfl
  · rw [if_pos (by simpa using hdeclared),
      if_pos (by simpa using hdeclared),
      eval_verdictFormula_env]

/-- Instantiation changes carried terms only: identities,
operands, successors, attribute names, and slot counts are
invariant. The structure-only ground families recompute to
their frozen verdicts for exactly this reason. -/
theorem Operation.decl_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).decl = op.decl := by
  cases op; simp [Operation.instantiateTerms]

theorem Operation.successors_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).successors = op.successors := by
  cases op; simp [Operation.instantiateTerms]

theorem Operation.operands_length_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).operands.length =
      op.operands.length := by
  cases op; simp [Operation.instantiateTerms]

theorem Operation.results_length_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).results.length =
      op.results.length := by
  cases op; simp [Operation.instantiateTerms]

theorem Operation.regions_length_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).regions.length =
      op.regions.length := by
  cases op; simp [Operation.instantiateTerms]

theorem Operation.successors_length_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).successors.length =
      op.successors.length := by
  cases op; simp [Operation.instantiateTerms]

theorem Operation.properties_names_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).properties.map Prod.fst =
      op.properties.map Prod.fst := by
  cases op; simp [Operation.instantiateTerms, List.map_map]

theorem Operation.inherentAttrs_names_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).inherentAttrs.map Prod.fst =
      op.inherentAttrs.map Prod.fst := by
  cases op; simp [Operation.instantiateTerms, List.map_map]

theorem Operation.discardableAttrs_names_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).discardableAttrs.map Prod.fst =
      op.discardableAttrs.map Prod.fst := by
  cases op; simp [Operation.instantiateTerms, List.map_map]

theorem Region.blocks_length_instantiateTerms
    (env : BoundaryAssignment) (r : Region) :
    (r.instantiateTerms env).blocks.length = r.blocks.length := by
  cases r; simp [Region.instantiateTerms]

/-- Region block counts recompute identically after
instantiation: block counts are structure, not terms. -/
theorem regionBlockCountsVerdict_instantiateTerms
    (env : BoundaryAssignment) (slots : List RegionSlot)
    (op : Operation) :
    regionBlockCountsVerdict slots
        (op.instantiateTerms env).regions =
      regionBlockCountsVerdict slots op.regions := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  unfold regionBlockCountsVerdict regionBindingVerdicts
  simp only [Operation.instantiateTerms]
  rw [slotBindingVerdicts_map_items]
  have hcheck :
      (fun (slot : RegionSlot) (item : Region) =>
          blockCountVerdict slot.blockCount
            (Region.instantiateTerms env item).blocks.length) =
        (fun (slot : RegionSlot) (r : Region) =>
          blockCountVerdict slot.blockCount
            r.blocks.length) := by
    funext slot r
    rw [Region.blocks_length_instantiateTerms]
  rw [hcheck]

/-- Segmented count verdicts: decided frozen verdicts are
re-derived verdicts, and a segment-size term substitution
fixes makes the recomputation equal. The undecided case is
the same gap as for segmented bindings — a non-ground size
term a witness may make ground. -/
theorem segmentedCountVerdict_instantiateTerms_of_decided
    {env : BoundaryAssignment} {schema : OpSchema}
    {segmentName : String} {arities : List SlotArity}
    {actual : Nat} {op : Operation} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : segmentedCountVerdict schema segmentName arities actual
        op = v) :
    segmentedCountVerdict schema segmentName arities actual
        (op.instantiateTerms env) = v := by
  unfold segmentedCountVerdict at h ⊢
  by_cases hdeclared :
      segmentName ∈ schema.inherentAttrs.map AttrSlot.name
  · simp only [hdeclared, not_true_eq_false, if_false] at h ⊢
    rw [Operation.inherentAttrs_filter_instantiateTerms]
    cases hfilter :
        op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | nil => simpa [hfilter] using h
    | cons p ps =>
        cases ps with
        | cons q qs => simpa [hfilter] using h
        | nil =>
            obtain ⟨n, term⟩ := p
            simp only [hfilter, List.map_cons, List.map_nil] at h ⊢
            by_cases hground : term.isGround = true
            · rw [Term.subst_ground env term hground]
              simpa [hground] using h
            · have hground' : term.isGround = false := by
                cases hg : term.isGround with
                | false => rfl
                | true => exact absurd hg hground
              simp [hground'] at h
              exact absurd h.symm hdecided
  · simp only [hdeclared, if_true] at h ⊢
    exact h

theorem segmentedCountVerdict_instantiateTerms_eq_of_invariant
    {env : BoundaryAssignment} {schema : OpSchema}
    {segmentName : String} {arities : List SlotArity}
    {actual : Nat} {op : Operation}
    (hinvariant : ∀ (n : String) (term : Term),
      op.inherentAttrs.filter (fun p => p.1 = segmentName) =
        [(n, term)] → term.subst env = term) :
    segmentedCountVerdict schema segmentName arities actual
        (op.instantiateTerms env) =
      segmentedCountVerdict schema segmentName arities actual
        op := by
  unfold segmentedCountVerdict
  by_cases hdeclared :
      segmentName ∈ schema.inherentAttrs.map AttrSlot.name
  · simp only [hdeclared, not_true_eq_false, if_false]
    rw [Operation.inherentAttrs_filter_instantiateTerms]
    cases hfilter :
        op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | nil => simp [hfilter]
    | cons p ps =>
        cases ps with
        | cons q qs => simp [hfilter]
        | nil =>
            obtain ⟨n, term⟩ := p
            simp only [hfilter, List.map_cons, List.map_nil]
            rw [hinvariant n term hfilter]
  · simp [hdeclared]

/-- A conjunction of components each preserving decided
verdicts preserves its own decided verdict under
recomputation. -/
theorem allVerdict_eq_of_decided_preserved :
    ∀ {xs ys : List Verdict},
      xs.length = ys.length →
      (∀ p ∈ xs.zip ys,
        (p.1 = .accept → p.2 = .accept) ∧
          (p.1 = .reject → p.2 = .reject)) →
      allVerdict xs ≠ .unknown →
      allVerdict ys = allVerdict xs
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hpres, hdecided => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hhead := hpres (x, y) (by simp)
      have htail : ∀ p ∈ xs.zip ys,
          (p.1 = .accept → p.2 = .accept) ∧
            (p.1 = .reject → p.2 = .reject) :=
        fun p hp => hpres p (List.mem_cons_of_mem _ hp)
      cases x with
      | accept =>
          have hy : y = .accept := hhead.1 rfl
          cases htailv : allVerdict xs with
          | accept =>
              have hys : allVerdict ys = .accept := by
                have h := allVerdict_eq_of_decided_preserved hlen
                  htail (by simp [htailv])
                rw [htailv] at h
                exact h
              simp [allVerdict, hy, hys, htailv]
          | reject =>
              have hys : allVerdict ys = .reject := by
                have h := allVerdict_eq_of_decided_preserved hlen
                  htail (by simp [htailv])
                rw [htailv] at h
                exact h
              simp [allVerdict, hy, hys, htailv]
          | unknown =>
              simp [allVerdict, htailv, Verdict.and] at hdecided
      | reject =>
          have hy : y = .reject := hhead.2 rfl
          simp [allVerdict, hy, Verdict.and]
      | unknown =>
          cases htailv : allVerdict xs with
          | reject =>
              have hys : allVerdict ys = .reject := by
                have h := allVerdict_eq_of_decided_preserved hlen
                  htail (by simp [htailv])
                rw [htailv] at h
                exact h
              simp only [allVerdict, hys, htailv]
              cases y <;> rfl
          | accept =>
              simp [allVerdict, htailv, Verdict.and] at hdecided
          | unknown =>
              simp [allVerdict, htailv, Verdict.and] at hdecided

/-- Conformance recomputation: every component but the two
segmented counts is structure-only and invariant, and the
segmented counts preserve decided verdicts, so a decided
frozen conformance verdict is the re-derived verdict. The
presented obligations themselves are exact under every
environment, segmented counts included, as
`conformanceObligations_presented_eq_rederived` states; this
theorem is about the frozen verdict alone. -/
theorem conformanceVerdictWith_instantiateTerms_of_decided
    {env : BoundaryAssignment} {knownDiscardable : List String}
    {schema : OpSchema} {op : Operation} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : conformanceVerdictWith knownDiscardable schema op = v) :
    conformanceVerdictWith knownDiscardable schema
        (op.instantiateTerms env) = v := by
  have hcomp :
      conformanceVerdictWith knownDiscardable schema
          (op.instantiateTerms env) =
        allVerdict
          [segmentedCountVerdict schema "operandSegmentSizes"
              (schema.operands.map PortSlot.arity)
              op.operands.length (op.instantiateTerms env),
           segmentedCountVerdict schema "resultSegmentSizes"
              (schema.results.map PortSlot.arity)
              op.results.length (op.instantiateTerms env),
           countVerdict (schema.regions.map RegionSlot.arity)
              op.regions.length,
           regionBlockCountsVerdict schema.regions op.regions,
           countVerdict (schema.successors.map SuccessorSlot.arity)
              op.successors.length,
           inherentAttrVerdict schema.properties
              (op.properties.map Prod.fst),
           inherentAttrVerdict schema.inherentAttrs
              (op.inherentAttrs.map Prod.fst),
           declaredAttrOverlapVerdict schema.properties
              schema.inherentAttrs,
           channelDisjointVerdict (op.properties.map Prod.fst)
              (op.inherentAttrs.map Prod.fst),
           channelDisjointVerdict (op.properties.map Prod.fst)
              (op.discardableAttrs.map Prod.fst),
           channelDisjointVerdict (op.inherentAttrs.map Prod.fst)
              (op.discardableAttrs.map Prod.fst),
           discardableVerdictWith knownDiscardable
              (op.discardableAttrs.map Prod.fst)] := by
    unfold conformanceVerdictWith
    rw [Operation.operands_length_instantiateTerms,
      Operation.results_length_instantiateTerms,
      Operation.regions_length_instantiateTerms,
      Operation.successors_length_instantiateTerms,
      Operation.properties_names_instantiateTerms,
      Operation.inherentAttrs_names_instantiateTerms,
      Operation.discardableAttrs_names_instantiateTerms,
      regionBlockCountsVerdict_instantiateTerms]
  rw [hcomp, ← h]
  unfold conformanceVerdictWith
  refine allVerdict_eq_of_decided_preserved ?_ ?_ ?_
  · rfl
  · intro p hp
    simp only [List.zip_cons_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.zip_nil_right] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun ha =>
        segmentedCountVerdict_instantiateTerms_of_decided
          (by simp) ha,
        fun hr =>
        segmentedCountVerdict_instantiateTerms_of_decided
          (by simp) hr⟩
    · exact ⟨fun ha =>
        segmentedCountVerdict_instantiateTerms_of_decided
          (by simp) ha,
        fun hr =>
        segmentedCountVerdict_instantiateTerms_of_decided
          (by simp) hr⟩
    all_goals exact ⟨fun h => h, fun h => h⟩
  · intro hu
    apply hdecided
    have hunk : conformanceVerdictWith knownDiscardable schema
        op = .unknown := hu
    rw [h] at hunk
    exact hunk

/-- Conformance obligations, presented against re-derived,
exactly: the segmented count formulas decide as the
substituted instance's segmented counts decide, and every
other component is structure instantiation does not touch, so
the presented conjunction equals the re-derived conformance
verdict in all three values under every environment. -/
theorem conformanceObligations_presented_eq_rederived
    {env : Nat → Option Term} {oracle : Oracle}
    {knownDiscardable : List String} {schema : OpSchema}
    {op : Operation} :
    (andFormula ((conformanceObligations knownDiscardable schema
        op).map ResidualObligation.formula)).eval env oracle =
      conformanceVerdictWith knownDiscardable schema
        (op.instantiateTerms env) := by
  unfold conformanceObligations conformanceVerdictWith
  rw [eval_andFormula_env]
  simp only [List.map_cons, List.map_nil, eval_verdictFormula_env,
    segmentedCountResidual_presented_eq_rederived,
    Operation.operands_length_instantiateTerms,
    Operation.results_length_instantiateTerms,
    Operation.regions_length_instantiateTerms,
    Operation.successors_length_instantiateTerms,
    Operation.properties_names_instantiateTerms,
    Operation.inherentAttrs_names_instantiateTerms,
    Operation.discardableAttrs_names_instantiateTerms,
    regionBlockCountsVerdict_instantiateTerms]

/-- Conformance recomputation is equal when substitution fixes
both segment-size terms. -/
theorem conformanceVerdictWith_instantiateTerms_eq_of_invariant
    {env : BoundaryAssignment} {knownDiscardable : List String}
    {schema : OpSchema} {op : Operation}
    (hinvariant : ∀ (segmentName n : String) (term : Term),
      op.inherentAttrs.filter (fun p => p.1 = segmentName) =
        [(n, term)] → term.subst env = term) :
    conformanceVerdictWith knownDiscardable schema
        (op.instantiateTerms env) =
      conformanceVerdictWith knownDiscardable schema op := by
  unfold conformanceVerdictWith
  rw [Operation.operands_length_instantiateTerms,
    Operation.results_length_instantiateTerms,
    Operation.regions_length_instantiateTerms,
    Operation.successors_length_instantiateTerms,
    Operation.properties_names_instantiateTerms,
    Operation.inherentAttrs_names_instantiateTerms,
    Operation.discardableAttrs_names_instantiateTerms,
    regionBlockCountsVerdict_instantiateTerms,
    segmentedCountVerdict_instantiateTerms_eq_of_invariant
      (fun n term h => hinvariant "operandSegmentSizes" n term h),
    segmentedCountVerdict_instantiateTerms_eq_of_invariant
      (fun n term h => hinvariant "resultSegmentSizes" n term h)]

/-- Local shape verdicts recompute identically: kind, block
identities, successor targets, and declaration presence are
structure instantiation does not touch. -/
theorem localShapeVerdict_instantiateTerms
    (ctx : Environment) (env : BoundaryAssignment)
    (kind : RegionKind) (blocks : List Block) :
    localShapeVerdict ctx kind
        (blocks.map (Block.instantiateTerms env)) =
      localShapeVerdict ctx kind blocks := by
  unfold localShapeVerdict
  have hids : (blocks.map (Block.instantiateTerms env)).map
        Block.id = blocks.map Block.id := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    cases b; simp [Block.instantiateTerms]
  have hsucc : (blocks.map (Block.instantiateTerms env)).any
        (fun b => b.ops.any (fun op =>
          op.successors.any
            (fun s => s.fst ∉
              (blocks.map (Block.instantiateTerms env)).map
                Block.id))) =
      blocks.any (fun b => b.ops.any (fun op =>
        op.successors.any
          (fun s => s.fst ∉ blocks.map Block.id))) := by
    rw [List.any_map, hids]
    congr 1
    funext b
    obtain ⟨id, args, ops⟩ := b
    simp only [Block.instantiateTerms, Function.comp_def,
      List.any_map]
    congr 1
    funext op
    rw [Operation.successors_instantiateTerms]
  have hdecl : (blocks.map (Block.instantiateTerms env)).any
        (fun b => b.ops.any (fun op =>
          (ctx.lookup op.decl).isNone)) =
      blocks.any (fun b => b.ops.any (fun op =>
        (ctx.lookup op.decl).isNone)) := by
    rw [List.any_map]
    congr 1
    funext b
    obtain ⟨id, args, ops⟩ := b
    simp only [Block.instantiateTerms, Function.comp_def,
      List.any_map]
    congr 1
    funext op
    rw [Operation.decl_instantiateTerms]
  rw [List.length_map, hsucc, hids, hdecl]

mutual

/-- Structural shape obligations recompute to themselves
after instantiation, obligation for obligation: the family is
structure-only, so presented, frozen, and re-derived verdicts
coincide exactly. -/
theorem regionShapeObligations_instantiateTerms
    (ctx : Environment) (env : BoundaryAssignment)
    (owner : CtorId) :
    ∀ r : Region,
      regionShapeObligations ctx owner (r.instantiateTerms env) =
        regionShapeObligations ctx owner r
  | ⟨kind, blocks⟩ => by
      simp only [Region.instantiateTerms, regionShapeObligations,
        localShapeVerdict_instantiateTerms]
      congr 1
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro b _
      exact blockShapeObligations_instantiateTerms ctx env b

theorem blockShapeObligations_instantiateTerms
    (ctx : Environment) (env : BoundaryAssignment) :
    ∀ b : Block,
      blockShapeObligations ctx (b.instantiateTerms env) =
        blockShapeObligations ctx b
  | ⟨id, args, ops⟩ => by
      simp only [Block.instantiateTerms, blockShapeObligations,
        List.flatMap_map]
      apply List.flatMap_congr
      intro op _
      exact opShapeObligations_instantiateTerms ctx env op

theorem opShapeObligations_instantiateTerms
    (ctx : Environment) (env : BoundaryAssignment) :
    ∀ op : Operation,
      opShapeObligations ctx (op.instantiateTerms env) =
        opShapeObligations ctx op
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩ => by
      simp only [Operation.instantiateTerms, opShapeObligations,
        List.flatMap_map]
      apply List.flatMap_congr
      intro r _
      exact regionShapeObligations_instantiateTerms ctx env decl r

end


/-- Instantiation fixes operands, result identities, block
identities, block-argument identities, and region kinds: the
remaining structure-only families recompute to their frozen
verdicts for exactly this reason. -/
theorem Operation.operands_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).operands = op.operands := by
  cases op; simp [Operation.instantiateTerms]

theorem Operation.results_fst_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).results.map Prod.fst =
      op.results.map Prod.fst := by
  cases op; simp [Operation.instantiateTerms, List.map_map]

theorem Block.id_instantiateTerms
    (env : BoundaryAssignment) (b : Block) :
    (b.instantiateTerms env).id = b.id := by
  cases b; simp [Block.instantiateTerms]

theorem Block.args_fst_instantiateTerms
    (env : BoundaryAssignment) (b : Block) :
    (b.instantiateTerms env).args.map Prod.fst =
      b.args.map Prod.fst := by
  cases b; simp [Block.instantiateTerms, List.map_map]

theorem Block.ops_length_instantiateTerms
    (env : BoundaryAssignment) (b : Block) :
    (b.instantiateTerms env).ops.length = b.ops.length := by
  cases b; simp [Block.instantiateTerms]

theorem Region.blocks_instantiateTerms
    (env : BoundaryAssignment) (r : Region) :
    (r.instantiateTerms env).blocks =
      r.blocks.map (Block.instantiateTerms env) := by
  cases r; simp [Region.instantiateTerms]

theorem Region.kind_instantiateTerms
    (env : BoundaryAssignment) (r : Region) :
    (r.instantiateTerms env).kind = r.kind := by
  cases r; simp [Region.instantiateTerms]

mutual

theorem Graph.regionDefs_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ r : Region,
      Graph.regionDefs (r.instantiateTerms env) =
        Graph.regionDefs r
  | ⟨_, blocks⟩ => by
      simp only [Region.instantiateTerms, Graph.regionDefs,
        List.flatMap_map]
      apply List.flatMap_congr
      intro b _
      exact Graph.blockDefs_instantiateTerms env b

theorem Graph.blockDefs_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ b : Block,
      Graph.blockDefs (b.instantiateTerms env) =
        Graph.blockDefs b
  | ⟨_, args, ops⟩ => by
      simp only [Block.instantiateTerms, Graph.blockDefs,
        List.map_map, Function.comp_def, List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro op _
      exact Graph.opDefs_instantiateTerms env op

theorem Graph.opDefs_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ op : Operation,
      Graph.opDefs (op.instantiateTerms env) =
        Graph.opDefs op
  | ⟨_, _, results, _, _, _, _, regions⟩ => by
      simp only [Operation.instantiateTerms, Graph.opDefs,
        List.map_map, Function.comp_def, List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro r _
      exact Graph.regionDefs_instantiateTerms env r

end

mutual

theorem Graph.regionUses_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ r : Region,
      Graph.regionUses (r.instantiateTerms env) =
        Graph.regionUses r
  | ⟨_, blocks⟩ => by
      simp only [Region.instantiateTerms, Graph.regionUses,
        List.flatMap_map]
      apply List.flatMap_congr
      intro b _
      exact Graph.blockUses_instantiateTerms env b

theorem Graph.blockUses_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ b : Block,
      Graph.blockUses (b.instantiateTerms env) =
        Graph.blockUses b
  | ⟨_, _, ops⟩ => by
      simp only [Block.instantiateTerms, Graph.blockUses,
        List.flatMap_map]
      apply List.flatMap_congr
      intro op _
      exact Graph.opUses_instantiateTerms env op

theorem Graph.opUses_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ op : Operation,
      Graph.opUses (op.instantiateTerms env) =
        Graph.opUses op
  | ⟨_, operands, _, _, _, _, successors, regions⟩ => by
      simp only [Operation.instantiateTerms, Graph.opUses,
        List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro r _
      exact Graph.regionUses_instantiateTerms env r

end

/-- Instantiation of a region, unfolded: same kind, blocks
mapped. -/
theorem Region.instantiateTerms_eq (env : BoundaryAssignment)
    (r : Region) :
    r.instantiateTerms env =
      ⟨r.kind, r.blocks.map (Block.instantiateTerms env)⟩ := by
  cases r; simp [Region.instantiateTerms]

theorem map_fst_map_pair {α : Type} (ps : List (α × Term))
    (f : Term → Term) :
    (ps.map (fun p => (p.1, f p.2))).map Prod.fst =
      ps.map Prod.fst := by
  simp [List.map_map]

/-- Structural obligations recompute to themselves after
instantiation, obligation for obligation: duplicate
definitions, undefined uses, and region shape are structure. -/
theorem structuralObligations_instantiate
    (ctx : Environment) (env : BoundaryAssignment)
    (d : Definition) :
    structuralObligations ctx (d.instantiate env) =
      structuralObligations ctx d := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  unfold structuralObligations Definition.instantiate
  dsimp only
  rw [Graph.regionDefs_instantiateTerms,
    Graph.regionUses_instantiateTerms,
    regionShapeObligations_instantiateTerms]
  simp only [List.map_map, Function.comp_def]

theorem Dominance.topLevelDefs_instantiateTerms
    (env : BoundaryAssignment) (r : Region) :
    Dominance.topLevelDefs (r.instantiateTerms env) =
      Dominance.topLevelDefs r := by
  obtain ⟨kind, blocks⟩ := r
  unfold Dominance.topLevelDefs
  simp only [Region.instantiateTerms, List.flatMap_map]
  apply List.flatMap_congr
  intro b _
  obtain ⟨bid, args, ops⟩ := b
  simp only [Block.instantiateTerms, List.map_map,
    Function.comp_def]
  congr 1
  rw [List.zipIdx_map]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  obtain ⟨op, idx⟩ := p
  have hresults : (op.instantiateTerms env).results =
      op.results.map (fun q => (q.1, q.2.subst env)) := by
    cases op; simp [Operation.instantiateTerms]
  dsimp only [Prod.map]
  rw [hresults, List.map_map]
  apply List.map_congr_left
  intro v _
  obtain ⟨vid, ty⟩ := v
  rfl

theorem Dominance.edges_instantiateTerms
    (env : BoundaryAssignment) (r : Region) :
    Dominance.edges (r.instantiateTerms env) =
      Dominance.edges r := by
  obtain ⟨kind, blocks⟩ := r
  unfold Dominance.edges
  simp only [Region.instantiateTerms, List.flatMap_map]
  apply List.flatMap_congr
  intro b _
  obtain ⟨bid, args, ops⟩ := b
  simp only [Block.instantiateTerms, List.flatMap_map]
  apply List.flatMap_congr
  intro op _
  rw [Operation.successors_instantiateTerms]

theorem Dominance.reachable_instantiateTerms
    (env : BoundaryAssignment) (r : Region)
    (excluded : Option BlockId) :
    Dominance.reachable (r.instantiateTerms env) excluded =
      Dominance.reachable r excluded := by
  obtain ⟨kind, blocks⟩ := r
  cases blocks with
  | nil => simp [Region.instantiateTerms, Dominance.reachable]
  | cons b rest =>
      unfold Dominance.reachable
      simp only [Region.instantiateTerms, List.map_cons,
        Block.id_instantiateTerms, List.length_map]
      rw [show (⟨kind, Block.instantiateTerms env b ::
              rest.map (Block.instantiateTerms env)⟩ : Region) =
            Region.instantiateTerms env ⟨kind, b :: rest⟩ by
          simp [Region.instantiateTerms],
        Dominance.edges_instantiateTerms]
      simp

theorem Dominance.dominates_instantiateTerms
    (env : BoundaryAssignment) (r : Region) (a b : BlockId) :
    Dominance.dominates (r.instantiateTerms env) a b =
      Dominance.dominates r a b := by
  unfold Dominance.dominates
  rw [Dominance.reachable_instantiateTerms,
    Dominance.reachable_instantiateTerms]

theorem Dominance.visibleAt_instantiateTerms
    (env : BoundaryAssignment) (r : Region)
    (outer : List ValueId) (block : BlockId) (pos : Nat) :
    Dominance.visibleAt (r.instantiateTerms env) outer block
        pos =
      Dominance.visibleAt r outer block pos := by
  unfold Dominance.visibleAt
  rw [Dominance.topLevelDefs_instantiateTerms]
  congr 2
  funext d
  rw [Dominance.dominates_instantiateTerms]

private theorem filterExitBlocks_map_instantiateTerms
    (env : BoundaryAssignment)
    (es : List (BlockId × BlockId)) :
    ∀ blocks : List Block,
      ((blocks.map (Block.instantiateTerms env)).filter
          (fun b => !(es.any fun e => e.1 == b.id))).map
          (fun b => (b.id, b.ops.length)) =
        (blocks.filter
          (fun b => !(es.any fun e => e.1 == b.id))).map
          (fun b => (b.id, b.ops.length))
  | [] => rfl
  | b :: rest => by
      simp only [List.map_cons, List.filter_cons]
      by_cases h : (!(es.any fun e => e.1 == b.id)) = true
      · have h' : (!(es.any fun e =>
            e.1 == (b.instantiateTerms env).id)) = true := by
          rwa [Block.id_instantiateTerms]
        simp [h, h', Block.id_instantiateTerms,
          Block.ops_length_instantiateTerms,
          filterExitBlocks_map_instantiateTerms env es rest]
      · have h' : (!(es.any fun e =>
            e.1 == (b.instantiateTerms env).id)) ≠ true := by
          rwa [Block.id_instantiateTerms]
        simp [h, h',
          filterExitBlocks_map_instantiateTerms env es rest]

/-- Exit blocks keep their identities and operation counts under
instantiation: successor edges and block structure are structure. -/
theorem Dominance.exitBlocks_instantiateTerms_map
    (env : BoundaryAssignment) (r : Region) :
    (Dominance.exitBlocks (r.instantiateTerms env)).map
        (fun b => (b.id, b.ops.length)) =
      (Dominance.exitBlocks r).map
        (fun b => (b.id, b.ops.length)) := by
  obtain ⟨kind, blocks⟩ := r
  unfold Dominance.exitBlocks
  simp only [Region.instantiateTerms]
  have hedge : Dominance.edges
        ⟨kind, blocks.map (Block.instantiateTerms env)⟩ =
      Dominance.edges ⟨kind, blocks⟩ := by
    have h := Dominance.edges_instantiateTerms env
      ⟨kind, blocks⟩
    simpa only [Region.instantiateTerms] using h
  rw [hedge]
  exact filterExitBlocks_map_instantiateTerms env _ blocks

/-- Boundary-output scope is invariant under instantiation of the
body terms and boundary types: outer identities, top-level
definitions, region kind, exit blocks, and visibility are
structure. -/
theorem Dominance.outputVerdict_instantiateTerms
    (env : BoundaryAssignment) (inputs outputs outputs' :
      List (ValueId × Term)) (body : Region) (v : ValueId)
    (f : Term → Term) :
    Dominance.outputVerdict
        ⟨⟨inputs.map (fun p => (p.1, f p.2)), outputs'⟩,
          body.instantiateTerms env⟩ v =
      Dominance.outputVerdict ⟨⟨inputs, outputs⟩, body⟩ v := by
  unfold Dominance.outputVerdict
  rw [map_fst_map_pair, Dominance.topLevelDefs_instantiateTerms,
    Region.kind_instantiateTerms]
  cases body.kind with
  | graph => rfl
  | unknown => rfl
  | ssacfg =>
      rw [Dominance.exitBlocks_instantiateTerms_map]
      cases (Dominance.exitBlocks body).map
          (fun b => (b.id, b.ops.length)) with
      | nil => rfl
      | cons p ps =>
          simp only [Dominance.visibleAt_instantiateTerms]

theorem Dominance.useVerdicts_instantiateTerms
    (env : BoundaryAssignment) (visible : List ValueId)
    (op : Operation) :
    Dominance.useVerdicts visible (op.instantiateTerms env) =
      Dominance.useVerdicts visible op := by
  unfold Dominance.useVerdicts
  rw [Operation.operands_instantiateTerms,
    Operation.successors_instantiateTerms]

mutual

/-- Dominance obligations recompute to themselves after
instantiation, obligation for obligation: visibility,
reachability, uses, and region kinds are structure. -/
theorem dominanceRegionObligations_instantiateTerms
    (env : BoundaryAssignment) (owner : CtorId)
    (outer : List ValueId) :
    ∀ r : Region,
      dominanceRegionObligations (r.instantiateTerms env) owner
          outer =
        dominanceRegionObligations r owner outer
  | ⟨.unknown, blocks⟩ => by
      simp [Region.instantiateTerms, dominanceRegionObligations]
  | ⟨.graph, blocks⟩ => by
      simp only [Region.instantiateTerms,
        dominanceRegionObligations, List.length_map]
      split
      · rfl
      · rw [List.flatMap_map]
        apply List.flatMap_congr
        intro b _
        have hdefs :
            (Dominance.topLevelDefs
              ⟨.graph, blocks.map (Block.instantiateTerms env)⟩).map
                Prod.fst =
              (Dominance.topLevelDefs ⟨.graph, blocks⟩).map
                Prod.fst := by
          rw [show (⟨.graph, blocks.map
                  (Block.instantiateTerms env)⟩ : Region) =
                Region.instantiateTerms env ⟨.graph, blocks⟩ by
              simp [Region.instantiateTerms],
            Dominance.topLevelDefs_instantiateTerms]
        rw [hdefs]
        exact dominanceBlockObligations_instantiateTerms env
          owner _ b
  | ⟨.ssacfg, blocks⟩ => by
      simp only [Region.instantiateTerms,
        dominanceRegionObligations, List.flatMap_map]
      apply List.flatMap_congr
      intro b _
      rw [show (⟨.ssacfg, blocks.map
              (Block.instantiateTerms env)⟩ : Region) =
            Region.instantiateTerms env ⟨.ssacfg, blocks⟩ by
          simp [Region.instantiateTerms]]
      exact dominanceSsaBlockObligations_instantiateTerms env
        owner ⟨.ssacfg, blocks⟩ outer b
termination_by r => 2 * (Yield.regionUnits r).length
decreasing_by
  all_goals
    have h := Yield.length_flatMap_le_of_mem
      (f := Yield.blockUnits) ‹_›
    simp [Yield.regionUnits, List.length_flatMap] at h ⊢; omega

theorem dominanceBlockObligations_instantiateTerms
    (env : BoundaryAssignment) (owner : CtorId)
    (visible : List ValueId) :
    ∀ b : Block,
      dominanceBlockObligations (b.instantiateTerms env) owner
          visible =
        dominanceBlockObligations b owner visible
  | ⟨_, _, ops⟩ => by
      simp only [Block.instantiateTerms,
        dominanceBlockObligations, List.flatMap_map]
      apply List.flatMap_congr
      intro op _
      exact dominanceOpObligations_instantiateTerms env owner
        visible op
termination_by b => 2 * (Yield.blockUnits b).length
decreasing_by
  have h := Yield.length_flatMap_le_of_mem
    (f := Yield.opUnits) ‹_›
  simp [Yield.blockUnits, List.length_flatMap] at h ⊢; omega

theorem dominanceSsaBlockObligations_instantiateTerms
    (env : BoundaryAssignment) (owner : CtorId) (r : Region)
    (outer : List ValueId) :
    ∀ b : Block,
      dominanceSsaBlockObligations (b.instantiateTerms env)
          owner (r.instantiateTerms env) outer =
        dominanceSsaBlockObligations b owner r outer
  | ⟨bid, _, ops⟩ => by
      simp only [Block.instantiateTerms,
        dominanceSsaBlockObligations,
        Dominance.reachable_instantiateTerms]
      congr 1
      exact dominanceSsaOpsObligations_instantiateTerms env
        owner r outer bid 0 ops
termination_by b => 2 * (Yield.blockUnits b).length
decreasing_by
  simp only [Yield.blockUnits, List.length_cons,
    List.length_flatMap]
  omega

theorem dominanceSsaOpsObligations_instantiateTerms
    (env : BoundaryAssignment) (owner : CtorId) (r : Region)
    (outer : List ValueId) (bid : BlockId) (idx : Nat) :
    ∀ ops : List Operation,
      dominanceSsaOpsObligations
          (ops.map (Operation.instantiateTerms env)) owner
          (r.instantiateTerms env) outer bid idx =
        dominanceSsaOpsObligations ops owner r outer bid idx
  | [] => by simp [dominanceSsaOpsObligations]
  | op :: ops => by
      simp only [List.map_cons, dominanceSsaOpsObligations,
        Dominance.visibleAt_instantiateTerms]
      rw [dominanceOpObligations_instantiateTerms,
        dominanceSsaOpsObligations_instantiateTerms env owner r
          outer bid (idx + 1) ops]
termination_by ops => 2 * (ops.flatMap Yield.opUnits).length + 1
decreasing_by
  · have h := Yield.length_flatMap_le_of_mem
      (f := Yield.opUnits) (a := op) (l := op :: ops) (by simp)
    simp only [List.length_flatMap] at h ⊢
    omega
  · have h : 0 < (Yield.opUnits op).length := by
      rw [Yield.opUnits_eq]; simp
    simp only [List.flatMap_cons, List.length_append]
    omega

theorem dominanceOpObligations_instantiateTerms
    (env : BoundaryAssignment) (owner : CtorId)
    (visible : List ValueId) :
    ∀ op : Operation,
      dominanceOpObligations (op.instantiateTerms env) owner
          visible =
        dominanceOpObligations op owner visible
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩ => by
      simp only [Operation.instantiateTerms,
        dominanceOpObligations, List.flatMap_map,
        Dominance.useVerdicts_instantiateTerms]
      congr 1
      apply List.flatMap_congr
      intro r _
      exact dominanceRegionObligations_instantiateTerms env decl
        visible r
termination_by op => 2 * (Yield.opUnits op).length
decreasing_by
  have h := Yield.length_flatMap_le_of_mem
    (f := Yield.regionUnits) ‹_›
  rw [Yield.opUnits_eq] at *
  simp [List.length_flatMap] at h ⊢; omega

end

theorem dominanceOutputVerdict_instantiate
    (env : BoundaryAssignment) (d : Definition) (v : ValueId) :
    dominanceOutputVerdict (d.instantiate env).graph v =
      dominanceOutputVerdict d.graph v := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  unfold dominanceOutputVerdict Definition.instantiate
  exact Dominance.outputVerdict_instantiateTerms _ inputs outputs
    _ body v _

theorem dominanceObligations_instantiate
    (env : BoundaryAssignment) (d : Definition) :
    dominanceObligations (d.instantiate env) =
      dominanceObligations d := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  unfold dominanceObligations Definition.instantiate
  dsimp only
  rw [map_fst_map_pair, dominanceRegionObligations_instantiateTerms]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro o _
  obtain ⟨v, ty⟩ := o
  show (⟨.boundaryOutputScope, id,
      verdictFormula
        (dominanceOutputVerdict
          (Definition.instantiate env
            ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩).graph
          v)⟩ : ResidualObligation) =
    ⟨.boundaryOutputScope, id,
      verdictFormula
        (dominanceOutputVerdict
          ⟨⟨inputs, outputs⟩, body⟩ v)⟩
  rw [dominanceOutputVerdict_instantiate]

/-- Entry-predecessor discipline is structure: successor edges
and the entry identity do not mention carried terms. -/
theorem entryPredecessorVerdict_instantiateTerms
    (env : BoundaryAssignment) (r : Region) :
    WellFormed.entryPredecessorVerdict
        (r.instantiateTerms env) =
      WellFormed.entryPredecessorVerdict r := by
  obtain ⟨kind, blocks⟩ := r
  cases blocks with
  | nil =>
      simp [Region.instantiateTerms,
        WellFormed.entryPredecessorVerdict]
  | cons b rest =>
      unfold WellFormed.entryPredecessorVerdict
      simp only [Region.instantiateTerms, List.map_cons,
        Block.id_instantiateTerms]
      rw [show (⟨kind, Block.instantiateTerms env b ::
              rest.map (Block.instantiateTerms env)⟩ : Region) =
            Region.instantiateTerms env ⟨kind, b :: rest⟩ by
          simp [Region.instantiateTerms],
        Dominance.edges_instantiateTerms]

/-- Terminator discipline is structure: operation identities,
successor presence, and block shape do not mention carried
terms. -/
theorem blockVerdict_instantiateTerms
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    (singleBlock : Bool) (noTerminator : Verdict) (b : Block) :
    WellFormed.blockVerdict ctx singleBlock noTerminator
        (b.instantiateTerms env) =
      WellFormed.blockVerdict ctx singleBlock noTerminator b := by
  obtain ⟨bid, args, ops⟩ := b
  unfold WellFormed.blockVerdict
  have hdrop : (ops.map (Operation.instantiateTerms env)).dropLast =
      ops.dropLast.map (Operation.instantiateTerms env) :=
    (List.map_dropLast).symm
  have hlast : (ops.map (Operation.instantiateTerms env)).getLast? =
      ops.getLast?.map (Operation.instantiateTerms env) :=
    List.getLast?_map
  simp only [Block.instantiateTerms, hdrop, hlast, List.map_map,
    Function.comp_def]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro op _
    rw [Operation.successors_instantiateTerms,
      Operation.decl_instantiateTerms]
  · cases hlast' : ops.getLast? with
    | none => rfl
    | some op =>
        simp only [Option.map_some, Operation.decl_instantiateTerms]

/-- Region-kind agreement is structure: declared kinds against
actual kinds, neither mentioning carried terms. -/
theorem regionKindsVerdict_instantiateTerms
    (env : BoundaryAssignment) (slots : List RegionSlot)
    (op : Operation) :
    regionKindsVerdict slots (op.instantiateTerms env).regions =
      regionKindsVerdict slots op.regions := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  unfold regionKindsVerdict regionBindingVerdicts
  simp only [Operation.instantiateTerms]
  rw [slotBindingVerdicts_map_items]
  congr 2
  funext slot r
  rw [Region.kind_instantiateTerms]

/-- Context well-formedness does not mention the body at all:
instantiation leaves the context obligation unchanged. -/
theorem contextWellFormedObligation_instantiate
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    (d : Definition) :
    (⟨.contextWellFormed, (d.instantiate env).id,
      verdictFormula ctx.wellFormedVerdict⟩ :
        ResidualObligation) =
      ⟨.contextWellFormed, d.id,
        verdictFormula ctx.wellFormedVerdict⟩ := by
  obtain ⟨id, graph, provenance⟩ := d
  rfl


/-- Decided-value preservation, packaged: a verdict that
preserves acceptance and rejection separately preserves every
decided value. The undecided value is not preserved — a
witness may decide it — and no equality is claimed there. -/
theorem verdict_eq_of_decided_preserved {a b v : Verdict}
    (haccept : a = .accept → b = .accept)
    (hreject : a = .reject → b = .reject)
    (hdecided : v ≠ .unknown) (h : a = v) : b = v := by
  cases v with
  | accept => exact haccept h
  | reject => exact hreject h
  | unknown => exact absurd rfl hdecided

theorem Verdict.and_eq_of_decided_preserved
    {a₁ a₂ b₁ b₂ v : Verdict}
    (h₁ : (a₁ = .accept → b₁ = .accept) ∧
      (a₁ = .reject → b₁ = .reject))
    (h₂ : (a₂ = .accept → b₂ = .accept) ∧
      (a₂ = .reject → b₂ = .reject))
    (hdecided : v ≠ .unknown)
    (h : Verdict.and a₁ a₂ = v) :
    Verdict.and b₁ b₂ = v := by
  apply verdict_eq_of_decided_preserved _ _ hdecided h
  · intro ha
    rw [Verdict.and_accept_iff] at ha ⊢
    exact ⟨h₁.1 ha.1, h₂.1 ha.2⟩
  · intro hr
    rw [Verdict.and_reject_iff] at hr ⊢
    cases hr with
    | inl hr => exact Or.inl (h₁.2 hr)
    | inr hr => exact Or.inr (h₂.2 hr)

theorem Verdict.implies_eq_of_decided_preserved
    {a b c d v : Verdict}
    (hante : a = c)
    (hcons : (b = .accept → d = .accept) ∧
      (b = .reject → d = .reject))
    (hdecided : v ≠ .unknown)
    (h : Verdict.implies a b = v) :
    Verdict.implies c d = v := by
  subst hante
  cases a <;> cases b <;> cases d <;> cases v <;>
    simp_all [Verdict.implies, Verdict.or, Verdict.not]

/-- Conjunction over a mapped family preserves decided values
when every member does: acceptance is componentwise and a
definite rejection is a named member's. -/
theorem allVerdict_map_eq_of_decided {α : Type}
    {f g : α → Verdict} {l : List α} {v : Verdict}
    (h : ∀ a ∈ l,
      (f a = .accept → g a = .accept) ∧
        (f a = .reject → g a = .reject))
    (hdecided : v ≠ .unknown)
    (hfv : allVerdict (l.map f) = v) :
    allVerdict (l.map g) = v := by
  apply verdict_eq_of_decided_preserved _ _ hdecided hfv
  · intro ha
    rw [allVerdict_accept_iff] at ha ⊢
    intro w hw
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hw
    exact (h a ha').1 (ha _ (List.mem_map.mpr ⟨a, ha', rfl⟩))
  · intro hr
    rw [allVerdict_reject_iff] at hr ⊢
    obtain ⟨w, hw, hwr⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr
      ⟨w, hw, (h w hw).2 hwr⟩

theorem allVerdict_flatMap_eq_of_decided {α : Type}
    {f g : α → List Verdict} {l : List α} {v : Verdict}
    (h : ∀ a ∈ l,
      (allVerdict (f a) = .accept →
        allVerdict (g a) = .accept) ∧
        (allVerdict (f a) = .reject →
          allVerdict (g a) = .reject))
    (hdecided : v ≠ .unknown)
    (hfv : allVerdict (l.flatMap f) = v) :
    allVerdict (l.flatMap g) = v := by
  apply verdict_eq_of_decided_preserved _ _ hdecided hfv
  · intro ha
    rw [allVerdict_accept_iff] at ha ⊢
    intro w hw
    obtain ⟨a, ha', hw'⟩ := List.mem_flatMap.mp hw
    have hga : allVerdict (g a) = .accept := by
      apply (h a ha').1
      rw [allVerdict_accept_iff]
      intro u hu
      exact ha u (List.mem_flatMap.mpr ⟨a, ha', hu⟩)
    exact allVerdict_accept_iff.mp hga w hw'
  · intro hr
    rw [allVerdict_reject_iff] at hr ⊢
    obtain ⟨a, ha', hw'⟩ := List.mem_flatMap.mp hr
    have hga : allVerdict (g a) = .reject := by
      apply (h a ha').2
      exact allVerdict_reject_of_mem hw' rfl
    rw [allVerdict_reject_iff] at hga
    exact List.mem_flatMap.mpr ⟨a, ha', hga⟩

mutual

/-- Identical terms stay identical under one substitution:
acceptance by identity is not lost to a witness. -/
theorem Term.beq_subst (env : BoundaryAssignment) :
    ∀ {a b : Term}, a.beq b = true →
      (a.subst env).beq (b.subst env) = true
  | .ctor s₁ id₁ ps₁, .ctor s₂ id₂ ps₂, h => by
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hps⟩ := h
      simp only [Term.subst, Term.beq, Bool.and_eq_true,
        beq_iff_eq, true_and]
      exact Term.beqList_subst env hps
  | .var a, .var b, h => by
      simp only [Term.beq, beq_iff_eq] at h
      subst h
      exact Term.beq_refl _
  | .int a, .int b, h => by
      simp only [Term.beq, beq_iff_eq] at h
      subst h
      simp [Term.subst, Term.beq]
  | .str a, .str b, h => by
      simp only [Term.beq, beq_iff_eq] at h
      subst h
      simp [Term.subst, Term.beq]
  | .ctor _ _ _, .var _, h => by simp [Term.beq] at h
  | .ctor _ _ _, .int _, h => by simp [Term.beq] at h
  | .ctor _ _ _, .str _, h => by simp [Term.beq] at h
  | .var _, .ctor _ _ _, h => by simp [Term.beq] at h
  | .var _, .int _, h => by simp [Term.beq] at h
  | .var _, .str _, h => by simp [Term.beq] at h
  | .int _, .ctor _ _ _, h => by simp [Term.beq] at h
  | .int _, .var _, h => by simp [Term.beq] at h
  | .int _, .str _, h => by simp [Term.beq] at h
  | .str _, .ctor _ _ _, h => by simp [Term.beq] at h
  | .str _, .var _, h => by simp [Term.beq] at h
  | .str _, .int _, h => by simp [Term.beq] at h

theorem Term.beqList_subst (env : BoundaryAssignment) :
    ∀ {ps qs : List Term}, Term.beqList ps qs = true →
      Term.beqList (ps.map (Term.subst env))
        (qs.map (Term.subst env)) = true
  | [], [], _ => rfl
  | p :: ps, q :: qs, h => by
      simp only [Term.beqList, Bool.and_eq_true] at h
      simp only [List.map_cons, Term.beqList, Bool.and_eq_true]
      exact ⟨Term.beq_subst env h.1,
        Term.beqList_subst env h.2⟩
  | [], _ :: _, h => by simp [Term.beqList] at h
  | _ :: _, [], h => by simp [Term.beqList] at h

end

/-- Term-agreement verdicts preserve decided values under
substitution: identity acceptance survives, and a ground
mismatch is fixed by substitution on both sides. An
unresolved pair stays free for a witness to decide. -/
theorem termEqVerdict_subst_of_decided
    (env : BoundaryAssignment) {a b : Term} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : Shaped.termEqVerdict a b = v) :
    Shaped.termEqVerdict (a.subst env) (b.subst env) = v := by
  unfold Shaped.termEqVerdict at h ⊢
  apply verdict_eq_of_decided_preserved _ _ hdecided h
  · intro ha
    by_cases hbeq : a.beq b = true
    · simp [Term.beq_subst env hbeq]
    · simp only [hbeq, Bool.false_eq_true, if_false] at ha
      split at ha
      · simp at ha
      · simp at ha
  · intro hr
    by_cases hbeq : a.beq b = true
    · simp [hbeq] at hr
    · have hbeq' : a.beq b = false := by
        cases hb : a.beq b with
        | false => rfl
        | true => exact absurd hb hbeq
      simp only [hbeq', Bool.false_eq_true, if_false] at hr
      split at hr
      · rename_i hground
        simp only [Bool.and_eq_true] at hground
        rw [Term.subst_ground env a hground.1,
          Term.subst_ground env b hground.2]
        simp [hbeq', hground]
      · simp at hr

theorem sameTypeVerdict_subst_of_decided
    (env : BoundaryAssignment) {a b : Term} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : WellFormed.sameTypeVerdict a b = v) :
    WellFormed.sameTypeVerdict (a.subst env) (b.subst env) =
      v :=
  termEqVerdict_subst_of_decided env hdecided h

/-- Carried-type verdicts preserve decided values: a ground
type constructor is fixed, a wrong sort stays wrong, and an
unresolved variable is exactly the undecided case. -/
theorem typeTermVerdict_subst_of_decided
    (env : BoundaryAssignment) {t : Term} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : Typing.typeTermVerdict t = v) :
    Typing.typeTermVerdict (t.subst env) = v := by
  cases t with
  | ctor sort id params =>
      cases sort with
      | type =>
          unfold Typing.typeTermVerdict at h
          by_cases hground :
              (Term.ctor .type id params).isGround = true
          · rw [Term.subst_ground env _ hground]
            exact h
          · have hground' :
                (Term.ctor .type id params).isGround = false := by
              cases hg : (Term.ctor .type id params).isGround with
              | false => rfl
              | true => exact absurd hg hground
            simp [hground'] at h
            exact absurd h.symm hdecided
      | attr =>
          simp [Typing.typeTermVerdict, Term.subst] at h ⊢
          exact h
      | prop =>
          simp [Typing.typeTermVerdict, Term.subst] at h ⊢
          exact h
      | affine =>
          simp [Typing.typeTermVerdict, Term.subst] at h ⊢
          exact h
      | symbolRef =>
          simp [Typing.typeTermVerdict, Term.subst] at h ⊢
          exact h
  | var id =>
      simp [Typing.typeTermVerdict] at h
      exact absurd h.symm hdecided
  | int n =>
      simp [Typing.typeTermVerdict, Term.subst] at h ⊢
      exact h
  | str s =>
      simp [Typing.typeTermVerdict, Term.subst] at h ⊢
      exact h

/- Typed definitions of an instantiated region are the
substituted typed definitions, identity by identity. -/
mutual

theorem Typing.regionTypedDefs_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ r : Region,
      Typing.regionTypedDefs (r.instantiateTerms env) =
        (Typing.regionTypedDefs r).map
          (fun p => (p.1, p.2.subst env))
  | ⟨_, blocks⟩ => by
      simp only [Region.instantiateTerms,
        Typing.regionTypedDefs, List.flatMap_map, List.map_flatMap]
      apply List.flatMap_congr
      intro b _
      exact Typing.blockTypedDefs_instantiateTerms env b

theorem Typing.blockTypedDefs_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ b : Block,
      Typing.blockTypedDefs (b.instantiateTerms env) =
        (Typing.blockTypedDefs b).map
          (fun p => (p.1, p.2.subst env))
  | ⟨_, args, ops⟩ => by
      simp only [Block.instantiateTerms, Typing.blockTypedDefs,
        List.map_append, List.map_map, Function.comp_def,
        List.flatMap_map, List.map_flatMap]
      congr 1
      apply List.flatMap_congr
      intro op _
      exact Typing.opTypedDefs_instantiateTerms env op

theorem Typing.opTypedDefs_instantiateTerms
    (env : BoundaryAssignment) :
    ∀ op : Operation,
      Typing.opTypedDefs (op.instantiateTerms env) =
        (Typing.opTypedDefs op).map
          (fun p => (p.1, p.2.subst env))
  | ⟨_, _, results, _, _, _, _, regions⟩ => by
      simp only [Operation.instantiateTerms, Typing.opTypedDefs,
        List.map_append, List.map_map, Function.comp_def,
        List.flatMap_map, List.map_flatMap]
      congr 1
      apply List.flatMap_congr
      intro r _
      exact Typing.regionTypedDefs_instantiateTerms env r

end

theorem Typing.typeOf?_map_subst (env : BoundaryAssignment)
    (types : List (ValueId × Term)) (v : ValueId) :
    Typing.typeOf?
        (types.map (fun p => (p.1, p.2.subst env))) v =
      (Typing.typeOf? types v).map (Term.subst env) := by
  unfold Typing.typeOf?
  induction types with
  | nil => simp
  | cons p types ih =>
      obtain ⟨w, t⟩ := p
      simp only [List.map_cons, List.find?_cons]
      by_cases hw : (w == v) = true
      · simp [hw]
      · have hw' : (w == v) = false := by
          cases h : (w == v) with
          | false => rfl
          | true => exact absurd h hw
        simp only [hw', Bool.false_eq_true, if_false]
        exact ih

/-- Type-match verdicts preserve decided values: identity
acceptance survives substitution, a ground mismatch is fixed
on both sides, and a missing definition stays missing. -/
theorem typeMatchVerdict_subst_of_decided
    (env : BoundaryAssignment)
    {types : List (ValueId × Term)} {v : ValueId}
    {expected : Term} {w : Verdict}
    (hdecided : w ≠ .unknown)
    (h : Typing.typeMatchVerdict types v expected = w) :
    Typing.typeMatchVerdict
        (types.map (fun p => (p.1, p.2.subst env))) v
        (expected.subst env) = w := by
  unfold Typing.typeMatchVerdict at h ⊢
  rw [Typing.typeOf?_map_subst]
  cases htype : Typing.typeOf? types v with
  | none =>
      simp [htype] at h
      exact absurd h.symm hdecided
  | some actual =>
      simp only [htype, Option.map_some] at h ⊢
      exact termEqVerdict_subst_of_decided env hdecided h

theorem filter_map_pair_subst (env : BoundaryAssignment)
    (rest : List (ValueId × Term)) (w : ValueId) :
    (rest.map (fun p => (p.1, p.2.subst env))).filter
        (fun p => p.1 == w) =
      (rest.filter (fun p => p.1 == w)).map
        (fun p => (p.1, p.2.subst env)) := by
  induction rest with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨x, y⟩ := p
      simp only [List.map_cons, List.filter_cons]
      by_cases hx : (x == w) = true
      · simp [hx, ih]
      · have hx' : (x == w) = false := by
          cases hh : (x == w) with
          | false => rfl
          | true => exact absurd hh hx
        simp [hx', ih]

theorem zip_map_pair_subst (env : BoundaryAssignment) :
    ∀ (xs : List ValueId) (args : List (ValueId × Term)),
      xs.zip (args.map (fun p => (p.1, p.2.subst env))) =
        (xs.zip args).map
          (fun p => (p.1, (p.2.1, p.2.2.subst env)))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, (w, t) :: args => by
      simp [zip_map_pair_subst env xs args]

/-- Identity consistency preserves decided values: identical
carried types stay identical, conflicting ground types stay
conflicting, and unresolved conflicts are the undecided case
a witness may settle. -/
theorem consistencyVerdict_subst_of_decided
    (env : BoundaryAssignment) :
    ∀ {types : List (ValueId × Term)} {v : Verdict},
      v ≠ .unknown →
      Typing.consistencyVerdict types = v →
      Typing.consistencyVerdict
          (types.map (fun p => (p.1, p.2.subst env))) = v
  | [], _, _, h => h
  | (w, t) :: rest, v, hdecided, h => by
      unfold Typing.consistencyVerdict at h
      have hpair :
          (allVerdict ((rest.filter (fun p => p.1 == w)).map
              (fun p => if t.beq p.2 then .accept
                else if t.isGround && p.2.isGround then .reject
                else .unknown)) = .accept →
            allVerdict
              (((rest.map (fun p => (p.1, p.2.subst env))).filter
                  (fun p => p.1 == w)).map
                (fun p => if (t.subst env).beq p.2 then .accept
                  else if (t.subst env).isGround &&
                      p.2.isGround then .reject
                  else .unknown)) = .accept) ∧
          (allVerdict ((rest.filter (fun p => p.1 == w)).map
              (fun p => if t.beq p.2 then .accept
                else if t.isGround && p.2.isGround then .reject
                else .unknown)) = .reject →
            allVerdict
              (((rest.map (fun p => (p.1, p.2.subst env))).filter
                  (fun p => p.1 == w)).map
                (fun p => if (t.subst env).beq p.2 then .accept
                  else if (t.subst env).isGround &&
                      p.2.isGround then .reject
                  else .unknown)) = .reject) := by
        have hfilter := filter_map_pair_subst env rest w
        rw [hfilter, List.map_map]
        constructor
        · intro ha
          rw [allVerdict_accept_iff] at ha ⊢
          intro u hu
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          have hpv := ha _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
          obtain ⟨x, y⟩ := p
          dsimp only at hpv ⊢
          exact termEqVerdict_subst_of_decided env (by simp) hpv
        · intro hr
          rw [allVerdict_reject_iff] at hr ⊢
          obtain ⟨p, hp, hur⟩ := List.mem_map.mp hr
          refine List.mem_map.mpr ⟨p, hp, ?_⟩
          obtain ⟨x, y⟩ := p
          dsimp only at hur ⊢
          exact termEqVerdict_subst_of_decided env (by simp) hur
      have htail :
          (Typing.consistencyVerdict rest = .accept →
            Typing.consistencyVerdict
              (rest.map (fun p => (p.1, p.2.subst env))) =
                .accept) ∧
          (Typing.consistencyVerdict rest = .reject →
            Typing.consistencyVerdict
              (rest.map (fun p => (p.1, p.2.subst env))) =
                .reject) :=
        ⟨fun ha => consistencyVerdict_subst_of_decided env
            (by simp) ha,
         fun hr => consistencyVerdict_subst_of_decided env
            (by simp) hr⟩
      show Typing.consistencyVerdict
          ((w, t.subst env) ::
            rest.map (fun p => (p.1, p.2.subst env))) = v
      unfold Typing.consistencyVerdict
      exact Verdict.and_eq_of_decided_preserved hpair htail
        hdecided h

/-- Successor-edge verdicts preserve decided values: target
resolution and operand count are structure, and each forwarded
type match preserves its decided value. -/
theorem successorVerdict_subst_of_decided
    (env : BoundaryAssignment)
    {types : List (ValueId × Term)} {blocks : List Block}
    {succ : BlockId × List ValueId} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : Typing.successorVerdict types blocks succ = v) :
    Typing.successorVerdict
        (types.map (fun p => (p.1, p.2.subst env)))
        (blocks.map (Block.instantiateTerms env)) succ = v := by
  unfold Typing.successorVerdict at h ⊢
  have hfind :
      (blocks.map (Block.instantiateTerms env)).find?
          (fun b => b.id == succ.1) =
        (blocks.find? (fun b => b.id == succ.1)).map
          (Block.instantiateTerms env) := by
    induction blocks with
    | nil => rfl
    | cons b blocks ih =>
        simp only [List.map_cons, List.find?_cons]
        by_cases hb : (b.id == succ.1) = true
        · simp [hb, Block.id_instantiateTerms]
        · have hb' : (b.id == succ.1) = false := by
            cases hh : (b.id == succ.1) with
            | false => rfl
            | true => exact absurd hh hb
          simp [hb', Block.id_instantiateTerms, ih]
  rw [hfind]
  cases htarget : blocks.find? (fun b => b.id == succ.1) with
  | none =>
      simp [htarget] at h
      exact absurd h.symm hdecided
  | some target =>
      simp only [htarget, Option.map_some] at h ⊢
      obtain ⟨bid, args, ops⟩ := target
      simp only [Block.instantiateTerms, List.length_map] at h ⊢
      by_cases hlen : succ.2.length ≠ args.length
      · simp [hlen] at h ⊢
        exact h
      · have hlen' : ¬ (succ.2.length != args.length) = true := by
          simp [hlen]
        simp only [hlen', Bool.not_eq_true, if_false] at h ⊢
        have hzip := zip_map_pair_subst env succ.2 args
        rw [hzip, List.map_map]
        exact allVerdict_map_eq_of_decided
          (fun p _ =>
            ⟨fun ha => typeMatchVerdict_subst_of_decided env
                (by simp) ha,
             fun hr => typeMatchVerdict_subst_of_decided env
                (by simp) hr⟩)
          hdecided h

mutual

/-- Successor-edge families preserve decided values at every
depth. -/
theorem regionSuccessorVerdicts_subst_of_decided
    (env : BoundaryAssignment)
    (types : List (ValueId × Term)) (v : Verdict)
    (hdecided : v ≠ .unknown) :
    ∀ r : Region,
      allVerdict (Typing.regionSuccessorVerdicts types r) = v →
      allVerdict (Typing.regionSuccessorVerdicts
        (types.map (fun p => (p.1, p.2.subst env)))
        (r.instantiateTerms env)) = v
  | ⟨_, blocks⟩, h => by
      simp only [Region.instantiateTerms,
        Typing.regionSuccessorVerdicts] at h ⊢
      rw [List.flatMap_map]
      exact allVerdict_flatMap_eq_of_decided
        (fun b _ =>
          ⟨fun ha => blockSuccessorVerdicts_subst_of_decided env
              types .accept (by simp) blocks b ha,
           fun hr => blockSuccessorVerdicts_subst_of_decided env
              types .reject (by simp) blocks b hr⟩)
        hdecided h

theorem blockSuccessorVerdicts_subst_of_decided
    (env : BoundaryAssignment)
    (types : List (ValueId × Term)) (v : Verdict)
    (hdecided : v ≠ .unknown) (blocks : List Block) :
    ∀ b : Block,
      allVerdict (Typing.blockSuccessorVerdicts types blocks b) =
          v →
      allVerdict (Typing.blockSuccessorVerdicts
        (types.map (fun p => (p.1, p.2.subst env)))
        (blocks.map (Block.instantiateTerms env))
        (b.instantiateTerms env)) = v
  | ⟨_, _, ops⟩, h => by
      simp only [Block.instantiateTerms,
        Typing.blockSuccessorVerdicts] at h ⊢
      rw [List.flatMap_map]
      exact allVerdict_flatMap_eq_of_decided
        (fun op _ =>
          ⟨fun ha => opSuccessorVerdicts_subst_of_decided env
              types .accept (by simp) blocks op ha,
           fun hr => opSuccessorVerdicts_subst_of_decided env
              types .reject (by simp) blocks op hr⟩)
        hdecided h

theorem opSuccessorVerdicts_subst_of_decided
    (env : BoundaryAssignment)
    (types : List (ValueId × Term)) (v : Verdict)
    (hdecided : v ≠ .unknown) (blocks : List Block) :
    ∀ op : Operation,
      allVerdict (Typing.opSuccessorVerdicts types blocks op) =
          v →
      allVerdict (Typing.opSuccessorVerdicts
        (types.map (fun p => (p.1, p.2.subst env)))
        (blocks.map (Block.instantiateTerms env))
        (op.instantiateTerms env)) = v
  | ⟨_, _, _, _, _, _, successors, regions⟩, h => by
      simp only [Operation.instantiateTerms,
        Typing.opSuccessorVerdicts, List.map_append,
        allVerdict_append] at h ⊢
      rw [List.flatMap_map]
      refine Verdict.and_eq_of_decided_preserved ?_ ?_
        hdecided h
      · constructor
        · intro ha
          exact allVerdict_map_eq_of_decided
            (fun succ _ =>
              ⟨fun hsucc =>
                successorVerdict_subst_of_decided env (by simp)
                  hsucc,
               fun hsucc =>
                successorVerdict_subst_of_decided env (by simp)
                  hsucc⟩)
            (by simp) ha
        · intro hr
          exact allVerdict_map_eq_of_decided
            (fun succ _ =>
              ⟨fun hsucc =>
                successorVerdict_subst_of_decided env (by simp)
                  hsucc,
               fun hsucc =>
                successorVerdict_subst_of_decided env (by simp)
                  hsucc⟩)
            (by simp) hr
      · constructor
        · intro ha
          exact allVerdict_flatMap_eq_of_decided
            (fun r _ =>
              ⟨fun hr => regionSuccessorVerdicts_subst_of_decided
                  env types .accept (by simp) r hr,
               fun hr => regionSuccessorVerdicts_subst_of_decided
                  env types .reject (by simp) r hr⟩)
            (by simp) ha
        · intro hr
          exact allVerdict_flatMap_eq_of_decided
            (fun r _ =>
              ⟨fun hrr => regionSuccessorVerdicts_subst_of_decided
                  env types .accept (by simp) r hrr,
               fun hrr => regionSuccessorVerdicts_subst_of_decided
                  env types .reject (by simp) r hrr⟩)
            (by simp) hr

end

/-- Typing coherence preserves decided values under
instantiation: every component — consistency, carried terms,
boundary outputs, successor edges — preserves its own, and an
undecided coherence verdict is exactly what a witness may
settle. -/
theorem typingGraphVerdict_instantiate_of_decided
    (env : BoundaryAssignment) {d : Definition} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : Typing.graphVerdict d.graph = v) :
    Typing.graphVerdict (d.instantiate env).graph = v := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  unfold Typing.graphVerdict at h ⊢
  unfold Definition.instantiate at ⊢
  dsimp only at h ⊢
  have htypes :
      (inputs.map (fun p =>
          (p.1, p.2.subst
            (Definition.restrictedAssignment
              ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ env))) ++
        Typing.regionTypedDefs
          (body.instantiateTerms
            (Definition.restrictedAssignment
              ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ env))) =
        (inputs ++ Typing.regionTypedDefs body).map
          (fun p => (p.1, p.2.subst
            (Definition.restrictedAssignment
              ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ env))) := by
    rw [Typing.regionTypedDefs_instantiateTerms, List.map_append]
  rw [htypes]
  set env' := Definition.restrictedAssignment
    ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ env with henv'
  have hcomp :
      ∀ (f g : Verdict) (l₁ l₂ : List Verdict),
        ((f = .accept → g = .accept) ∧
          (f = .reject → g = .reject)) →
        ((allVerdict l₁ = .accept → allVerdict l₂ = .accept) ∧
          (allVerdict l₁ = .reject → allVerdict l₂ = .reject)) →
        (allVerdict (f :: l₁) = .accept →
          allVerdict (g :: l₂) = .accept) ∧
        (allVerdict (f :: l₁) = .reject →
          allVerdict (g :: l₂) = .reject) := by
    intro f g l₁ l₂ hf hl
    simp only [allVerdict]
    constructor
    · intro ha
      rw [Verdict.and_accept_iff] at ha ⊢
      exact ⟨hf.1 ha.1, hl.1 ha.2⟩
    · intro hr
      rw [Verdict.and_reject_iff] at hr ⊢
      cases hr with
      | inl hr => exact Or.inl (hf.2 hr)
      | inr hr => exact Or.inr (hl.2 hr)
  apply verdict_eq_of_decided_preserved _ _ hdecided h
  all_goals
    intro hv
    have hpres := hcomp
      (Typing.consistencyVerdict
        (inputs ++ Typing.regionTypedDefs body))
      (Typing.consistencyVerdict
        ((inputs ++ Typing.regionTypedDefs body).map
          (fun p => (p.1, p.2.subst env'))))
      ((inputs ++ Typing.regionTypedDefs body).map
          (fun p => Typing.typeTermVerdict p.2) ++
        outputs.map (fun p =>
          Verdict.and (Typing.typeTermVerdict p.2)
            (Typing.typeMatchVerdict
              (inputs ++ Typing.regionTypedDefs body) p.1 p.2)) ++
        Typing.regionSuccessorVerdicts
          (inputs ++ Typing.regionTypedDefs body) body)
      (((inputs ++ Typing.regionTypedDefs body).map
          (fun p => (p.1, p.2.subst env'))).map
          (fun p => Typing.typeTermVerdict p.2) ++
        (outputs.map (fun p => (p.1, p.2.subst env'))).map
          (fun p =>
            Verdict.and (Typing.typeTermVerdict p.2)
              (Typing.typeMatchVerdict
                ((inputs ++ Typing.regionTypedDefs body).map
                  (fun p => (p.1, p.2.subst env'))) p.1 p.2)) ++
        Typing.regionSuccessorVerdicts
          ((inputs ++ Typing.regionTypedDefs body).map
            (fun p => (p.1, p.2.subst env')))
          (body.instantiateTerms env'))
      ⟨fun ha => consistencyVerdict_subst_of_decided env'
          (by simp) ha,
       fun hr => consistencyVerdict_subst_of_decided env'
          (by simp) hr⟩
      (by
        rw [allVerdict_append, allVerdict_append,
          allVerdict_append, allVerdict_append]
        constructor
        · intro ha
          rw [Verdict.and_accept_iff] at ha ⊢
          refine ⟨?_, ?_⟩
          · rw [Verdict.and_accept_iff] at ha ⊢
            refine ⟨?_, ?_⟩
            · rw [List.map_map] at *
              exact allVerdict_map_eq_of_decided
                (fun p _ =>
                  ⟨fun hp => typeTermVerdict_subst_of_decided
                      env' (by simp) hp,
                   fun hp => typeTermVerdict_subst_of_decided
                      env' (by simp) hp⟩)
                (by simp) ha.1.1
            · rw [List.map_map] at *
              exact allVerdict_map_eq_of_decided
                (fun p _ =>
                  ⟨fun hp =>
                    Verdict.and_eq_of_decided_preserved
                      ⟨fun h1 => typeTermVerdict_subst_of_decided
                          env' (by simp) h1,
                       fun h1 => typeTermVerdict_subst_of_decided
                          env' (by simp) h1⟩
                      ⟨fun h2 =>
                        typeMatchVerdict_subst_of_decided env'
                          (by simp) h2,
                       fun h2 =>
                        typeMatchVerdict_subst_of_decided env'
                          (by simp) h2⟩
                      (by simp) hp,
                   fun hp =>
                    Verdict.and_eq_of_decided_preserved
                      ⟨fun h1 => typeTermVerdict_subst_of_decided
                          env' (by simp) h1,
                       fun h1 => typeTermVerdict_subst_of_decided
                          env' (by simp) h1⟩
                      ⟨fun h2 =>
                        typeMatchVerdict_subst_of_decided env'
                          (by simp) h2,
                       fun h2 =>
                        typeMatchVerdict_subst_of_decided env'
                          (by simp) h2⟩
                      (by simp) hp⟩)
                (by simp) ha.1.2
          · exact regionSuccessorVerdicts_subst_of_decided env'
              _ .accept (by simp) body ha.2
        · intro hr
          rw [Verdict.and_reject_iff] at hr ⊢
          cases hr with
          | inl hr =>
              refine Or.inl ?_
              rw [Verdict.and_reject_iff] at hr ⊢
              cases hr with
              | inl hr =>
                  refine Or.inl ?_
                  rw [List.map_map] at *
                  exact allVerdict_map_eq_of_decided
                    (fun p _ =>
                      ⟨fun hp => typeTermVerdict_subst_of_decided
                          env' (by simp) hp,
                       fun hp => typeTermVerdict_subst_of_decided
                          env' (by simp) hp⟩)
                    (by simp) hr
              | inr hr =>
                  refine Or.inr ?_
                  rw [List.map_map] at *
                  exact allVerdict_map_eq_of_decided
                    (fun p _ =>
                      ⟨fun hp =>
                        Verdict.and_eq_of_decided_preserved
                          ⟨fun h1 =>
                            typeTermVerdict_subst_of_decided
                              env' (by simp) h1,
                           fun h1 =>
                            typeTermVerdict_subst_of_decided
                              env' (by simp) h1⟩
                          ⟨fun h2 =>
                            typeMatchVerdict_subst_of_decided env'
                              (by simp) h2,
                           fun h2 =>
                            typeMatchVerdict_subst_of_decided env'
                              (by simp) h2⟩
                          (by simp) hp,
                       fun hp =>
                        Verdict.and_eq_of_decided_preserved
                          ⟨fun h1 =>
                            typeTermVerdict_subst_of_decided
                              env' (by simp) h1,
                           fun h1 =>
                            typeTermVerdict_subst_of_decided
                              env' (by simp) h1⟩
                          ⟨fun h2 =>
                            typeMatchVerdict_subst_of_decided env'
                              (by simp) h2,
                           fun h2 =>
                            typeMatchVerdict_subst_of_decided env'
                              (by simp) h2⟩
                          (by simp) hp⟩)
                    (by simp) hr
          | inr hr =>
              exact Or.inr
                (regionSuccessorVerdicts_subst_of_decided env'
                  _ .reject (by simp) body hr))
    exact verdict_eq_of_decided_preserved hpres.1 hpres.2
      (by simp) hv

/-- Forwarding verdicts preserve decided values: operand
count is structure, and each forwarded type match preserves
its decided value. -/
theorem yieldVerdict_subst_of_decided
    (env : BoundaryAssignment)
    {types : List (ValueId × Term)}
    {target : List (ValueId × Term)}
    {operands : List ValueId} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : Yield.yieldVerdict types target operands = v) :
    Yield.yieldVerdict
        (types.map (fun p => (p.1, p.2.subst env)))
        (target.map (fun p => (p.1, p.2.subst env)))
        operands = v := by
  unfold Yield.yieldVerdict at h ⊢
  simp only [List.length_map] at h ⊢
  by_cases hlen : operands.length ≠ target.length
  · simp [hlen] at h ⊢
    exact h
  · have hlen' : ¬ (operands.length != target.length) = true := by
      simp [hlen]
    simp only [hlen', Bool.not_eq_true, if_false] at h ⊢
    rw [zip_map_pair_subst, List.map_map]
    exact allVerdict_map_eq_of_decided
      (fun p _ =>
        ⟨fun ha => typeMatchVerdict_subst_of_decided env
            (by simp) ha,
         fun hr => typeMatchVerdict_subst_of_decided env
            (by simp) hr⟩)
      hdecided h

/-- Target resolution commutes with instantiation: parent
results and region-entry arguments substitute, and an
undetermined target stays undetermined. -/
theorem Yield.resolveTarget_instantiateTerms
    (env : BoundaryAssignment) (parent : Option Operation)
    (t : Yield.Target) :
    Yield.resolveTarget (parent.map (Operation.instantiateTerms env)) t =
      (Yield.resolveTarget parent t).map
        (List.map (fun p => (p.1, p.2.subst env))) := by
  cases t with
  | parentResults =>
      cases parent with
      | none => rfl
      | some op =>
          obtain ⟨decl, operands, results, properties,
            inherentAttrs, discardableAttrs, successors,
            regions⟩ := op
          simp [Yield.resolveTarget, Operation.instantiateTerms]
  | regionEntry index =>
      cases parent with
      | none => rfl
      | some op =>
          obtain ⟨decl, operands, results, properties,
            inherentAttrs, discardableAttrs, successors,
            regions⟩ := op
          simp only [Option.map_some, Operation.instantiateTerms,
            Yield.resolveTarget]
          rw [List.getElem?_map]
          cases hregion : regions[index]? with
          | none => simp [hregion]
          | some r =>
              obtain ⟨kind, blocks⟩ := r
              cases blocks with
              | nil => simp [hregion, Region.instantiateTerms]
              | cons b rest =>
                  obtain ⟨bid, args, ops⟩ := b
                  simp [hregion, Region.instantiateTerms,
                    Block.instantiateTerms]

/-- Edge verdicts preserve decided values: the dropped prefix
is a count, target resolution commutes with instantiation,
and each target's forwarding verdict preserves its decided
value. An undetermined target is the undecided case. -/
theorem yieldEdgeVerdict_subst_of_decided
    (env : BoundaryAssignment)
    {types : List (ValueId × Term)} {parent : Option Operation}
    {e : Yield.Edge} {operands : List ValueId} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : Yield.edgeVerdict types parent e operands = v) :
    Yield.edgeVerdict
        (types.map (fun p => (p.1, p.2.subst env)))
        (parent.map (Operation.instantiateTerms env)) e
        operands = v := by
  unfold Yield.edgeVerdict at h ⊢
  by_cases hdrop : operands.length < e.dropOperands
  · simp [hdrop] at h ⊢
    exact h
  · simp only [hdrop, if_false] at h ⊢
    exact allVerdict_map_eq_of_decided
      (fun t _ => by
        rw [Yield.resolveTarget_instantiateTerms]
        cases htarget : Yield.resolveTarget parent t with
        | none =>
            simp only [htarget, Option.map_none]
            exact ⟨fun ha => by simp at ha,
              fun hr => by simp at hr⟩
        | some target =>
            simp only [htarget, Option.map_some]
            exact ⟨fun ha => yieldVerdict_subst_of_decided env
                (by simp) ha,
              fun hr => yieldVerdict_subst_of_decided env
                (by simp) hr⟩)
      hdecided h

mutual

/-- Yield families preserve decided values at every depth:
edge matching is by declaration identity, which instantiation
fixes, and nested regions are judged under their instantiated
holders. -/
theorem yieldRegionVerdicts_subst_of_decided
    (env : BoundaryAssignment) (registry : List Yield.Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat)
    (v : Verdict) (hdecided : v ≠ .unknown) :
    ∀ r : Region,
      allVerdict (Yield.regionVerdicts registry types parent
          regionIndex r) = v →
      allVerdict (Yield.regionVerdicts registry
        (types.map (fun p => (p.1, p.2.subst env)))
        (parent.map (Operation.instantiateTerms env))
        regionIndex (r.instantiateTerms env)) = v
  | ⟨_, blocks⟩, h => by
      simp only [Region.instantiateTerms,
        Yield.regionVerdicts] at h ⊢
      rw [List.flatMap_map]
      exact allVerdict_flatMap_eq_of_decided
        (fun b _ =>
          ⟨fun ha => yieldBlockVerdicts_subst_of_decided env
              registry types parent regionIndex .accept
              (by simp) b ha,
           fun hr => yieldBlockVerdicts_subst_of_decided env
              registry types parent regionIndex .reject
              (by simp) b hr⟩)
        hdecided h
termination_by r => 2 * (Yield.regionUnits r).length
decreasing_by
  all_goals
    have h := Yield.length_flatMap_le_of_mem
      (f := Yield.blockUnits) ‹_›
    rw [Yield.regionUnits_eq]
    simp only [List.length_cons]
    omega

theorem yieldBlockVerdicts_subst_of_decided
    (env : BoundaryAssignment) (registry : List Yield.Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat)
    (v : Verdict) (hdecided : v ≠ .unknown) :
    ∀ b : Block,
      allVerdict (Yield.blockVerdicts registry types parent
          regionIndex b) = v →
      allVerdict (Yield.blockVerdicts registry
        (types.map (fun p => (p.1, p.2.subst env)))
        (parent.map (Operation.instantiateTerms env))
        regionIndex (b.instantiateTerms env)) = v
  | ⟨_, _, ops⟩, h => by
      simp only [Block.instantiateTerms,
        Yield.blockVerdicts] at h ⊢
      rw [List.flatMap_map]
      exact allVerdict_flatMap_eq_of_decided
        (fun op _ =>
          ⟨fun ha => yieldOpVerdicts_subst_of_decided env
              registry types parent regionIndex .accept
              (by simp) op ha,
           fun hr => yieldOpVerdicts_subst_of_decided env
              registry types parent regionIndex .reject
              (by simp) op hr⟩)
        hdecided h
termination_by b => 2 * (Yield.blockUnits b).length
decreasing_by
  all_goals
    have h := Yield.length_flatMap_le_of_mem
      (f := Yield.opUnits) ‹_›
    simp [Yield.blockUnits, List.length_flatMap] at h ⊢; omega

theorem yieldOpVerdicts_subst_of_decided
    (env : BoundaryAssignment) (registry : List Yield.Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat)
    (v : Verdict) (hdecided : v ≠ .unknown) :
    ∀ op : Operation,
      allVerdict (Yield.opVerdicts registry types parent
          regionIndex op) = v →
      allVerdict (Yield.opVerdicts registry
        (types.map (fun p => (p.1, p.2.subst env)))
        (parent.map (Operation.instantiateTerms env))
        regionIndex (op.instantiateTerms env)) = v
  | op, h => by
      unfold Yield.opVerdicts at h ⊢
      simp only [List.map_append, allVerdict_append] at h ⊢
      have hdecl : (op.instantiateTerms env).decl = op.decl :=
        Operation.decl_instantiateTerms env op
      have hparent :
          (parent.map (Operation.instantiateTerms env)).map
              Operation.decl =
            parent.map Operation.decl := by
        cases parent with
        | none => rfl
        | some p =>
            simp [Operation.decl_instantiateTerms]
      rw [hdecl, hparent, Operation.operands_instantiateTerms]
      refine Verdict.and_eq_of_decided_preserved ?_ ?_
        hdecided h
      · constructor
        · intro ha
          exact allVerdict_map_eq_of_decided
            (fun e _ =>
              ⟨fun he => yieldEdgeVerdict_subst_of_decided env
                  (by simp) he,
               fun he => yieldEdgeVerdict_subst_of_decided env
                  (by simp) he⟩)
            (by simp) ha
        · intro hr
          exact allVerdict_map_eq_of_decided
            (fun e _ =>
              ⟨fun he => yieldEdgeVerdict_subst_of_decided env
                  (by simp) he,
               fun he => yieldEdgeVerdict_subst_of_decided env
                  (by simp) he⟩)
            (by simp) hr
      · have hregions :
            (op.instantiateTerms env).regions =
              op.regions.map (Region.instantiateTerms env) := by
          cases op; simp [Operation.instantiateTerms]
        rw [hregions]
        constructor
        · intro ha
          exact yieldRegionsVerdicts_subst_of_decided env
            registry types op 0 .accept (by simp) op.regions ha
        · intro hr
          exact yieldRegionsVerdicts_subst_of_decided env
            registry types op 0 .reject (by simp) op.regions hr
termination_by op => 2 * (Yield.opUnits op).length
decreasing_by
  all_goals
    rw [Yield.opUnits_eq]
    simp only [List.length_cons]
    omega

theorem yieldRegionsVerdicts_subst_of_decided
    (env : BoundaryAssignment) (registry : List Yield.Edge)
    (types : List (ValueId × Term)) (parent : Operation)
    (regionIndex : Nat) (v : Verdict)
    (hdecided : v ≠ .unknown) :
    ∀ regions : List Region,
      allVerdict (Yield.regionsVerdicts registry types parent
          regionIndex regions) = v →
      allVerdict (Yield.regionsVerdicts registry
        (types.map (fun p => (p.1, p.2.subst env)))
        (parent.instantiateTerms env) regionIndex
        (regions.map (Region.instantiateTerms env))) = v
  | [], h => by
      simp only [List.map_nil, Yield.regionsVerdicts] at h ⊢
      exact h
  | r :: regions, h => by
      simp only [List.map_cons, Yield.regionsVerdicts,
        List.map_append, allVerdict_append] at h ⊢
      refine Verdict.and_eq_of_decided_preserved ?_ ?_
        hdecided h
      · constructor
        · intro ha
          exact yieldRegionVerdicts_subst_of_decided env registry
            types (some parent) regionIndex .accept (by simp)
            r ha
        · intro hr
          exact yieldRegionVerdicts_subst_of_decided env registry
            types (some parent) regionIndex .reject (by simp)
            r hr
      · constructor
        · intro ha
          exact yieldRegionsVerdicts_subst_of_decided env registry
            types parent (regionIndex + 1) .accept (by simp)
            regions ha
        · intro hr
          exact yieldRegionsVerdicts_subst_of_decided env registry
            types parent (regionIndex + 1) .reject (by simp)
            regions hr
termination_by regions =>
  2 * (regions.flatMap Yield.regionUnits).length + 1
decreasing_by
  · simp only [List.flatMap_cons, List.length_append]
    omega
  · simp only [List.flatMap_cons, List.length_append]
    omega
  · simp only [List.flatMap_cons, List.length_append]
    have hpos : 0 < (Yield.regionUnits r).length := by
      rw [Yield.regionUnits_eq]; simp
    omega
  · simp only [List.flatMap_cons, List.length_append]
    have hpos : 0 < (Yield.regionUnits r).length := by
      rw [Yield.regionUnits_eq]; simp
    omega

end

/-- Yield typing preserves decided values under instantiation,
registry-relative as the judgment itself is. -/
theorem yieldGraphVerdict_instantiate_of_decided
    (env : BoundaryAssignment) (registry : List Yield.Edge)
    {d : Definition} {v : Verdict}
    (hdecided : v ≠ .unknown)
    (h : Yield.graphVerdict registry d.graph = v) :
    Yield.graphVerdict registry (d.instantiate env).graph =
      v := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  unfold Yield.graphVerdict at h ⊢
  unfold Definition.instantiate at ⊢
  dsimp only at h ⊢
  have htypes :
      (inputs.map (fun p =>
          (p.1, p.2.subst
            (Definition.restrictedAssignment
              ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ env))) ++
        Typing.regionTypedDefs
          (body.instantiateTerms
            (Definition.restrictedAssignment
              ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ env))) =
        (inputs ++ Typing.regionTypedDefs body).map
          (fun p => (p.1, p.2.subst
            (Definition.restrictedAssignment
              ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ env))) := by
    rw [Typing.regionTypedDefs_instantiateTerms, List.map_append]
  rw [htypes]
  exact yieldRegionVerdicts_subst_of_decided _
    registry _ none 0 v hdecided body h



/-! Trait-family identification, component by component. The
structured-operation component is split out
(`linalgObligation_decided_not_preserved`); every other component
of `WellFormed.traitObligations` is identified below. Structure-only
components recompute to themselves. Same-type, elementwise, and
token components preserve decided values under any assignment.
Shaped and destination-style components do not: substitution can
create a shaped encoding inside a known-scalar constructor's
parameters and turn a decided view undecided, so their
preservation is stated under ground carried types — the
hypothesis typing acceptance supplies — with the counterexample
named rather than the gap papered over. -/

/-- Carried types after instantiation: each present type
substituted, absence preserved. -/
def substCarried (env : BoundaryAssignment)
    (carried : List (Option Term)) : List (Option Term) :=
  carried.map (Option.map (Term.subst env))

theorem substCarried_append (env : BoundaryAssignment)
    (xs ys : List (Option Term)) :
    substCarried env (xs ++ ys) =
      substCarried env xs ++ substCarried env ys := by
  simp [substCarried]

theorem operandCarried_instantiateTerms (env : BoundaryAssignment)
    (types : List (ValueId × Term)) (op : Operation) :
    (op.instantiateTerms env).operands.map
        (Typing.typeOf?
          (types.map (fun p => (p.1, p.2.subst env)))) =
      substCarried env (op.operands.map (Typing.typeOf? types)) := by
  rw [Operation.operands_instantiateTerms]
  simp only [substCarried, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro v _
  exact Typing.typeOf?_map_subst env types v

theorem resultCarried_instantiateTerms (env : BoundaryAssignment)
    (op : Operation) :
    (op.instantiateTerms env).results.map
        (fun r => some r.2) =
      substCarried env (op.results.map (fun r => some r.2)) := by
  cases op
  simp [Operation.instantiateTerms, substCarried, List.map_map]

/-- Isolation recomputes to itself: captures are identities, and
instantiation changes terms, not identities. -/
theorem isolatedVerdict_instantiateTerms
    (env : BoundaryAssignment) (r : Region) :
    isolatedVerdict (r.instantiateTerms env) =
      isolatedVerdict r := by
  unfold isolatedVerdict regionCaptures
  rw [Graph.regionUses_instantiateTerms,
    Graph.regionDefs_instantiateTerms]

theorem singleBlockRegionVerdict_instantiateTerms
    (env : BoundaryAssignment) (noTerminator : Verdict)
    (r : Region) :
    WellFormed.singleBlockRegionVerdict noTerminator
        (r.instantiateTerms env) =
      WellFormed.singleBlockRegionVerdict noTerminator r := by
  obtain ⟨kind, blocks⟩ := r
  cases blocks with
  | nil =>
      simp [Region.instantiateTerms,
        WellFormed.singleBlockRegionVerdict]
  | cons b blocks =>
      cases blocks with
      | nil =>
          obtain ⟨id, args, ops⟩ := b
          simp [Region.instantiateTerms, Block.instantiateTerms,
            WellFormed.singleBlockRegionVerdict]
      | cons b' blocks =>
          simp [Region.instantiateTerms,
            WellFormed.singleBlockRegionVerdict]

theorem noRegionArgumentsVerdict_instantiateTerms
    (env : BoundaryAssignment) (r : Region) :
    WellFormed.noRegionArgumentsVerdict
        (r.instantiateTerms env) =
      WellFormed.noRegionArgumentsVerdict r := by
  obtain ⟨kind, blocks⟩ := r
  cases blocks with
  | nil =>
      simp [Region.instantiateTerms,
        WellFormed.noRegionArgumentsVerdict]
  | cons b blocks =>
      obtain ⟨id, args, ops⟩ := b
      simp [Region.instantiateTerms, Block.instantiateTerms,
        WellFormed.noRegionArgumentsVerdict]

/-- Placement obligations recompute to themselves: they read the
operation identity, the summary, and the ancestor chain, none of
which instantiation touches. -/
theorem placementObligations_instantiateTerms
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    WellFormed.placementObligations ctx ancestors
        (op.instantiateTerms env) =
      WellFormed.placementObligations ctx ancestors op := by
  unfold WellFormed.placementObligations
  rw [Operation.decl_instantiateTerms]

/-- Segment-size trait verdicts preserve decided values: a
decided verdict either is structural (missing or duplicated
attribute, names preserved) or reads a ground size term, which
substitution fixes. A non-ground size term is the undecided
case a witness may settle. -/
theorem segmentSizesVerdict_instantiateTerms_of_decided
    (env : BoundaryAssignment) (op : Operation)
    (name : String) (declared : Option Nat) (actual : Nat)
    {v : Verdict} (hdecided : v ≠ .unknown)
    (h : segmentSizesVerdict op.inherentAttrs name declared
        actual = v) :
    segmentSizesVerdict (op.instantiateTerms env).inherentAttrs
        name declared actual = v := by
  unfold segmentSizesVerdict at h ⊢
  rw [Operation.inherentAttrs_filter_instantiateTerms]
  cases hfilter : op.inherentAttrs.filter
      (fun p => p.1 = name) with
  | nil => simpa [hfilter] using h
  | cons p ps =>
      cases ps with
      | cons q qs => simpa [hfilter] using h
      | nil =>
          obtain ⟨n, term⟩ := p
          simp only [hfilter, List.map_cons, List.map_nil] at h ⊢
          by_cases hground : term.isGround = true
          · rw [Term.subst_ground env term hground]
            exact h
          · have hng : (!term.isGround) = true := by
              simp [hground]
            simp [hng] at h
            exact absurd h.symm hdecided

theorem substCarried_filterMap_id (env : BoundaryAssignment) :
    ∀ carried : List (Option Term),
      (substCarried env carried).filterMap id =
        (carried.filterMap id).map (Term.subst env)
  | [] => rfl
  | none :: cs => substCarried_filterMap_id env cs
  | some t :: cs => by
      have ih := substCarried_filterMap_id env cs
      simp only [substCarried, List.map_cons, Option.map_some,
        List.filterMap_cons, id_eq, Option.some.injEq] at ih ⊢
      rw [ih]

theorem substCarried_all_isSome (env : BoundaryAssignment) :
    ∀ carried : List (Option Term),
      (substCarried env carried).all Option.isSome =
        carried.all Option.isSome
  | [] => rfl
  | none :: cs => by
      simp only [substCarried, List.map_cons, Option.map_none,
        List.all_cons, Option.isSome_none, Bool.false_and]
  | some t :: cs => by
      have ih := substCarried_all_isSome env cs
      simp only [substCarried, List.map_cons, Option.map_some,
        List.all_cons, Option.isSome_some, Bool.true_and] at ih ⊢
      exact ih

/-- Same-type agreement over carried types preserves decided
values: identity acceptance survives substitution and a ground
mismatch is fixed on both sides. -/
theorem allSameTypesVerdict_substCarried_of_decided
    (env : BoundaryAssignment) (carried : List (Option Term))
    {v : Verdict} (hdecided : v ≠ .unknown)
    (h : WellFormed.allSameTypesVerdict carried = v) :
    WellFormed.allSameTypesVerdict (substCarried env carried) =
      v := by
  unfold WellFormed.allSameTypesVerdict at h ⊢
  rw [substCarried_filterMap_id, substCarried_all_isSome]
  apply verdict_eq_of_decided_preserved _ _ hdecided h
  · intro ha
    rw [Verdict.and_accept_iff] at ha ⊢
    refine ⟨ha.1, ?_⟩
    cases hpres : carried.filterMap id with
    | nil => simp
    | cons t rest =>
        rw [hpres] at ha
        simp only [List.map_cons]
        rw [allVerdict_accept_iff] at ha ⊢
        intro w hw
        obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
        have := ha.2 _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
        exact sameTypeVerdict_subst_of_decided env (by simp)
          this
  · intro hr
    rw [Verdict.and_reject_iff] at hr ⊢
    cases hr with
    | inl hr => exact Or.inl hr
    | inr hr =>
        refine Or.inr ?_
        cases hpres : carried.filterMap id with
        | nil =>
            rw [hpres] at hr
            exact absurd hr (by decide)
        | cons t rest =>
            rw [hpres] at hr
            simp only [List.map_cons]
            rw [allVerdict_reject_iff] at hr ⊢
            obtain ⟨u, hu, hwr⟩ := List.mem_map.mp hr
            exact List.mem_map.mpr
              ⟨u.subst env, List.mem_map.mpr ⟨u, hu, rfl⟩,
               sameTypeVerdict_subst_of_decided env (by simp)
                 hwr⟩


theorem isDimTerm_isGround {t : Term}
    (h : Shaped.isDimTerm t = true) : t.isGround = true := by
  cases t with
  | ctor sort id params =>
      obtain ⟨dialect, name⟩ := id
      cases sort <;> cases params with
      | nil => simp [Shaped.isDimTerm, Term.isGround] at h ⊢
      | cons p ps =>
          cases ps with
          | nil =>
              cases p with
              | int n =>
                  simp [Shaped.isDimTerm, Term.isGround] at h ⊢
              | ctor s i ps =>
                  simp [Shaped.isDimTerm] at h
              | var v => simp [Shaped.isDimTerm] at h
              | str s => simp [Shaped.isDimTerm] at h
          | cons q qs => simp [Shaped.isDimTerm] at h
  | var v => simp [Shaped.isDimTerm] at h
  | int n => simp [Term.isGround]
  | str s => simp [Shaped.isDimTerm] at h

theorem dims_map_subst_of_all_isDimTerm
    (env : BoundaryAssignment) {dims : List Term}
    (h : dims.all Shaped.isDimTerm = true) :
    dims.map (Term.subst env) = dims := by
  induction dims with
  | nil => rfl
  | cons d dims ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [Term.subst_ground env d
        (isDimTerm_isGround h.1), ih h.2]

/-- Elementwise classification is decided-stable: a mappable or
non-mappable class recomputes to itself, and only an unknown
class may be decided by a witness. Mappable dimensions are
dimension terms, hence ground; a non-mappable shape-pattern type
keeps its pattern and name; a ground type is fixed. -/
theorem elementwiseClassify_subst (env : BoundaryAssignment)
    (t : Option Term) :
    Elementwise.classify (t.map (Term.subst env)) =
        Elementwise.classify t ∨
      Elementwise.classify t = .unknown := by
  cases t with
  | none => exact Or.inr rfl
  | some t =>
      by_cases hground : t.isGround = true
      · exact Or.inl (by
          simp [Term.subst_ground env t hground])
      · cases t with
        | ctor sort id params =>
            obtain ⟨dialect, name⟩ := id
            cases sort with
            | type =>
                cases params with
                | nil =>
                    exact Or.inr (by
                      simp [Elementwise.classify, hground])
                | cons p ps =>
                    cases ps with
                    | nil =>
                        exact Or.inr (by
                          simp [Elementwise.classify, hground])
                    | cons q qs =>
                        cases p with
                        | ctor s i dims =>
                            obtain ⟨d2, n2⟩ := i
                            by_cases hpat :
                                dialect = "builtin" ∧ s = .type ∧
                                  d2 = "builtin" ∧ n2 = "shape"
                            · obtain ⟨rfl, rfl, rfl, rfl⟩ := hpat
                              by_cases hname :
                                  name = "tensor" ∨ name = "vector"
                              · by_cases hdims :
                                    dims.all Shaped.isDimTerm =
                                      true
                                · exact Or.inl (by
                                    simp [Elementwise.classify,
                                      Term.subst, hname, hdims,
                                      dims_map_subst_of_all_isDimTerm
                                        env hdims])
                                · exact Or.inr (by
                                    simp [Elementwise.classify,
                                      hname, hdims])
                              · exact Or.inl (by
                                  simp [Elementwise.classify,
                                    Term.subst, hname])
                            · exact Or.inr (by
                                rw [Elementwise.classify.eq_3]
                                · simp [hground]
                                · intro name' dims' head' tail'
                                    heq
                                  apply hpat
                                  simp only [Term.ctor.injEq,
                                    CtorId.mk.injEq,
                                    List.cons.injEq] at heq
                                  obtain ⟨-, ⟨rfl, -⟩,
                                    ⟨⟨rfl, ⟨rfl, rfl⟩, -⟩,
                                     -⟩⟩ := heq
                                  exact ⟨rfl, rfl, rfl, rfl⟩)
                        | var v =>
                            exact Or.inr (by
                              simp [Elementwise.classify, hground])
                        | int n =>
                            exact Or.inr (by
                              simp [Elementwise.classify, hground])
                        | str s =>
                            exact Or.inr (by
                              simp [Elementwise.classify, hground])
            | attr =>
                exact Or.inr (by
                  simp [Elementwise.classify, hground])
            | prop =>
                exact Or.inr (by
                  simp [Elementwise.classify, hground])
            | affine =>
                exact Or.inr (by
                  simp [Elementwise.classify, hground])
            | symbolRef =>
                exact Or.inr (by
                  simp [Elementwise.classify, hground])
        | var v =>
            exact Or.inr (by simp [Elementwise.classify, hground])
        | int n =>
            exact Or.inr (by simp [Elementwise.classify, hground])
        | str s =>
            exact Or.inr (by simp [Elementwise.classify, hground])

/-- Elementwise verdict over class lists, unfolded from
`Elementwise.verdict` so class-list transfer can be stated. -/
def elementwiseClassVerdict
    (operandClasses resultClasses : List Elementwise.Class) :
    Verdict :=
  let isMappable : Elementwise.Class → Bool
    | .mappable _ _ _ => true
    | _ => false
  let isNonMappable : Elementwise.Class → Bool
    | .nonMappable => true
    | _ => false
  let isUnknown : Elementwise.Class → Bool
    | .unknown => true
    | _ => false
  let operandMappable := operandClasses.any isMappable
  let resultMappable := resultClasses.any isMappable
  let definiteReject :=
    (resultMappable && operandClasses.all isNonMappable) ||
    (operandMappable && resultClasses.all isNonMappable) ||
    (operandMappable && resultClasses.any isNonMappable) ||
    ((Elementwise.pairs (operandClasses ++ resultClasses)).any
      (fun p => Elementwise.pairVerdict p.1 p.2 = .reject))
  if definiteReject then .reject
  else if operandClasses.any isUnknown ||
      resultClasses.any isUnknown then .unknown
  else .accept

theorem elementwiseVerdict_eq_classVerdict
    (operands results : List (Option Term)) :
    Elementwise.verdict operands results =
      elementwiseClassVerdict
        (operands.map Elementwise.classify)
        (results.map Elementwise.classify) :=
  rfl

/-- Decided classes recompute to themselves; only an unknown
class may change. -/
def classStable (a a' : Elementwise.Class) : Prop :=
  a' = a ∨ a = .unknown

theorem forall₂_classStable_substCarried
    (env : BoundaryAssignment) :
    ∀ carried : List (Option Term),
      List.Forall₂ classStable
        (carried.map Elementwise.classify)
        ((substCarried env carried).map Elementwise.classify)
  | [] => .nil
  | t :: ts =>
      .cons (by
        cases elementwiseClassify_subst env t with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr h)
        (forall₂_classStable_substCarried env ts)

theorem forall₂_classStable_append
    {A A' B B' : List Elementwise.Class}
    (hA : List.Forall₂ classStable A A')
    (hB : List.Forall₂ classStable B B') :
    List.Forall₂ classStable (A ++ B) (A' ++ B') := by
  induction hA with
  | nil => exact hB
  | cons hhead _ ih => exact .cons hhead ih

theorem classStable_any_mappable
    {A A' : List Elementwise.Class}
    (h : List.Forall₂ classStable A A')
    (hany : A.any (fun c => match c with
        | .mappable _ _ _ => true | _ => false) = true) :
    A'.any (fun c => match c with
        | .mappable _ _ _ => true | _ => false) = true := by
  induction h with
  | nil => simp at hany
  | cons hhead _ ih =>
      simp only [List.any_cons, Bool.or_eq_true] at hany ⊢
      cases hhead with
      | inl heq =>
          rw [heq]
          cases hany with
          | inl h1 => exact Or.inl h1
          | inr h1 => exact Or.inr (ih h1)
      | inr hunk =>
          rw [hunk] at hany
          simp only [Bool.false_eq_true, false_or] at hany
          exact Or.inr (ih hany)

theorem classStable_any_nonMappable
    {A A' : List Elementwise.Class}
    (h : List.Forall₂ classStable A A')
    (hany : A.any (fun c => match c with
        | .nonMappable => true | _ => false) = true) :
    A'.any (fun c => match c with
        | .nonMappable => true | _ => false) = true := by
  induction h with
  | nil => simp at hany
  | cons hhead _ ih =>
      simp only [List.any_cons, Bool.or_eq_true] at hany ⊢
      cases hhead with
      | inl heq =>
          rw [heq]
          cases hany with
          | inl h1 => exact Or.inl h1
          | inr h1 => exact Or.inr (ih h1)
      | inr hunk =>
          rw [hunk] at hany
          simp only [Bool.false_eq_true, false_or] at hany
          exact Or.inr (ih hany)

theorem classStable_all_nonMappable
    {A A' : List Elementwise.Class}
    (h : List.Forall₂ classStable A A')
    (hall : A.all (fun c => match c with
        | .nonMappable => true | _ => false) = true) :
    A'.all (fun c => match c with
        | .nonMappable => true | _ => false) = true := by
  induction h with
  | nil => rfl
  | cons hhead _ ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall ⊢
      cases hhead with
      | inl heq => rw [heq]; exact ⟨hall.1, ih hall.2⟩
      | inr hunk =>
          rw [hunk] at hall
          simp at hall

theorem classStable_mem_corresponding
    {A A' : List Elementwise.Class} {a : Elementwise.Class}
    (h : List.Forall₂ classStable A A') (hmem : a ∈ A) :
    ∃ a' ∈ A', a' = a ∨ a = .unknown := by
  induction h with
  | nil => simp at hmem
  | cons hhead _ ih =>
      cases hmem with
      | head => exact ⟨_, by simp, hhead⟩
      | tail _ hmem =>
          obtain ⟨a', ha', hrel⟩ := ih hmem
          exact ⟨a', List.mem_cons_of_mem _ ha', hrel⟩

theorem pairVerdict_reject_mappable
    {a b : Elementwise.Class}
    (h : Elementwise.pairVerdict a b = .reject) :
    (∃ base dims scalable, a = .mappable base dims scalable) ∧
    (∃ base dims scalable, b = .mappable base dims scalable) := by
  cases a with
  | mappable base dims scalable =>
      cases b with
      | mappable base' dims' scalable' =>
          exact ⟨⟨base, dims, scalable, rfl⟩,
            ⟨base', dims', scalable', rfl⟩⟩
      | nonMappable => simp [Elementwise.pairVerdict] at h
      | unknown => simp [Elementwise.pairVerdict] at h
  | nonMappable => simp [Elementwise.pairVerdict] at h
  | unknown => simp [Elementwise.pairVerdict] at h

theorem classStable_pairs_reject
    {A A' : List Elementwise.Class}
    (h : List.Forall₂ classStable A A')
    (hany : (Elementwise.pairs A).any
        (fun p => Elementwise.pairVerdict p.1 p.2 = .reject) =
      true) :
    (Elementwise.pairs A').any
        (fun p => Elementwise.pairVerdict p.1 p.2 = .reject) =
      true := by
  induction h with
  | nil => simp [Elementwise.pairs] at hany
  | cons hhead htail ih =>
      rename_i a a' A A'
      simp only [Elementwise.pairs, List.any_append,
        List.any_map, Bool.or_eq_true] at hany ⊢
      cases hany with
      | inl hany =>
          obtain ⟨b, hb, hreject⟩ :=
            List.any_eq_true.mp hany
          simp only [Function.comp_def, decide_eq_true_eq]
            at hreject
          obtain ⟨ha, hbmap⟩ :=
            pairVerdict_reject_mappable hreject
          have ha' : a' = a := by
            cases hhead with
            | inl heq => exact heq
            | inr hunk =>
                obtain ⟨base, dims, scalable, rfl⟩ := ha
                simp at hunk
          obtain ⟨b', hb', hrel⟩ :=
            classStable_mem_corresponding htail hb
          have hb'eq : b' = b := by
            cases hrel with
            | inl heq => exact heq
            | inr hunk =>
                obtain ⟨base, dims, scalable, rfl⟩ := hbmap
                simp at hunk
          exact Or.inl (List.any_eq_true.mpr
            ⟨b', hb', by
              simp only [Function.comp_def, decide_eq_true_eq,
                ha', hb'eq]
              exact hreject⟩)
      | inr hany => exact Or.inr (ih hany)

theorem classStable_eq_of_no_unknown
    {A A' : List Elementwise.Class}
    (h : List.Forall₂ classStable A A')
    (hno : A.any (fun c => match c with
        | .unknown => true | _ => false) = false) :
    A' = A := by
  induction h with
  | nil => rfl
  | @cons a a' A A' hhead _ ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hno
      have ha : a' = a := by
        cases hhead with
        | inl heq => exact heq
        | inr hunk =>
            rw [hunk] at hno
            simp at hno
      simp [ha, ih hno.2]

/-- Elementwise verdicts preserve decided values. Acceptance
has no unknown class, so every class recomputes to itself and
the definite-reject conditions stay false. Rejection is a
definite condition over mappable and non-mappable classes,
which recompute to themselves; an unknown class becoming
decided cannot repair it. -/
theorem elementwiseClassVerdict_of_decided
    {A A' B B' : List Elementwise.Class}
    (hA : List.Forall₂ classStable A A')
    (hB : List.Forall₂ classStable B B')
    {v : Verdict} (hdecided : v ≠ .unknown)
    (h : elementwiseClassVerdict A B = v) :
    elementwiseClassVerdict A' B' = v := by
  have h' :
      (if ((B.any (fun c => match c with
              | .mappable _ _ _ => true | _ => false)) &&
            A.all (fun c => match c with
              | .nonMappable => true | _ => false)) ||
          ((A.any (fun c => match c with
              | .mappable _ _ _ => true | _ => false)) &&
            B.all (fun c => match c with
              | .nonMappable => true | _ => false)) ||
          ((A.any (fun c => match c with
              | .mappable _ _ _ => true | _ => false)) &&
            B.any (fun c => match c with
              | .nonMappable => true | _ => false)) ||
          ((Elementwise.pairs (A ++ B)).any
            (fun p => Elementwise.pairVerdict p.1 p.2 =
              .reject)) = true then .reject
       else if (A.any (fun c => match c with
              | .unknown => true | _ => false) ||
            B.any (fun c => match c with
              | .unknown => true | _ => false)) = true
          then .unknown else .accept) = v := h
  show (if ((B'.any (fun c => match c with
              | .mappable _ _ _ => true | _ => false)) &&
            A'.all (fun c => match c with
              | .nonMappable => true | _ => false)) ||
          ((A'.any (fun c => match c with
              | .mappable _ _ _ => true | _ => false)) &&
            B'.all (fun c => match c with
              | .nonMappable => true | _ => false)) ||
          ((A'.any (fun c => match c with
              | .mappable _ _ _ => true | _ => false)) &&
            B'.any (fun c => match c with
              | .nonMappable => true | _ => false)) ||
          ((Elementwise.pairs (A' ++ B')).any
            (fun p => Elementwise.pairVerdict p.1 p.2 =
              .reject)) = true then .reject
       else if (A'.any (fun c => match c with
              | .unknown => true | _ => false) ||
            B'.any (fun c => match c with
              | .unknown => true | _ => false)) = true
          then .unknown else .accept) = v
  by_cases hreject :
      ((B.any (fun c => match c with
          | .mappable _ _ _ => true | _ => false)) &&
        A.all (fun c => match c with
          | .nonMappable => true | _ => false)) ||
      ((A.any (fun c => match c with
          | .mappable _ _ _ => true | _ => false)) &&
        B.all (fun c => match c with
          | .nonMappable => true | _ => false)) ||
      ((A.any (fun c => match c with
          | .mappable _ _ _ => true | _ => false)) &&
        B.any (fun c => match c with
          | .nonMappable => true | _ => false)) ||
      ((Elementwise.pairs (A ++ B)).any
        (fun p => Elementwise.pairVerdict p.1 p.2 =
          .reject)) = true
  · have hreject' :
        ((B'.any (fun c => match c with
            | .mappable _ _ _ => true | _ => false)) &&
          A'.all (fun c => match c with
            | .nonMappable => true | _ => false)) ||
        ((A'.any (fun c => match c with
            | .mappable _ _ _ => true | _ => false)) &&
          B'.all (fun c => match c with
            | .nonMappable => true | _ => false)) ||
        ((A'.any (fun c => match c with
            | .mappable _ _ _ => true | _ => false)) &&
          B'.any (fun c => match c with
            | .nonMappable => true | _ => false)) ||
        ((Elementwise.pairs (A' ++ B')).any
          (fun p => Elementwise.pairVerdict p.1 p.2 =
            .reject)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hreject ⊢
      cases hreject with
      | inl h1 =>
          cases h1 with
          | inl h1 =>
              cases h1 with
              | inl h1 =>
                  exact Or.inl (Or.inl (Or.inl
                    ⟨classStable_any_mappable hB h1.1,
                     classStable_all_nonMappable hA h1.2⟩))
              | inr h1 =>
                  exact Or.inl (Or.inl (Or.inr
                    ⟨classStable_any_mappable hA h1.1,
                     classStable_all_nonMappable hB h1.2⟩))
          | inr h1 =>
              exact Or.inl (Or.inr
                ⟨classStable_any_mappable hA h1.1,
                 classStable_any_nonMappable hB h1.2⟩)
      | inr h1 =>
          exact Or.inr (classStable_pairs_reject
            (forall₂_classStable_append hA hB) h1)
    rw [if_pos hreject] at h'
    rw [if_pos hreject']
    exact h'
  · have hrejectf : ¬ _ = true := hreject
    simp only [Bool.not_eq_true] at hrejectf
    by_cases hunknown :
        (A.any (fun c => match c with
            | .unknown => true | _ => false) ||
        B.any (fun c => match c with
            | .unknown => true | _ => false)) = true
    · rw [if_neg hreject, if_pos hunknown] at h'
      exact absurd h'.symm hdecided
    · have hnoA : A.any (fun c => match c with
            | .unknown => true | _ => false) = false := by
        cases ha : A.any (fun c => match c with
            | .unknown => true | _ => false) with
        | false => rfl
        | true =>
            exact absurd (by simp [ha] : _ = true) hunknown
      have hnoB : B.any (fun c => match c with
            | .unknown => true | _ => false) = false := by
        cases hb : B.any (fun c => match c with
            | .unknown => true | _ => false) with
        | false => rfl
        | true =>
            exact absurd (by simp [hb] : _ = true) hunknown
      rw [classStable_eq_of_no_unknown hA hnoA,
        classStable_eq_of_no_unknown hB hnoB]
      rw [if_neg hreject] at h'
      have hunknownf :
          ¬ (A.any (fun c => match c with
                | .unknown => true | _ => false) ||
              B.any (fun c => match c with
                | .unknown => true | _ => false)) = true :=
        hunknown
      rw [if_neg hreject]
      rw [if_neg hunknownf] at h' ⊢
      exact h'

theorem elementwiseVerdict_substCarried_of_decided
    (env : BoundaryAssignment)
    (operands results : List (Option Term))
    {v : Verdict} (hdecided : v ≠ .unknown)
    (h : Elementwise.verdict operands results = v) :
    Elementwise.verdict (substCarried env operands)
        (substCarried env results) = v := by
  rw [elementwiseVerdict_eq_classVerdict] at h
  rw [elementwiseVerdict_eq_classVerdict]
  exact elementwiseClassVerdict_of_decided
    (forall₂_classStable_substCarried env operands)
    (forall₂_classStable_substCarried env results)
    hdecided h


/-- Token identity preserves decided values: identity acceptance
survives substitution, and a ground non-token type is fixed. -/
theorem isTokenVerdict_subst_of_decided
    (env : BoundaryAssignment) (t : Term)
    {v : Verdict} (hdecided : v ≠ .unknown)
    (h : isTokenVerdict t = v) :
    isTokenVerdict (t.subst env) = v := by
  unfold isTokenVerdict at h ⊢
  apply verdict_eq_of_decided_preserved _ _ hdecided h
  · intro ha
    by_cases hbeq : t.beq tokenType = true
    · have htoken : tokenType.subst env = tokenType := by
        apply Term.subst_ground
        simp [tokenType, Term.isGround]
      have := Term.beq_subst env hbeq
      rw [htoken] at this
      simp [this]
    · cases hground : t.isGround <;> simp [hbeq, hground] at ha
  · intro hr
    by_cases hbeq : t.beq tokenType = true
    · simp [hbeq] at hr
    · by_cases hground : t.isGround = true
      · rw [Term.subst_ground env t hground]
        simp [hbeq, hground]
      · simp [hbeq, hground] at hr

/-- Token presence preserves decided values over carried types:
a definite token stays definite, and definite absence is
componentwise ground. -/
theorem tokenPresenceVerdict_substCarried_of_decided
    (env : BoundaryAssignment) :
    ∀ (ts : List (Option Term)) {v : Verdict},
      v ≠ .unknown → tokenPresenceVerdict ts = v →
      tokenPresenceVerdict (substCarried env ts) = v
  | [], v, _, h => h
  | none :: ts, v, hdecided, h => by
      simp only [substCarried, List.map_cons, Option.map_none,
        tokenPresenceVerdict] at h ⊢
      cases htail : tokenPresenceVerdict ts with
      | accept =>
          have := tokenPresenceVerdict_substCarried_of_decided
            env ts (by simp) htail
          simp only [substCarried] at this
          rw [this]
          simp [htail] at h
          exact h
      | reject =>
          simp [htail] at h
          exact absurd h.symm hdecided
      | unknown =>
          simp [htail] at h
          exact absurd h.symm hdecided
  | some t :: ts, v, hdecided, h => by
      simp only [substCarried, List.map_cons, Option.map_some,
        tokenPresenceVerdict] at h ⊢
      apply verdict_eq_of_decided_preserved _ _ hdecided h
      · intro ha
        cases hhead : isTokenVerdict t with
        | accept =>
            rw [isTokenVerdict_subst_of_decided env t
              (by simp) hhead]
        | reject =>
            cases htail : tokenPresenceVerdict ts with
            | accept =>
                have htail' :=
                  tokenPresenceVerdict_substCarried_of_decided
                    env ts (by simp) htail
                simp only [substCarried] at htail'
                rw [htail']
                cases isTokenVerdict (t.subst env) <;> rfl
            | reject => simp [hhead, htail] at ha
            | unknown => simp [hhead, htail] at ha
        | unknown =>
            cases htail : tokenPresenceVerdict ts with
            | accept =>
                have htail' :=
                  tokenPresenceVerdict_substCarried_of_decided
                    env ts (by simp) htail
                simp only [substCarried] at htail'
                rw [htail']
                cases isTokenVerdict (t.subst env) <;> rfl
            | reject => simp [hhead, htail] at ha
            | unknown => simp [hhead, htail] at ha
      · intro hr
        cases hhead : isTokenVerdict t with
        | accept => simp [hhead] at hr
        | reject =>
            cases htail : tokenPresenceVerdict ts with
            | accept => simp [hhead, htail] at hr
            | reject =>
                rw [isTokenVerdict_subst_of_decided env t
                  (by simp) hhead]
                have htail' :=
                  tokenPresenceVerdict_substCarried_of_decided
                    env ts (by simp) htail
                simp only [substCarried] at htail'
                rw [htail']
            | unknown => simp [hhead, htail] at hr
        | unknown =>
            cases htail : tokenPresenceVerdict ts with
            | accept => simp [hhead, htail] at hr
            | reject => simp [hhead, htail] at hr
            | unknown => simp [hhead, htail] at hr

theorem tokenPresence_accept_reject_preserved
    (env : BoundaryAssignment) (ts : List (Option Term)) :
    (tokenPresenceVerdict ts = .accept →
      tokenPresenceVerdict (substCarried env ts) = .accept) ∧
    (tokenPresenceVerdict ts = .reject →
      tokenPresenceVerdict (substCarried env ts) = .reject) :=
  ⟨fun h => tokenPresenceVerdict_substCarried_of_decided
      env ts (by simp) h,
   fun h => tokenPresenceVerdict_substCarried_of_decided
      env ts (by simp) h⟩

theorem entryArgs_instantiateTerms (env : BoundaryAssignment)
    (op : Operation) :
    (op.instantiateTerms env).regions.flatMap (fun r =>
        match r.blocks with
        | [] => []
        | entry :: _ => entry.args.map (fun p => some p.2)) =
      substCarried env (op.regions.flatMap (fun r =>
        match r.blocks with
        | [] => []
        | entry :: _ => entry.args.map (fun p => some p.2))) := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  simp only [Operation.instantiateTerms, substCarried,
    List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  obtain ⟨kind, blocks⟩ := r
  cases blocks with
  | nil => simp [Region.instantiateTerms]
  | cons entry rest =>
      obtain ⟨id, args, ops⟩ := entry
      simp [Region.instantiateTerms, Block.instantiateTerms,
        List.map_map]

theorem nonEntryArgs_instantiateTerms (env : BoundaryAssignment)
    (op : Operation) :
    (op.instantiateTerms env).regions.flatMap (fun r =>
        match r.blocks with
        | [] => []
        | _ :: rest =>
            rest.flatMap (fun b =>
              b.args.map (fun p => some p.2))) =
      substCarried env (op.regions.flatMap (fun r =>
        match r.blocks with
        | [] => []
        | _ :: rest =>
            rest.flatMap (fun b =>
              b.args.map (fun p => some p.2)))) := by
  obtain ⟨decl, operands, results, properties, inherentAttrs,
    discardableAttrs, successors, regions⟩ := op
  simp only [Operation.instantiateTerms, substCarried,
    List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  obtain ⟨kind, blocks⟩ := r
  cases blocks with
  | nil => simp [Region.instantiateTerms]
  | cons entry rest =>
      simp only [Region.instantiateTerms, List.map_cons]
      have key : ∀ rest : List Block,
          (rest.map (Block.instantiateTerms env)).flatMap
              (fun b => b.args.map (fun p => some p.2)) =
            (rest.flatMap (fun b =>
              b.args.map (fun p => some p.2))).map
              (Option.map (Term.subst env)) := by
        intro rest
        induction rest with
        | nil => rfl
        | cons b rest ih =>
            obtain ⟨id, args, ops⟩ := b
            simp only [List.map_cons, List.flatMap_cons,
              Block.instantiateTerms, List.map_append, ih]
            simp [List.map_map]
      exact key rest

theorem successorCarried_instantiateTerms
    (env : BoundaryAssignment)
    (types : List (ValueId × Term)) (op : Operation) :
    (op.instantiateTerms env).successors.flatMap (fun s =>
        s.2.map (Typing.typeOf?
          (types.map (fun p => (p.1, p.2.subst env))))) =
      substCarried env (op.successors.flatMap (fun s =>
        s.2.map (Typing.typeOf? types))) := by
  rw [Operation.successors_instantiateTerms]
  simp only [substCarried, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro s _
  apply List.map_congr_left
  intro v _
  exact Typing.typeOf?_map_subst env types v

/-- Token discipline preserves decided values: each component
is a Kleene implication or negation over token presence, whose
decided values are preserved, with trait verdicts read from the
unchanged declaration identity. -/
theorem opTokenVerdict_instantiateTerms_of_decided
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    (types : List (ValueId × Term)) (op : Operation)
    {v : Verdict} (hdecided : v ≠ .unknown)
    (h : opTokenVerdict ctx types op = v) :
    opTokenVerdict ctx
        (types.map (fun p => (p.1, p.2.subst env)))
        (op.instantiateTerms env) = v := by
  have h' : allVerdict
      [Verdict.implies
          (tokenPresenceVerdict
            (op.results.map (fun p => some p.2) ++
              op.regions.flatMap (fun r =>
                match r.blocks with
                | [] => []
                | entry :: _ =>
                    entry.args.map (fun p => some p.2))))
          (ctx.traitVerdict op.decl tokenProducerTraitId),
        Verdict.implies
          (tokenPresenceVerdict
            (op.operands.map (Typing.typeOf? types)))
          (ctx.traitVerdict op.decl tokenConsumerTraitId),
        Verdict.not (tokenPresenceVerdict
          (op.successors.flatMap (fun s =>
            s.2.map (Typing.typeOf? types)))),
        Verdict.not (tokenPresenceVerdict
          (op.regions.flatMap (fun r =>
            match r.blocks with
            | [] => []
            | _ :: rest =>
                rest.flatMap (fun b =>
                  b.args.map (fun p => some p.2)))))] = v := h
  show allVerdict
      [Verdict.implies
          (tokenPresenceVerdict
            ((op.instantiateTerms env).results.map
                (fun p => some p.2) ++
              (op.instantiateTerms env).regions.flatMap
                (fun r =>
                  match r.blocks with
                  | [] => []
                  | entry :: _ =>
                      entry.args.map (fun p => some p.2))))
          (ctx.traitVerdict (op.instantiateTerms env).decl
            tokenProducerTraitId),
        Verdict.implies
          (tokenPresenceVerdict
            ((op.instantiateTerms env).operands.map
              (Typing.typeOf?
                (types.map (fun p => (p.1, p.2.subst env))))))
          (ctx.traitVerdict (op.instantiateTerms env).decl
            tokenConsumerTraitId),
        Verdict.not (tokenPresenceVerdict
          ((op.instantiateTerms env).successors.flatMap
            (fun s => s.2.map (Typing.typeOf?
              (types.map (fun p => (p.1, p.2.subst env))))))),
        Verdict.not (tokenPresenceVerdict
          ((op.instantiateTerms env).regions.flatMap (fun r =>
            match r.blocks with
            | [] => []
            | _ :: rest =>
                rest.flatMap (fun b =>
                  b.args.map (fun p => some p.2)))))] = v
  rw [Operation.decl_instantiateTerms,
    entryArgs_instantiateTerms, nonEntryArgs_instantiateTerms,
    successorCarried_instantiateTerms,
    operandCarried_instantiateTerms,
    resultCarried_instantiateTerms,
    ← substCarried_append]
  have hpres := allVerdict_eq_of_decided_preserved
    (xs := [Verdict.implies
        (tokenPresenceVerdict
          (op.results.map (fun p => some p.2) ++
            op.regions.flatMap (fun r =>
              match r.blocks with
              | [] => []
              | entry :: _ =>
                  entry.args.map (fun p => some p.2))))
        (ctx.traitVerdict op.decl tokenProducerTraitId),
      Verdict.implies
        (tokenPresenceVerdict
          (op.operands.map (Typing.typeOf? types)))
        (ctx.traitVerdict op.decl tokenConsumerTraitId),
      Verdict.not (tokenPresenceVerdict
        (op.successors.flatMap (fun s =>
          s.2.map (Typing.typeOf? types)))),
      Verdict.not (tokenPresenceVerdict
        (op.regions.flatMap (fun r =>
          match r.blocks with
          | [] => []
          | _ :: rest =>
              rest.flatMap (fun b =>
                b.args.map (fun p => some p.2)))))])
    (ys := [Verdict.implies
        (tokenPresenceVerdict (substCarried env
          (op.results.map (fun p => some p.2) ++
            op.regions.flatMap (fun r =>
              match r.blocks with
              | [] => []
              | entry :: _ =>
                  entry.args.map (fun p => some p.2)))))
        (ctx.traitVerdict op.decl tokenProducerTraitId),
      Verdict.implies
        (tokenPresenceVerdict (substCarried env
          (op.operands.map (Typing.typeOf? types))))
        (ctx.traitVerdict op.decl tokenConsumerTraitId),
      Verdict.not (tokenPresenceVerdict (substCarried env
        (op.successors.flatMap (fun s =>
          s.2.map (Typing.typeOf? types))))),
      Verdict.not (tokenPresenceVerdict (substCarried env
        (op.regions.flatMap (fun r =>
          match r.blocks with
          | [] => []
          | _ :: rest =>
              rest.flatMap (fun b =>
                b.args.map (fun p => some p.2))))))])
    rfl (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      have himplies : ∀ (ts : List (Option Term))
          (w : Verdict),
          (Verdict.implies (tokenPresenceVerdict ts) w =
              .accept →
            Verdict.implies
              (tokenPresenceVerdict (substCarried env ts)) w =
              .accept) ∧
          (Verdict.implies (tokenPresenceVerdict ts) w =
              .reject →
            Verdict.implies
              (tokenPresenceVerdict (substCarried env ts)) w =
              .reject) := by
        intro ts w
        constructor <;> intro hw
        · cases hts : tokenPresenceVerdict ts with
          | accept =>
              rw [hts] at hw
              rw [(tokenPresence_accept_reject_preserved
                env ts).1 hts]
              exact hw
          | reject =>
              rw [hts] at hw
              rw [(tokenPresence_accept_reject_preserved
                env ts).2 hts]
              exact hw
          | unknown =>
              cases w with
              | accept =>
                  cases tokenPresenceVerdict
                      (substCarried env ts) <;> rfl
              | reject =>
                  simp [Verdict.implies, Verdict.or,
                    Verdict.not, hts] at hw
              | unknown =>
                  simp [Verdict.implies, Verdict.or,
                    Verdict.not, hts] at hw
        · cases hts : tokenPresenceVerdict ts with
          | accept =>
              rw [hts] at hw
              rw [(tokenPresence_accept_reject_preserved
                env ts).1 hts]
              exact hw
          | reject =>
              rw [hts] at hw
              rw [(tokenPresence_accept_reject_preserved
                env ts).2 hts]
              exact hw
          | unknown =>
              cases w <;>
                simp [Verdict.implies, Verdict.or,
                  Verdict.not, hts] at hw
      have hnot : ∀ ts : List (Option Term),
          (Verdict.not (tokenPresenceVerdict ts) = .accept →
            Verdict.not
              (tokenPresenceVerdict (substCarried env ts)) =
              .accept) ∧
          (Verdict.not (tokenPresenceVerdict ts) = .reject →
            Verdict.not
              (tokenPresenceVerdict (substCarried env ts)) =
              .reject) := by
        intro ts
        constructor <;> intro hw <;>
          cases hts : tokenPresenceVerdict ts <;>
          simp [Verdict.not, hts] at hw ⊢
        · rw [(tokenPresence_accept_reject_preserved
            env ts).2 hts]
        · rw [(tokenPresence_accept_reject_preserved
            env ts).1 hts]
      cases hp with
      | inl hp => cases hp; exact himplies _ _
      | inr hp =>
      cases hp with
      | inl hp => cases hp; exact himplies _ _
      | inr hp =>
      cases hp with
      | inl hp => cases hp; exact hnot _
      | inr hp => cases hp; exact hnot _)
    (by rw [h']; exact hdecided)
  rw [hpres, h']


/-- Ground carried types are fixed by instantiation. This is
the hypothesis typing acceptance supplies for the shaped,
all-match, and destination-style components below. -/
theorem substCarried_eq_of_ground (env : BoundaryAssignment) :
    ∀ {carried : List (Option Term)},
      (∀ t ∈ carried, ∀ term, t = some term →
        term.isGround = true) →
      substCarried env carried = carried
  | [], _ => rfl
  | none :: cs, h => by
      simp only [substCarried, List.map_cons, Option.map_none]
      congr 1
      exact substCarried_eq_of_ground env
        (fun t ht => h t (List.mem_cons_of_mem _ ht))
  | some t :: cs, h => by
      have ht : t.isGround = true :=
        h (some t) (by simp) t rfl
      simp only [substCarried, List.map_cons, Option.map_some,
        Term.subst_ground env t ht]
      congr 1
      exact substCarried_eq_of_ground env
        (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem map_pair_subst_eq_of_ground {α : Type}
    (env : BoundaryAssignment) {ps : List (α × Term)}
    (h : ∀ p ∈ ps, p.2.isGround = true) :
    ps.map (fun p => (p.1, p.2.subst env)) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, t⟩ := p
      simp [Term.subst_ground env t
        (h (a, t) (by simp)),
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem typeOf?_ground_of_ground_types
    {types : List (ValueId × Term)} {v : ValueId} {t : Term}
    (h : ∀ p ∈ types, p.2.isGround = true)
    (htype : Typing.typeOf? types v = some t) :
    t.isGround = true := by
  unfold Typing.typeOf? at htype
  induction types with
  | nil => simp at htype
  | cons p types ih =>
      obtain ⟨w, u⟩ := p
      simp only [List.find?_cons] at htype
      by_cases hw : (w == v) = true
      · simp [hw] at htype
        rw [← htype]
        exact h (w, u) (by simp)
      · have hw' : (w == v) = false := by
          cases hh : (w == v) with
          | false => rfl
          | true => exact absurd hh hw
        simp only [hw', Bool.false_eq_true, if_false] at htype
        exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
          htype

/-- Shaped agreement over ground carried types recomputes to
itself, for every pair judgment the trait family uses. -/
theorem shapedAllVerdictOf_substCarried_of_ground
    (env : BoundaryAssignment)
    (pair : Term → Term → Verdict)
    (carried : List (Option Term))
    (h : ∀ t ∈ carried, ∀ term, t = some term →
      term.isGround = true) :
    Shaped.allVerdictOf pair (substCarried env carried) =
      Shaped.allVerdictOf pair carried := by
  rw [substCarried_eq_of_ground env h]

theorem sameShapeComponents_substCarried_of_ground
    (env : BoundaryAssignment) (carried : List (Option Term))
    (h : ∀ t ∈ carried, ∀ term, t = some term →
      term.isGround = true) :
    Shaped.allShapesVerdict (substCarried env carried) =
        Shaped.allShapesVerdict carried ∧
    Shaped.allElementsVerdict (substCarried env carried) =
        Shaped.allElementsVerdict carried ∧
    Shaped.allRanksVerdict (substCarried env carried) =
        Shaped.allRanksVerdict carried ∧
    Shaped.allShapeEqVerdict (substCarried env carried) =
        Shaped.allShapeEqVerdict carried ∧
    Shaped.allTypesVerdict (substCarried env carried) =
        Shaped.allTypesVerdict carried ∧
    Shaped.allTensorDimsVerdict (substCarried env carried) =
        Shaped.allTensorDimsVerdict carried := by
  unfold Shaped.allShapesVerdict Shaped.allElementsVerdict
    Shaped.allRanksVerdict Shaped.allShapeEqVerdict
    Shaped.allTypesVerdict Shaped.allTensorDimsVerdict
  exact ⟨shapedAllVerdictOf_substCarried_of_ground env _ _ h,
    shapedAllVerdictOf_substCarried_of_ground env _ _ h,
    shapedAllVerdictOf_substCarried_of_ground env _ _ h,
    shapedAllVerdictOf_substCarried_of_ground env _ _ h,
    shapedAllVerdictOf_substCarried_of_ground env _ _ h,
    shapedAllVerdictOf_substCarried_of_ground env _ _ h⟩

/-- Shaped agreement does not preserve decided values without
the ground hypothesis: substitution can create a shaped
encoding inside a known-scalar constructor's parameters,
turning a scalar view undecided. The ground hypothesis is
therefore named, not hidden. -/
theorem shapedVerdict_decided_not_preserved :
    ∃ (env : BoundaryAssignment) (a b : Term),
      Shaped.shapeVerdict a b = .accept ∧
      Shaped.shapeVerdict (a.subst env) (b.subst env) =
        .unknown :=
  ⟨fun n => if n = 0 then
      some (.ctor .type ⟨"builtin", "shape"⟩ [.int 4])
     else none,
   .ctor .type ⟨"builtin", "i32"⟩
     [.var 0, .ctor .type ⟨"builtin", "f32"⟩ []],
   .ctor .type ⟨"builtin", "f32"⟩ [],
   by simp [Shaped.shapeVerdict, Shaped.view,
     Shaped.isKnownScalar, Term.beq, Term.beqList,
     show ("i32".drop 1).isEmpty = false from by decide,
     show ("f32".drop 1).isEmpty = false from by decide],
   by simp [Shaped.shapeVerdict, Shaped.view,
     Shaped.isKnownScalar, Term.subst, Term.beq, Term.beqList,
     show ("f32".drop 1).isEmpty = false from by decide]⟩

/-- Destination-style classification has the same boundary: a
definite other class from a known-scalar constructor becomes
undecided when substitution creates a shaped encoding in its
parameters. -/
theorem destinationStyle_decided_not_preserved :
    ∃ (env : BoundaryAssignment) (t : Term),
      DestinationStyle.initVerdict (some t) = .reject ∧
      DestinationStyle.initVerdict (some (t.subst env)) =
        .unknown :=
  ⟨fun n => if n = 0 then
      some (.ctor .type ⟨"builtin", "shape"⟩ [.int 4])
     else none,
   .ctor .type ⟨"builtin", "i32"⟩
     [.var 0, .ctor .type ⟨"builtin", "f32"⟩ []],
   by simp [DestinationStyle.initVerdict,
     DestinationStyle.classifyOpt, DestinationStyle.classify,
     Shaped.isKnownScalar,
     show ("i32".drop 1).isEmpty = false from by decide],
   by simp [DestinationStyle.initVerdict,
     DestinationStyle.classifyOpt, DestinationStyle.classify,
     Shaped.isKnownScalar, Term.subst,
     show ("i32".drop 1).isEmpty = false from by decide]⟩

theorem Operation.results_eq_of_ground
    (env : BoundaryAssignment) {op : Operation}
    (h : ∀ p ∈ op.results, p.2.isGround = true) :
    (op.instantiateTerms env).results = op.results := by
  cases op
  simp only [Operation.instantiateTerms]
  exact map_pair_subst_eq_of_ground env h

theorem Operation.properties_eq_of_ground
    (env : BoundaryAssignment) {op : Operation}
    (h : ∀ p ∈ op.properties, p.2.isGround = true) :
    (op.instantiateTerms env).properties = op.properties := by
  cases op
  simp only [Operation.instantiateTerms]
  exact map_pair_subst_eq_of_ground env h

theorem Operation.inherentAttrs_eq_of_ground
    (env : BoundaryAssignment) {op : Operation}
    (h : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    (op.instantiateTerms env).inherentAttrs =
      op.inherentAttrs := by
  cases op
  simp only [Operation.instantiateTerms]
  exact map_pair_subst_eq_of_ground env h

/-- Named-slot carried types recompute to themselves under
ground typed definitions and ground result and attribute
terms. -/
theorem namedSlotType_instantiateTerms_of_ground
    (env : BoundaryAssignment)
    {types : List (ValueId × Term)} {schema : OpSchema}
    {op : Operation} {name : String}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true)
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    WellFormed.namedSlotType?
        (types.map (fun p => (p.1, p.2.subst env))) schema
        (op.instantiateTerms env) name =
      WellFormed.namedSlotType? types schema op name := by
  unfold WellFormed.namedSlotType?
  rw [map_pair_subst_eq_of_ground env htypes,
    Operation.operands_instantiateTerms,
    Operation.results_eq_of_ground env hresults,
    Operation.properties_eq_of_ground env hproperties,
    Operation.inherentAttrs_eq_of_ground env hinherent]

theorem allMatchVerdict_instantiateTerms_of_ground
    (env : BoundaryAssignment) (kind : AllMatchKind)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema} {op : Operation}
    {names : List String}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true)
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    WellFormed.allMatchVerdict kind
        (types.map (fun p => (p.1, p.2.subst env))) schema
        (op.instantiateTerms env) names =
      WellFormed.allMatchVerdict kind types schema op names := by
  cases schema with
  | none => rfl
  | some schema =>
      unfold WellFormed.allMatchVerdict
      dsimp only
      have hcarried :
          names.map (WellFormed.namedSlotType?
              (types.map (fun p => (p.1, p.2.subst env)))
              schema (op.instantiateTerms env)) =
            names.map (WellFormed.namedSlotType? types schema
              op) := by
        apply List.map_congr_left
        intro name _
        exact namedSlotType_instantiateTerms_of_ground env
          htypes hresults hproperties hinherent
      rw [hcarried]

theorem variadicAllMatchVerdict_instantiateTerms_of_ground
    (env : BoundaryAssignment) (kind : AllMatchKind)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema} {op : Operation}
    {name : String}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true) :
    WellFormed.variadicAllMatchVerdict kind
        (types.map (fun p => (p.1, p.2.subst env))) schema
        (op.instantiateTerms env) name =
      WellFormed.variadicAllMatchVerdict kind types schema op
        name := by
  cases schema with
  | none => rfl
  | some schema =>
      unfold WellFormed.variadicAllMatchVerdict
      rw [map_pair_subst_eq_of_ground env htypes,
        Operation.operands_instantiateTerms,
        Operation.results_eq_of_ground env hresults]

theorem typesMatchVerdict_instantiateTerms_of_ground
    (env : BoundaryAssignment) (kind : TypesMatchKind)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema} {op : Operation}
    {lhs rhs : String}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true)
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    WellFormed.typesMatchVerdict kind
        (types.map (fun p => (p.1, p.2.subst env))) schema
        (op.instantiateTerms env) lhs rhs =
      WellFormed.typesMatchVerdict kind types schema op lhs
        rhs := by
  cases schema with
  | none => rfl
  | some schema =>
      unfold WellFormed.typesMatchVerdict
      dsimp only
      rw [namedSlotType_instantiateTerms_of_ground env htypes
          hresults hproperties hinherent,
        namedSlotType_instantiateTerms_of_ground env htypes
          hresults hproperties hinherent]

theorem booleanConditionVerdict_instantiateTerms_of_ground
    (env : BoundaryAssignment)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema} {op : Operation}
    {condition result : String}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true)
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    WellFormed.booleanConditionVerdict
        (types.map (fun p => (p.1, p.2.subst env))) schema
        (op.instantiateTerms env) condition result =
      WellFormed.booleanConditionVerdict types schema op
        condition result := by
  cases schema with
  | none => rfl
  | some schema =>
      unfold WellFormed.booleanConditionVerdict
      dsimp only
      rw [namedSlotType_instantiateTerms_of_ground env htypes
          hresults hproperties hinherent,
        namedSlotType_instantiateTerms_of_ground env htypes
          hresults hproperties hinherent]

theorem operandElementSameVerdict_instantiateTerms_of_ground
    (env : BoundaryAssignment)
    {types : List (ValueId × Term)} {op : Operation}
    {i j : Nat}
    (htypes : ∀ p ∈ types, p.2.isGround = true) :
    WellFormed.operandElementSameVerdict
        (types.map (fun p => (p.1, p.2.subst env)))
        (op.instantiateTerms env) i j =
      WellFormed.operandElementSameVerdict types op i j := by
  unfold WellFormed.operandElementSameVerdict
  rw [map_pair_subst_eq_of_ground env htypes,
    Operation.operands_instantiateTerms]

theorem filterMap_congr_of_forall {α β : Type}
    {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
      l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.filterMap_cons, h a (by simp),
        filterMap_congr_of_forall
          (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- All-match obligations recompute to themselves under ground
typed definitions and ground result and attribute terms: the
claim identities and antecedents are declaration data, and each
consequent is a named-slot agreement above. -/
theorem allMatchObligations_instantiateTerms_of_ground
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema} {op : Operation}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true)
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    WellFormed.allMatchObligations ctx
        (types.map (fun p => (p.1, p.2.subst env))) schema
        (op.instantiateTerms env) =
      WellFormed.allMatchObligations ctx types schema op := by
  unfold WellFormed.allMatchObligations
  rw [Operation.decl_instantiateTerms]
  cases ctx.summary? op.decl with
  | none => rfl
  | some summary =>
      apply filterMap_congr_of_forall
      intro id _
      cases h1 : WellFormed.parseAllMatchClaimId id with
      | some p =>
          obtain ⟨kind, names⟩ := p
          simp only [h1, Option.map_some]
          rw [allMatchVerdict_instantiateTerms_of_ground env
            kind htypes hresults hproperties hinherent]
          rfl
      | none =>
          cases h2 : WellFormed.parseVariadicAllMatchClaimId id
              with
          | some p =>
              obtain ⟨kind, name⟩ := p
              simp only [h1, h2, Option.map_none, Option.map_some,
                Option.none_or]
              rw [variadicAllMatchVerdict_instantiateTerms_of_ground
                env kind htypes hresults]
              rfl
          | none =>
              cases h3 : WellFormed.parseTypesMatchClaimId id
                  with
              | some p =>
                  obtain ⟨kind, lhs, rhs⟩ := p
                  simp only [h1, h2, h3, Option.map_none,
                    Option.map_some, Option.none_or]
                  rw [typesMatchVerdict_instantiateTerms_of_ground
                    env kind htypes hresults hproperties
                    hinherent]
                  rfl
              | none =>
                  cases h4 :
                      WellFormed.parseOperandElementSameClaimId
                        id with
                  | some p =>
                      obtain ⟨i, j⟩ := p
                      simp only [h1, h2, h3, h4, Option.map_none,
                        Option.map_some, Option.none_or]
                      rw [operandElementSameVerdict_instantiateTerms_of_ground
                        env htypes]
                      rfl
                  | none =>
                      cases h5 :
                          WellFormed.parseBooleanConditionClaimId
                            id with
                      | some p =>
                          obtain ⟨condition, result⟩ := p
                          simp only [h1, h2, h3, h4, h5,
                            Option.map_none, Option.map_some,
                            Option.none_or]
                          rw [booleanConditionVerdict_instantiateTerms_of_ground
                            env htypes hresults hproperties
                            hinherent]
                      | none =>
                          simp [h1, h2, h3, h4, h5]

/-- Destination-style obligation recomputes to itself under
ground typed definitions and ground result and inherent
attribute terms: supplied range evidence reads the inherent
segment term and operand structure, and checking reads carried
types, all fixed. -/
theorem destinationStyleObligation_instantiateTerms_of_ground
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    {types : List (ValueId × Term)} {op : Operation}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    DestinationStyle.obligationVerdict ctx
        (types.map (fun p => (p.1, p.2.subst env)))
        (op.instantiateTerms env) =
      DestinationStyle.obligationVerdict ctx types op := by
  unfold DestinationStyle.obligationVerdict
    DestinationStyle.suppliedRange
    DestinationStyle.operandRuns
  rw [Operation.decl_instantiateTerms,
    map_pair_subst_eq_of_ground env htypes,
    Operation.operands_instantiateTerms,
    Operation.results_eq_of_ground env hresults,
    Operation.inherentAttrs_eq_of_ground env hinherent]


/-- Trait components other than the structured-operation
component, in the order `WellFormed.traitObligations` carries
them. The structured component is split out because it does
not preserve decided values wholesale; the remaining components
are identified componentwise above and as a conjunction below
under ground carried types. -/
def traitPrefixComponents (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (schema : Option OpSchema) (op : Operation) :
    List Verdict :=
  [Verdict.implies (ctx.traitVerdict op.decl WellFormed.isolatedFromAboveTraitId)
     (allVerdict (op.regions.map isolatedVerdict)),
   Verdict.implies (ctx.traitVerdict op.decl WellFormed.singleBlockTraitId)
     (allVerdict (op.regions.map (WellFormed.singleBlockRegionVerdict
       (ctx.traitVerdict op.decl WellFormed.noTerminatorTraitId)))),
   Verdict.implies (ctx.traitVerdict op.decl WellFormed.noRegionArgumentsTraitId)
     (allVerdict (op.regions.map WellFormed.noRegionArgumentsVerdict)),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.attrSizedOperandSegmentsTraitId)
     (segmentSizesVerdict op.inherentAttrs "operandSegmentSizes"
       (schema.map (fun s => s.operands.length)) op.operands.length),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.attrSizedResultSegmentsTraitId)
     (segmentSizesVerdict op.inherentAttrs "resultSegmentSizes"
       (schema.map (fun s => s.results.length)) op.results.length),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.sameVariadicOperandSizeTraitId)
     (match schema with
      | none => .unknown
      | some s => sameVariadicVerdict (s.operands.map PortSlot.arity)
          op.operands.length),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.sameVariadicResultSizeTraitId)
     (match schema with
      | none => .unknown
      | some s => sameVariadicVerdict (s.results.map PortSlot.arity)
          op.results.length),
   Verdict.implies (ctx.traitVerdict op.decl WellFormed.sameTypeOperandsTraitId)
     (WellFormed.allSameTypesVerdict
       (op.operands.map (Typing.typeOf? types))),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.sameOperandsAndResultTypeTraitId)
     (Verdict.and
       (WellFormed.atLeastOneVerdict op.operands.length op.results.length true)
       (WellFormed.allSameTypesVerdict
         (op.operands.map (Typing.typeOf? types) ++
           op.results.map (fun r => some r.2)))),
   Verdict.implies (ctx.traitVerdict op.decl WellFormed.sameOperandsShapeTraitId)
     (Verdict.and
       (WellFormed.atLeastOneVerdict op.operands.length op.results.length false)
       (Shaped.allShapesVerdict
         (op.operands.map (Typing.typeOf? types)))),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.sameOperandsAndResultShapeTraitId)
     (Verdict.and
       (WellFormed.atLeastOneVerdict op.operands.length op.results.length true)
       (Shaped.allShapesVerdict
         (op.operands.map (Typing.typeOf? types) ++
           op.results.map (fun r => some r.2)))),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.sameOperandsElementTypeTraitId)
     (Verdict.and
       (WellFormed.atLeastOneVerdict op.operands.length op.results.length false)
       (Shaped.allElementsVerdict
         (op.operands.map (Typing.typeOf? types)))),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.sameOperandsAndResultElementTypeTraitId)
     (Verdict.and
       (WellFormed.atLeastOneVerdict op.operands.length op.results.length true)
       (Shaped.allElementsVerdict
         (op.operands.map (Typing.typeOf? types) ++
           op.results.map (fun r => some r.2)))),
   Verdict.implies (ctx.traitVerdict op.decl Elementwise.traitId)
     (Elementwise.verdict
       (op.operands.map (Typing.typeOf? types))
       (op.results.map (fun r => some r.2)))]

def traitSuffixExceptStructured (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (schema : Option OpSchema) (op : Operation) :
    List Verdict :=
  [Verdict.implies (ctx.traitVerdict op.decl WellFormed.returnLikeTraitId)
     (if op.results.isEmpty && op.successors.isEmpty then .accept
      else .reject),
   Verdict.implies (ctx.traitVerdict op.decl WellFormed.affineScopeTraitId)
     (WellFormed.scopeTraitVerdict schema),
   Verdict.implies
     (ctx.traitVerdict op.decl WellFormed.automaticAllocationScopeTraitId)
     (WellFormed.scopeTraitVerdict schema),
   opTokenVerdict ctx types op,
   DestinationStyle.obligationVerdict ctx types op]

def traitComponentsExceptStructured (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (schema : Option OpSchema)
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    List Verdict :=
  traitPrefixComponents ctx types schema op ++
  WellFormed.allMatchObligations ctx types schema op ++
  WellFormed.placementObligations ctx ancestors op ++
  traitSuffixExceptStructured ctx types schema op

theorem Verdict.and_assoc (a b c : Verdict) :
    Verdict.and (Verdict.and a b) c =
      Verdict.and a (Verdict.and b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Verdict.and_comm (a b : Verdict) :
    Verdict.and a b = Verdict.and b a := by
  cases a <;> cases b <;> rfl

theorem allVerdict_append_insert {xs : List Verdict}
    {r a au t l d : Verdict} :
    allVerdict (xs ++ [r, a, au, t, l, d]) =
      Verdict.and (allVerdict (xs ++ [r, a, au, t, d])) l := by
  simp only [allVerdict_append, allVerdict, Verdict.and_assoc]
  cases allVerdict xs <;> cases r <;> cases a <;> cases au <;>
    cases t <;> cases l <;> cases d <;> rfl

/-- The trait conjunction splits into the components identified
here and the structured-operation component split out. -/
theorem traitObligationsVerdict_split
    (ctx : DeclarationContext)
    (types : List (ValueId × Term))
    (schema : Option OpSchema)
    (ancestors : WellFormed.Ancestors) (op : Operation) :
    WellFormed.traitObligationsVerdict ctx types schema
        ancestors op =
      Verdict.and
        (allVerdict (traitComponentsExceptStructured ctx types
          schema ancestors op))
        (Linalg.obligationVerdict
          ((ctx.environment.lookup op.decl).bind
            Declaration.structured) types op) := by
  unfold WellFormed.traitObligationsVerdict
    WellFormed.traitObligations
    traitComponentsExceptStructured traitPrefixComponents
    traitSuffixExceptStructured
  exact allVerdict_append_insert


/-- Decided-value preservation as a pair: acceptance and
rejection separately. -/
def verdictPreserved (a b : Verdict) : Prop :=
  (a = .accept → b = .accept) ∧ (a = .reject → b = .reject)

theorem verdictPreserved_of_eq {a b : Verdict} (h : b = a) :
    verdictPreserved a b := by
  rw [h]; exact ⟨id, id⟩

theorem verdictPreserved_of_decided {a b : Verdict}
    (h : ∀ v : Verdict, v ≠ .unknown → a = v → b = v) :
    verdictPreserved a b :=
  ⟨fun ha => h .accept (by simp) ha,
   fun hr => h .reject (by simp) hr⟩

theorem verdictPreserved_implies {a b c : Verdict}
    (h : verdictPreserved b c) :
    verdictPreserved (Verdict.implies a b)
      (Verdict.implies a c) := by
  obtain ⟨hacc, hrej⟩ := h
  constructor <;> intro hw <;> cases a <;> cases b <;>
    cases c <;> simp_all [Verdict.implies, Verdict.or,
      Verdict.not]

theorem verdictPreserved_and {a₁ a₂ b₁ b₂ : Verdict}
    (h₁ : verdictPreserved a₁ b₁)
    (h₂ : verdictPreserved a₂ b₂) :
    verdictPreserved (Verdict.and a₁ a₂)
      (Verdict.and b₁ b₂) := by
  constructor <;> intro hw
  · rw [Verdict.and_accept_iff] at hw ⊢
    exact ⟨h₁.1 hw.1, h₂.1 hw.2⟩
  · rw [Verdict.and_reject_iff] at hw ⊢
    cases hw with
    | inl hw => exact Or.inl (h₁.2 hw)
    | inr hw => exact Or.inr (h₂.2 hw)

theorem Operation.regions_instantiateTerms
    (env : BoundaryAssignment) (op : Operation) :
    (op.instantiateTerms env).regions =
      op.regions.map (Region.instantiateTerms env) := by
  cases op; simp [Operation.instantiateTerms]

theorem operandCarried_ground_of_ground_types
    {types : List (ValueId × Term)} {op : Operation}
    (h : ∀ p ∈ types, p.2.isGround = true) :
    ∀ t ∈ op.operands.map (Typing.typeOf? types),
      ∀ term, t = some term → term.isGround = true := by
  intro t ht term hterm
  obtain ⟨v, _, hv⟩ := List.mem_map.mp ht
  rw [← hv] at hterm
  exact typeOf?_ground_of_ground_types h hterm

theorem resultCarried_ground_of_ground_results
    {op : Operation}
    (h : ∀ p ∈ op.results, p.2.isGround = true) :
    ∀ t ∈ op.results.map (fun r => some r.2),
      ∀ term, t = some term → term.isGround = true := by
  intro t ht term hterm
  obtain ⟨r, hr, hv⟩ := List.mem_map.mp ht
  rw [← hv] at hterm
  have : term = r.2 := Option.some.inj hterm.symm
  rw [this]
  exact h r hr

theorem appendCarried_ground
    {xs ys : List (Option Term)}
    (hx : ∀ t ∈ xs, ∀ term, t = some term →
      term.isGround = true)
    (hy : ∀ t ∈ ys, ∀ term, t = some term →
      term.isGround = true) :
    ∀ t ∈ xs ++ ys, ∀ term, t = some term →
      term.isGround = true := by
  intro t ht
  cases List.mem_append.mp ht with
  | inl ht => exact hx t ht
  | inr ht => exact hy t ht

/-- Prefix trait components preserve decided values under
ground typed definitions and ground result terms. Structure,
segment, same-type, and elementwise components need no ground
hypothesis; same-shape and same-element components use it, for
the reason the shaped counterexample names. -/
theorem traitPrefixComponents_preserved
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema} {op : Operation}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true) :
    verdictPreserved
      (allVerdict (traitPrefixComponents ctx types schema op))
      (allVerdict (traitPrefixComponents ctx
        (types.map (fun p => (p.1, p.2.subst env))) schema
        (op.instantiateTerms env))) := by
  apply verdictPreserved_of_decided
  intro v hv h
  have hpres := allVerdict_eq_of_decided_preserved
    (xs := traitPrefixComponents ctx types schema op)
    (ys := traitPrefixComponents ctx
      (types.map (fun p => (p.1, p.2.subst env))) schema
      (op.instantiateTerms env))
    (by simp [traitPrefixComponents]) ?_
    (by rw [h]; exact hv)
  · rw [hpres, h]
  · intro p hp
    have hoperandGround :
        ∀ t ∈ op.operands.map (Typing.typeOf? types),
          ∀ term, t = some term → term.isGround = true :=
      operandCarried_ground_of_ground_types htypes
    have hresultGround :
        ∀ t ∈ op.results.map (fun r => some r.2),
          ∀ term, t = some term → term.isGround = true :=
      resultCarried_ground_of_ground_results hresults
    have happendGround :
        ∀ t ∈ op.operands.map (Typing.typeOf? types) ++
            op.results.map (fun r => some r.2),
          ∀ term, t = some term → term.isGround = true :=
      appendCarried_ground hoperandGround hresultGround
    have hregionEq : ∀ (f : Region → Verdict)
        (hf : ∀ r, f (r.instantiateTerms env) = f r),
        allVerdict ((op.instantiateTerms env).regions.map f) =
          allVerdict (op.regions.map f) := by
      intro f hf
      rw [Operation.regions_instantiateTerms, List.map_map]
      congr 1
      apply List.map_congr_left
      intro r _
      exact hf r
    simp only [traitPrefixComponents, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    -- Each component pair, in order.
    have c1 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.isolatedFromAboveTraitId)
          (allVerdict (op.regions.map isolatedVerdict)))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.isolatedFromAboveTraitId)
          (allVerdict ((op.instantiateTerms env).regions.map
            isolatedVerdict))) := by
      rw [Operation.decl_instantiateTerms]
      apply verdictPreserved_implies
      apply verdictPreserved_of_eq
      exact hregionEq _ (isolatedVerdict_instantiateTerms env)
    have c2 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl WellFormed.singleBlockTraitId)
          (allVerdict (op.regions.map
            (WellFormed.singleBlockRegionVerdict
              (ctx.traitVerdict op.decl
                WellFormed.noTerminatorTraitId)))))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.singleBlockTraitId)
          (allVerdict ((op.instantiateTerms env).regions.map
            (WellFormed.singleBlockRegionVerdict
              (ctx.traitVerdict (op.instantiateTerms env).decl
                WellFormed.noTerminatorTraitId))))) := by
      rw [Operation.decl_instantiateTerms]
      apply verdictPreserved_implies
      apply verdictPreserved_of_eq
      exact hregionEq _
        (singleBlockRegionVerdict_instantiateTerms env _)
    have c3 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.noRegionArgumentsTraitId)
          (allVerdict (op.regions.map
            WellFormed.noRegionArgumentsVerdict)))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.noRegionArgumentsTraitId)
          (allVerdict ((op.instantiateTerms env).regions.map
            WellFormed.noRegionArgumentsVerdict))) := by
      rw [Operation.decl_instantiateTerms]
      apply verdictPreserved_implies
      apply verdictPreserved_of_eq
      exact hregionEq _
        (noRegionArgumentsVerdict_instantiateTerms env)
    have c4 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.attrSizedOperandSegmentsTraitId)
          (segmentSizesVerdict op.inherentAttrs
            "operandSegmentSizes"
            (schema.map (fun s => s.operands.length))
            op.operands.length))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.attrSizedOperandSegmentsTraitId)
          (segmentSizesVerdict
            (op.instantiateTerms env).inherentAttrs
            "operandSegmentSizes"
            (schema.map (fun s => s.operands.length))
            (op.instantiateTerms env).operands.length)) := by
      rw [Operation.decl_instantiateTerms,
        Operation.operands_length_instantiateTerms]
      apply verdictPreserved_implies
      apply verdictPreserved_of_decided
      intro w hw hseg
      exact segmentSizesVerdict_instantiateTerms_of_decided
        env op _ _ _ hw hseg
    have c5 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.attrSizedResultSegmentsTraitId)
          (segmentSizesVerdict op.inherentAttrs
            "resultSegmentSizes"
            (schema.map (fun s => s.results.length))
            op.results.length))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.attrSizedResultSegmentsTraitId)
          (segmentSizesVerdict
            (op.instantiateTerms env).inherentAttrs
            "resultSegmentSizes"
            (schema.map (fun s => s.results.length))
            (op.instantiateTerms env).results.length)) := by
      rw [Operation.decl_instantiateTerms,
        Operation.results_length_instantiateTerms]
      apply verdictPreserved_implies
      apply verdictPreserved_of_decided
      intro w hw hseg
      exact segmentSizesVerdict_instantiateTerms_of_decided
        env op _ _ _ hw hseg
    have c6 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.sameVariadicOperandSizeTraitId)
          (match schema with
           | none => .unknown
           | some s => sameVariadicVerdict
               (s.operands.map PortSlot.arity)
               op.operands.length))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.sameVariadicOperandSizeTraitId)
          (match schema with
           | none => .unknown
           | some s => sameVariadicVerdict
               (s.operands.map PortSlot.arity)
               (op.instantiateTerms env).operands.length)) := by
      rw [Operation.decl_instantiateTerms,
        Operation.operands_length_instantiateTerms]
      exact ⟨id, id⟩
    have c7 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.sameVariadicResultSizeTraitId)
          (match schema with
           | none => .unknown
           | some s => sameVariadicVerdict
               (s.results.map PortSlot.arity)
               op.results.length))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.sameVariadicResultSizeTraitId)
          (match schema with
           | none => .unknown
           | some s => sameVariadicVerdict
               (s.results.map PortSlot.arity)
               (op.instantiateTerms env).results.length)) := by
      rw [Operation.decl_instantiateTerms,
        Operation.results_length_instantiateTerms]
      exact ⟨id, id⟩
    have c8 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.sameTypeOperandsTraitId)
          (WellFormed.allSameTypesVerdict
            (op.operands.map (Typing.typeOf? types))))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.sameTypeOperandsTraitId)
          (WellFormed.allSameTypesVerdict
            ((op.instantiateTerms env).operands.map
              (Typing.typeOf?
                (types.map (fun p => (p.1, p.2.subst env))))))) := by
      rw [Operation.decl_instantiateTerms,
        operandCarried_instantiateTerms]
      apply verdictPreserved_implies
      apply verdictPreserved_of_decided
      intro w hw hsame
      exact allSameTypesVerdict_substCarried_of_decided env _
        hw hsame
    have c9 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.sameOperandsAndResultTypeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict op.operands.length
              op.results.length true)
            (WellFormed.allSameTypesVerdict
              (op.operands.map (Typing.typeOf? types) ++
                op.results.map (fun r => some r.2)))))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.sameOperandsAndResultTypeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict
              (op.instantiateTerms env).operands.length
              (op.instantiateTerms env).results.length true)
            (WellFormed.allSameTypesVerdict
              ((op.instantiateTerms env).operands.map
                  (Typing.typeOf?
                    (types.map
                      (fun p => (p.1, p.2.subst env)))) ++
                (op.instantiateTerms env).results.map
                  (fun r => some r.2))))) := by
      rw [Operation.decl_instantiateTerms,
        Operation.operands_length_instantiateTerms,
        Operation.results_length_instantiateTerms,
        operandCarried_instantiateTerms,
        resultCarried_instantiateTerms,
        ← substCarried_append]
      apply verdictPreserved_implies
      apply verdictPreserved_and
      · exact verdictPreserved_of_eq rfl
      · apply verdictPreserved_of_decided
        intro w hw hsame
        exact allSameTypesVerdict_substCarried_of_decided env _
          hw hsame
    have c10 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.sameOperandsShapeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict op.operands.length
              op.results.length false)
            (Shaped.allShapesVerdict
              (op.operands.map (Typing.typeOf? types)))))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.sameOperandsShapeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict
              (op.instantiateTerms env).operands.length
              (op.instantiateTerms env).results.length false)
            (Shaped.allShapesVerdict
              ((op.instantiateTerms env).operands.map
                (Typing.typeOf?
                  (types.map
                    (fun p => (p.1, p.2.subst env)))))))) := by
      rw [Operation.decl_instantiateTerms,
        Operation.operands_length_instantiateTerms,
        Operation.results_length_instantiateTerms,
        operandCarried_instantiateTerms,
        (sameShapeComponents_substCarried_of_ground env _
          hoperandGround).1]
      exact ⟨id, id⟩
    have c11 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.sameOperandsAndResultShapeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict op.operands.length
              op.results.length true)
            (Shaped.allShapesVerdict
              (op.operands.map (Typing.typeOf? types) ++
                op.results.map (fun r => some r.2)))))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.sameOperandsAndResultShapeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict
              (op.instantiateTerms env).operands.length
              (op.instantiateTerms env).results.length true)
            (Shaped.allShapesVerdict
              ((op.instantiateTerms env).operands.map
                  (Typing.typeOf?
                    (types.map
                      (fun p => (p.1, p.2.subst env)))) ++
                (op.instantiateTerms env).results.map
                  (fun r => some r.2))))) := by
      rw [Operation.decl_instantiateTerms,
        Operation.operands_length_instantiateTerms,
        Operation.results_length_instantiateTerms,
        operandCarried_instantiateTerms,
        resultCarried_instantiateTerms,
        ← substCarried_append,
        (sameShapeComponents_substCarried_of_ground env _
          happendGround).1]
      exact ⟨id, id⟩
    have c12 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.sameOperandsElementTypeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict op.operands.length
              op.results.length false)
            (Shaped.allElementsVerdict
              (op.operands.map (Typing.typeOf? types)))))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.sameOperandsElementTypeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict
              (op.instantiateTerms env).operands.length
              (op.instantiateTerms env).results.length false)
            (Shaped.allElementsVerdict
              ((op.instantiateTerms env).operands.map
                (Typing.typeOf?
                  (types.map
                    (fun p => (p.1, p.2.subst env)))))))) := by
      rw [Operation.decl_instantiateTerms,
        Operation.operands_length_instantiateTerms,
        Operation.results_length_instantiateTerms,
        operandCarried_instantiateTerms,
        (sameShapeComponents_substCarried_of_ground env _
          hoperandGround).2.1]
      exact ⟨id, id⟩
    have c13 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.sameOperandsAndResultElementTypeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict op.operands.length
              op.results.length true)
            (Shaped.allElementsVerdict
              (op.operands.map (Typing.typeOf? types) ++
                op.results.map (fun r => some r.2)))))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.sameOperandsAndResultElementTypeTraitId)
          (Verdict.and
            (WellFormed.atLeastOneVerdict
              (op.instantiateTerms env).operands.length
              (op.instantiateTerms env).results.length true)
            (Shaped.allElementsVerdict
              ((op.instantiateTerms env).operands.map
                  (Typing.typeOf?
                    (types.map
                      (fun p => (p.1, p.2.subst env)))) ++
                (op.instantiateTerms env).results.map
                  (fun r => some r.2))))) := by
      rw [Operation.decl_instantiateTerms,
        Operation.operands_length_instantiateTerms,
        Operation.results_length_instantiateTerms,
        operandCarried_instantiateTerms,
        resultCarried_instantiateTerms,
        ← substCarried_append,
        (sameShapeComponents_substCarried_of_ground env _
          happendGround).2.1]
      exact ⟨id, id⟩
    have c14 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl Elementwise.traitId)
          (Elementwise.verdict
            (op.operands.map (Typing.typeOf? types))
            (op.results.map (fun r => some r.2))))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            Elementwise.traitId)
          (Elementwise.verdict
            ((op.instantiateTerms env).operands.map
              (Typing.typeOf?
                (types.map (fun p => (p.1, p.2.subst env)))))
            ((op.instantiateTerms env).results.map
              (fun r => some r.2)))) := by
      rw [Operation.decl_instantiateTerms,
        operandCarried_instantiateTerms,
        resultCarried_instantiateTerms]
      apply verdictPreserved_implies
      apply verdictPreserved_of_decided
      intro w hw helem
      exact elementwiseVerdict_substCarried_of_decided env _ _
        hw helem
    -- Dispatch on the component pair.
    repeat' cases hp with
      | inl hp => cases hp; exact c1
      | inr hp => cases hp with
        | inl hp => cases hp; exact c2
        | inr hp => cases hp with
          | inl hp => cases hp; exact c3
          | inr hp => cases hp with
            | inl hp => cases hp; exact c4
            | inr hp => cases hp with
              | inl hp => cases hp; exact c5
              | inr hp => cases hp with
                | inl hp => cases hp; exact c6
                | inr hp => cases hp with
                  | inl hp => cases hp; exact c7
                  | inr hp => cases hp with
                    | inl hp => cases hp; exact c8
                    | inr hp => cases hp with
                      | inl hp => cases hp; exact c9
                      | inr hp => cases hp with
                        | inl hp => cases hp; exact c10
                        | inr hp => cases hp with
                          | inl hp => cases hp; exact c11
                          | inr hp => cases hp with
                            | inl hp => cases hp; exact c12
                            | inr hp => cases hp with
                              | inl hp => cases hp; exact c13
                              | inr hp => cases hp; exact c14


/-- Suffix trait components other than the structured-operation
component preserve decided values under ground typed
definitions and ground result and inherent attribute terms.
Return-like and scope components recompute to themselves and
the token component preserves decided values without the ground
hypothesis; destination-style checking uses it, for the reason
its counterexample names. -/
theorem traitSuffixExceptStructured_preserved
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema} {op : Operation}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    verdictPreserved
      (allVerdict (traitSuffixExceptStructured ctx types schema
        op))
      (allVerdict (traitSuffixExceptStructured ctx
        (types.map (fun p => (p.1, p.2.subst env))) schema
        (op.instantiateTerms env))) := by
  apply verdictPreserved_of_decided
  intro v hv h
  have hpres := allVerdict_eq_of_decided_preserved
    (xs := traitSuffixExceptStructured ctx types schema op)
    (ys := traitSuffixExceptStructured ctx
      (types.map (fun p => (p.1, p.2.subst env))) schema
      (op.instantiateTerms env))
    (by simp [traitSuffixExceptStructured]) ?_
    (by rw [h]; exact hv)
  · rw [hpres, h]
  · intro p hp
    simp only [traitSuffixExceptStructured, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    have c1 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl WellFormed.returnLikeTraitId)
          (if op.results.isEmpty && op.successors.isEmpty
           then .accept else .reject))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.returnLikeTraitId)
          (if (op.instantiateTerms env).results.isEmpty &&
              (op.instantiateTerms env).successors.isEmpty
           then .accept else .reject)) := by
      rw [Operation.decl_instantiateTerms,
        Operation.successors_instantiateTerms]
      have hresultsEmpty :
          (op.instantiateTerms env).results.isEmpty =
            op.results.isEmpty := by
        have hlen := Operation.results_length_instantiateTerms
          env op
        cases hr : op.results with
        | nil =>
            rw [hr] at hlen
            have hnil : (op.instantiateTerms env).results = [] :=
              List.eq_nil_of_length_eq_zero hlen
            simp [hnil, hr]
        | cons r rs =>
            rw [hr] at hlen
            simp only [List.length_cons] at hlen
            cases hres : (op.instantiateTerms env).results with
            | nil => simp [hres] at hlen
            | cons r' rs' => rfl
      rw [hresultsEmpty]
      exact ⟨id, id⟩
    have c2 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl WellFormed.affineScopeTraitId)
          (WellFormed.scopeTraitVerdict schema))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.affineScopeTraitId)
          (WellFormed.scopeTraitVerdict schema)) := by
      rw [Operation.decl_instantiateTerms]
      exact ⟨id, id⟩
    have c3 : verdictPreserved
        (Verdict.implies
          (ctx.traitVerdict op.decl
            WellFormed.automaticAllocationScopeTraitId)
          (WellFormed.scopeTraitVerdict schema))
        (Verdict.implies
          (ctx.traitVerdict (op.instantiateTerms env).decl
            WellFormed.automaticAllocationScopeTraitId)
          (WellFormed.scopeTraitVerdict schema)) := by
      rw [Operation.decl_instantiateTerms]
      exact ⟨id, id⟩
    have c4 : verdictPreserved
        (opTokenVerdict ctx types op)
        (opTokenVerdict ctx
          (types.map (fun p => (p.1, p.2.subst env)))
          (op.instantiateTerms env)) := by
      apply verdictPreserved_of_decided
      intro w hw htoken
      exact opTokenVerdict_instantiateTerms_of_decided ctx env
        types op hw htoken
    have c5 : verdictPreserved
        (DestinationStyle.obligationVerdict ctx types op)
        (DestinationStyle.obligationVerdict ctx
          (types.map (fun p => (p.1, p.2.subst env)))
          (op.instantiateTerms env)) :=
      verdictPreserved_of_eq
        (destinationStyleObligation_instantiateTerms_of_ground
          ctx env htypes hresults hinherent)
    cases hp with
    | inl hp => cases hp; exact c1
    | inr hp => cases hp with
      | inl hp => cases hp; exact c2
      | inr hp => cases hp with
        | inl hp => cases hp; exact c3
        | inr hp => cases hp with
          | inl hp => cases hp; exact c4
          | inr hp => cases hp; exact c5

/-- The trait conjunction other than the structured-operation
component preserves decided values under ground typed
definitions and ground result, property, and inherent attribute
terms. The structured component is not included: it does not
preserve decided values wholesale
(`linalgObligation_decided_not_preserved`), and no ground
hypothesis on carried types repairs a cache term carried in
discardable attributes. -/
theorem traitComponentsExceptStructured_preserved
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema}
    {ancestors : WellFormed.Ancestors} {op : Operation}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hresults : ∀ p ∈ op.results, p.2.isGround = true)
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    verdictPreserved
      (allVerdict (traitComponentsExceptStructured ctx types
        schema ancestors op))
      (allVerdict (traitComponentsExceptStructured ctx
        (types.map (fun p => (p.1, p.2.subst env))) schema
        ancestors (op.instantiateTerms env))) := by
  unfold traitComponentsExceptStructured
  simp only [allVerdict_append]
  apply verdictPreserved_and
  apply verdictPreserved_and
  apply verdictPreserved_and
  · exact traitPrefixComponents_preserved ctx env htypes
      hresults
  · apply verdictPreserved_of_eq
    rw [allMatchObligations_instantiateTerms_of_ground ctx env
      htypes hresults hproperties hinherent]
  · apply verdictPreserved_of_eq
    rw [placementObligations_instantiateTerms]
  · exact traitSuffixExceptStructured_preserved ctx env htypes
      hresults hinherent

/- Remaining identification obligations, named rather than
manufactured: the structured-operation trait component, split
out of the trait conjunction above
(`traitObligationsVerdict_split`,
`traitComponentsExceptStructured_preserved`) because it does
not preserve decided values wholesale
(`linalgObligation_decided_not_preserved`) — its identification
needs the cache term's own groundness, not the carried types';
the ground hypothesis on same-shape, same-element, all-match,
and destination-style components, which typing acceptance
supplies but a rejecting trait component under undecided typing
does not. Renaming declared constraint parameters, boundary
variables, and retained internal variables apart from use-site
names discharges the silence hypotheses above by construction
for the renamed record; identifying that record with the one
derived from a renamed definition remains named.
The structure-only families (structural shape, dominance,
terminator, entry-predecessor, region-kind, context) recompute
to themselves under instantiation, and typing coherence and
yield typing preserve decided values, with undecided
components decided by witnesses. -/

/-! Specification examples: both refinements are strict, and slot
satisfaction is now inside the residual. -/

private def residualExampleOp (decl : CtorId) : Operation where
  decl := decl
  operands := []
  results := []
  properties := []
  inherentAttrs := []
  discardableAttrs := []
  successors := []
  regions := []

private def residualExampleContext (formula : Formula) :
    DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩, ⟨[], [], [], [], [], [], formula⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩, ⟨[]⟩⟩

private def residualExampleDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [], [residualExampleOp ⟨"example", "inner"⟩]⟩]⟩⟩,
   "example"⟩

/-- The residual projection is strictly stronger than the port
projection: an internal declared formula that rejects is invisible
to the projection and decisive for the residual. -/
example :
    ¬ SchemaRefines residualExampleDefinition.portProjection
        (residualExampleDefinition.residualProjection
          (residualExampleContext .bot) .accept) := by
  intro h
  have hprojection : Satisfaction.instanceVerdict
      (fun _ => .unknown) []
      residualExampleDefinition.portProjection
      (residualExampleOp ⟨"example", "composite"⟩) = .accept := by
    decide
  have hresidual := (h (fun _ => .unknown) []
    (residualExampleOp ⟨"example", "composite"⟩)).1 hprojection
  have hreject : Satisfaction.instanceVerdict
      (fun _ => .unknown) []
      (residualExampleDefinition.residualProjection
        (residualExampleContext .bot) .accept)
      (residualExampleOp ⟨"example", "composite"⟩) = .reject := by
    apply Satisfaction.instanceVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr
    apply Satisfaction.opVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    apply Or.inr; apply Or.inr
    apply Definition.residualFormula_reject_of_mem
      (obligation := ⟨.wholeOp, ⟨"example", "inner"⟩, .bot⟩)
    · simp [Definition.residualObligations, regionObligations,
        blockObligations, opObligationsDeep_eq, opObligations,
        residualExampleDefinition, residualExampleContext,
        Environment.lookup, residualExampleOp]
    · rfl
  change Satisfaction.instanceVerdict (fun _ => .unknown) []
      (residualExampleDefinition.residualProjection
        (residualExampleContext .bot) .accept)
      (residualExampleOp ⟨"example", "composite"⟩) = .accept
    at hresidual
  rw [hreject] at hresidual
  simp at hresidual

private def residualAttrContext : DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩,
      ⟨[], [],
       [⟨"flag", ⟨false, none⟩, .bot⟩], [], [], [], .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩, ⟨[]⟩⟩

private def residualAttrDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         properties := [("flag", .int 1)] }]⟩]⟩⟩,
   "example"⟩

/-- Slot satisfaction is inside the residual: an internal
attribute value violating its declared constraint rejects the
residual projection while the port projection, which carries no
internal constraint, accepts. Before ground instantiation this
obligation was outside the residual formula. -/
example :
    Satisfaction.instanceVerdict (fun _ => .unknown) []
        residualAttrDefinition.portProjection
        (residualExampleOp ⟨"example", "composite"⟩) = .accept ∧
      Satisfaction.instanceVerdict (fun _ => .unknown) []
        (residualAttrDefinition.residualProjection
          residualAttrContext .accept)
        (residualExampleOp ⟨"example", "composite"⟩) = .reject := by
  constructor
  · decide
  · apply Satisfaction.instanceVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr
    apply Satisfaction.opVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    apply Or.inr; apply Or.inr
    apply Definition.residualFormula_reject_of_mem
      (obligation := ⟨.propertyValues, ⟨"example", "inner"⟩,
        attrResidual [⟨"flag", ⟨false, none⟩, .bot⟩]
          [("flag", .int 1)]⟩)
    · simp [Definition.residualObligations, regionObligations,
        blockObligations, opObligationsDeep_eq, opObligations,
        residualAttrDefinition, residualAttrContext,
        Environment.lookup, residualExampleOp]
    · rw [eval_attrResidual]
      decide

/-- A split binding stays undecided in the residual: two optional
slots and one carried term admit an accepting and a rejecting
binding, so satisfaction is `unknown` and the binding agreement
is `unknown` with it — neither accepted on one binding nor
rejected on the other. -/
example :
    let i32 : Term := .ctor .type ⟨"builtin", "i32"⟩ []
    let f32 : Term := .ctor .type ⟨"builtin", "f32"⟩ []
    let slots : List PortSlot :=
      [⟨"a", .optional, .eq (.var Satisfaction.selfVar) i32⟩,
       ⟨"b", .optional, .eq (.var Satisfaction.selfVar) f32⟩]
    Satisfaction.portsVerdict (fun _ => .unknown) slots
        [some i32] = .unknown ∧
      (bindingResidual PortSlot.arity portFormula slots
        [some i32]).eval (fun _ => none) (fun _ => .unknown) =
        .unknown := by
  simp [Satisfaction.portsVerdict, slotBindingVerdicts,
    Satisfaction.portCheck, bindingResidual,
    slotBindingFormulas, portFormula, Formula.instantiate,
    Formula.eval, Satisfaction.termVerdict, Satisfaction.selfEnv,
    Satisfaction.selfVar, Term.subst, Term.isGround, Term.beq,
    Term.beqList, bindingsVerdict, Verdict.unanimous,
    Verdict.agree, andFormula,
    Verdict.and, Verdict.or]

private def residualPresenceContext : DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩,
      ⟨[], [], [⟨"flag", ⟨false, none⟩, .top⟩], [], [], [],
       .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩, ⟨[]⟩⟩

private def residualPresenceDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [residualExampleOp ⟨"example", "inner"⟩]⟩]⟩⟩,
   "example"⟩

/-- Presence is inside the residual: an internal instance missing
a required property rejects the residual projection while the
port projection accepts. Slot satisfaction alone does not decide
this — the absent property contributes no value obligation — so
the rejection is the named presence obligation's, not borrowed
from satisfaction. -/
example :
    Satisfaction.instanceVerdict (fun _ => .unknown) []
        residualPresenceDefinition.portProjection
        (residualExampleOp ⟨"example", "composite"⟩) = .accept ∧
      Satisfaction.instanceVerdict (fun _ => .unknown) []
        (residualPresenceDefinition.residualProjection
          residualPresenceContext .accept)
        (residualExampleOp ⟨"example", "composite"⟩) =
        .reject := by
  constructor
  · decide
  · apply Satisfaction.instanceVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr
    apply Satisfaction.opVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    apply Or.inr; apply Or.inr
    apply Definition.residualFormula_reject_of_mem
      (obligation := ⟨.propertyPresence, ⟨"example", "inner"⟩,
        verdictFormula
          (inherentAttrVerdict [⟨"flag", ⟨false, none⟩, .top⟩]
            [])⟩)
    · simp [Definition.residualObligations, regionObligations,
        blockObligations, opObligationsDeep_eq, opObligations,
        conformanceObligations, residualPresenceDefinition,
        residualPresenceContext, Environment.lookup,
        residualExampleOp]
    · rw [eval_verdictFormula]
      decide

/-- An undecided conformance component stays undecided in the
residual: duplicate declared attribute names make presence
`unknown`, and ground carriage neither rejects nor accepts it. -/
example :
    (andFormula ((conformanceObligations []
        ⟨[], [],
         [⟨"flag", ⟨false, none⟩, .top⟩,
          ⟨"flag", ⟨false, none⟩, .top⟩], [], [], [], .top⟩
        (residualExampleOp ⟨"example", "inner"⟩)).map
        ResidualObligation.formula)).eval (fun _ => none)
        (fun _ => .accept) = .unknown := by
  rw [conformanceObligations_eval]
  decide

private def residualDuplicateContext : DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩,
      ⟨[], [⟨"result", .single, .top⟩], [], [], [], [], .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩, ⟨[]⟩⟩

private def residualDuplicateDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         results := [(0, .ctor .type ⟨"builtin", "i32"⟩ [])] },
       { residualExampleOp ⟨"example", "inner"⟩ with
         results := [(0, .ctor .type ⟨"builtin", "i32"⟩ [])] }]⟩]⟩⟩,
   "example"⟩

private def residualConflictDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         results := [(0, .ctor .type ⟨"builtin", "i32"⟩ [])] },
       { residualExampleOp ⟨"example", "inner"⟩ with
         results := [(0, .ctor .type ⟨"builtin", "f32"⟩ [])] }]⟩]⟩⟩,
   "example"⟩

/-- Typing coherence is inside the residual: two definitions of
one identity carrying conflicting ground types reject the residual
projection while the port projection accepts. Slot satisfaction
and conformance alone do not decide this — each instance conforms
— so the rejection is the named type-consistency obligation's. -/
example :
    Satisfaction.instanceVerdict (fun _ => .unknown) []
        residualConflictDefinition.portProjection
        (residualExampleOp ⟨"example", "composite"⟩) = .accept ∧
      Satisfaction.instanceVerdict (fun _ => .unknown) []
        (residualConflictDefinition.residualProjection
          residualDuplicateContext .accept)
        (residualExampleOp ⟨"example", "composite"⟩) = .reject := by
  refine ⟨by decide, ?_⟩
  apply Satisfaction.instanceVerdict_reject_iff.mpr
  apply Or.inr; apply Or.inr
  apply Satisfaction.opVerdict_reject_iff.mpr
  apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
  apply Or.inr; apply Or.inr
  apply Definition.residualFormula_reject_of_mem
    (obligation := ⟨.typeConsistency, ⟨"example", "composite"⟩,
      verdictFormula (Typing.consistencyVerdict
        (Typing.regionTypedDefs residualConflictDefinition.graph.body))⟩)
  · simp [Definition.residualObligations, typingObligations,
      residualConflictDefinition]
  · rw [eval_verdictFormula]
    simp [Typing.consistencyVerdict, Typing.regionTypedDefs,
      Typing.blockTypedDefs, Typing.opTypedDefs,
      residualConflictDefinition, residualExampleOp, allVerdict,
      Verdict.and, Term.beq, Term.beqList, Term.isGround]

/-- An unresolved carried type stays undecided in the residual:
typing carriage neither rejects nor accepts it. -/
example :
    (andFormula ((typingObligations
        ⟨⟨"example", "composite"⟩,
         ⟨⟨[], []⟩,
          ⟨.ssacfg, [⟨0, [],
            [{ residualExampleOp ⟨"example", "inner"⟩ with
               results := [(0, .var 0)] }]⟩]⟩⟩,
         "example"⟩).map
        ResidualObligation.formula)).eval (fun _ => none)
        (fun _ => .accept) = .unknown := by
  rw [typingObligations_eval]
  simp [Typing.graphVerdict, Typing.consistencyVerdict,
    Typing.typeTermVerdict, Typing.regionTypedDefs,
    Typing.blockTypedDefs, Typing.opTypedDefs,
    Typing.regionSuccessorVerdicts, Typing.blockSuccessorVerdicts,
    Typing.opSuccessorVerdicts, allVerdict, Verdict.and,
    residualExampleOp]

/-- Structural shape is inside the residual: one identity defined
twice with the same type, so typing coherence accepts, rejects
the residual projection while the port projection accepts. The
rejection is the named duplicate-definitions obligation's. -/
example :
    Satisfaction.instanceVerdict (fun _ => .unknown) []
        residualDuplicateDefinition.portProjection
        (residualExampleOp ⟨"example", "composite"⟩) = .accept ∧
      Satisfaction.instanceVerdict (fun _ => .unknown) []
        (residualDuplicateDefinition.residualProjection
          residualDuplicateContext .accept)
        (residualExampleOp ⟨"example", "composite"⟩) =
        .reject := by
  refine ⟨by decide, ?_⟩
  apply Satisfaction.instanceVerdict_reject_iff.mpr
  apply Or.inr; apply Or.inr
  apply Satisfaction.opVerdict_reject_iff.mpr
  apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
  apply Or.inr; apply Or.inr
  apply Definition.residualFormula_reject_of_mem
    (obligation := ⟨.duplicateDefinitions,
      ⟨"example", "composite"⟩,
      verdictFormula
        (if ([0, 0] : List ValueId).Nodup then .accept
         else .reject)⟩)
  · simp [Definition.residualObligations, structuralObligations,
      Graph.regionDefs, Graph.blockDefs, Graph.opDefs,
      residualDuplicateDefinition, residualExampleOp]
  · rw [eval_verdictFormula]
    decide

private def residualCyclicContext : DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩,
      ⟨[⟨"operand", .single, .top⟩],
       [⟨"result", .single, .top⟩], [], [], [], [], .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩, ⟨[]⟩⟩

private def residualCyclicDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         operands := [1],
         results := [(1, .ctor .type ⟨"builtin", "i32"⟩ [])] }]⟩]⟩⟩,
   "example"⟩

/-- Dominance is inside the residual: a use of a value at its own
definition point in an SSACFG region, which structural shape and
typing coherence accept, rejects the residual projection while
the port projection accepts. The rejection is the named
dominance-uses obligation's, under the visibility the dominance
judgment computes at that point. -/
example :
    Satisfaction.instanceVerdict (fun _ => .unknown) []
        residualCyclicDefinition.portProjection
        (residualExampleOp ⟨"example", "composite"⟩) = .accept ∧
      Satisfaction.instanceVerdict (fun _ => .unknown) []
        (residualCyclicDefinition.residualProjection
          residualCyclicContext .accept)
        (residualExampleOp ⟨"example", "composite"⟩) =
        .reject := by
  refine ⟨by decide, ?_⟩
  apply Satisfaction.instanceVerdict_reject_iff.mpr
  apply Or.inr; apply Or.inr
  apply Satisfaction.opVerdict_reject_iff.mpr
  apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
  apply Or.inr; apply Or.inr
  apply Definition.residualFormula_reject_of_mem
    (obligation := ⟨.dominanceUses, ⟨"example", "inner"⟩,
      verdictFormula (allVerdict (Dominance.useVerdicts []
        { residualExampleOp ⟨"example", "inner"⟩ with
          operands := [1],
          results := [(1, .ctor .type ⟨"builtin", "i32"⟩ [])] }))⟩)
  · simp [Definition.residualObligations, dominanceObligations,
      dominanceRegionObligations, dominanceSsaBlockObligations,
      mem_dominanceSsaOpsObligations, dominanceOpObligations,
      Dominance.visibleAt, Dominance.topLevelDefs,
      Dominance.dominates, Dominance.reachable, Dominance.edges,
      residualCyclicDefinition, residualExampleOp]
  · rw [eval_verdictFormula]
    decide

private def residualEntryContext : DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩,
      ⟨[], [], [], [], [], [⟨"succ", .single, .top⟩], .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩, ⟨[]⟩⟩

private def residualEntryDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         successors := [(0, [])] }]⟩]⟩⟩,
   "example"⟩

/-- Entry-predecessor discipline is inside the residual: a
successor edge back to the entry block rejects the residual
projection while the port projection accepts. The rejection is
the named entry-predecessor obligation's. -/
example :
    Satisfaction.instanceVerdict (fun _ => .unknown) []
        residualEntryDefinition.portProjection
        (residualExampleOp ⟨"example", "composite"⟩) = .accept ∧
      Satisfaction.instanceVerdict (fun _ => .unknown) []
        (residualEntryDefinition.residualProjection
          residualEntryContext .accept)
        (residualExampleOp ⟨"example", "composite"⟩) =
        .reject := by
  refine ⟨by decide, ?_⟩
  apply Satisfaction.instanceVerdict_reject_iff.mpr
  apply Or.inr; apply Or.inr
  apply Satisfaction.opVerdict_reject_iff.mpr
  apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
  apply Or.inr; apply Or.inr
  apply Definition.residualFormula_reject_of_mem
    (obligation := ⟨.entryPredecessor,
      ⟨"example", "composite"⟩,
      verdictFormula (WellFormed.entryPredecessorVerdict
        residualEntryDefinition.graph.body)⟩)
  · simp [Definition.residualObligations, regionObligations,
      residualEntryDefinition]
  · rw [eval_verdictFormula]
    simp [WellFormed.entryPredecessorVerdict, Dominance.edges,
      residualEntryDefinition, residualExampleOp]

/-- A summary recording absence of every trait whose obligation
the graph judgment checks, and of destination-style membership,
plus any extra claims: trait obligations then accept by
implication from known absence, as they do for a declaration
whose capture is complete. -/
private def residualAbsenceSummary
    (extra : List TraitClaim) : MechanismSummary :=
  ⟨extra ++
    [WellFormed.isolatedFromAboveTraitId,
     WellFormed.singleBlockTraitId,
     WellFormed.noRegionArgumentsTraitId,
     WellFormed.attrSizedOperandSegmentsTraitId,
     WellFormed.attrSizedResultSegmentsTraitId,
     WellFormed.sameVariadicOperandSizeTraitId,
     WellFormed.sameVariadicResultSizeTraitId,
     WellFormed.sameTypeOperandsTraitId,
     WellFormed.sameOperandsAndResultTypeTraitId,
     WellFormed.sameOperandsShapeTraitId,
     WellFormed.sameOperandsAndResultShapeTraitId,
     WellFormed.sameOperandsElementTypeTraitId,
     WellFormed.sameOperandsAndResultElementTypeTraitId,
     Elementwise.traitId,
     WellFormed.returnLikeTraitId,
     WellFormed.affineScopeTraitId,
     WellFormed.automaticAllocationScopeTraitId].map
      (fun id => ⟨id, .reject, "example"⟩),
   [⟨DestinationStyle.interfaceId, .declared, .reject,
     .unknown, .unknown, "example"⟩],
   .unknown "example", .unknown, []⟩

private def residualYieldContext : DeclarationContext :=
  ⟨⟨[⟨⟨"scf", "if"⟩,
      ⟨[], [⟨"result", .single, .top⟩], [], [],
       [⟨"region", .single, .ssacfg, .unconstrained, .top⟩],
       [], .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩,
     ⟨⟨"scf", "yield"⟩,
      ⟨[⟨"operand", .single, .top⟩], [], [], [], [], [],
       .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩,
   ⟨[⟨⟨"scf", "if"⟩, residualAbsenceSummary [], "example"⟩,
     ⟨⟨"scf", "yield"⟩,
      residualAbsenceSummary
        [⟨WellFormed.terminatorTraitId, .accept, "example"⟩],
      "example"⟩]⟩⟩

private def residualYieldDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[(0, .ctor .type ⟨"builtin", "f32"⟩ [])], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"scf", "if"⟩ with
         results := [(1, .ctor .type ⟨"builtin", "i32"⟩ [])],
         regions := [⟨.ssacfg, [⟨1, [],
           [{ residualExampleOp ⟨"scf", "yield"⟩ with
              operands := [0] }]⟩]⟩] }]⟩]⟩⟩,
   "example"⟩

/-- Yield forwarding is inside the residual: a yield forwarding
a value whose type mismatches the parent result rejects the
residual projection while the port projection accepts. The
rejection is the named per-edge forwarding obligation's —
parent, region index, dropped count, and target are in its
kind — not a graph-level yield leaf. -/
example :
    Satisfaction.instanceVerdict (fun _ => .unknown)
        [(0, .ctor .type ⟨"builtin", "f32"⟩ [])]
        residualYieldDefinition.portProjection
        { residualExampleOp ⟨"example", "composite"⟩ with
          operands := [0] } = .accept ∧
      Satisfaction.instanceVerdict (fun _ => .unknown)
        [(0, .ctor .type ⟨"builtin", "f32"⟩ [])]
        (residualYieldDefinition.residualProjection
          residualYieldContext .accept)
        { residualExampleOp ⟨"example", "composite"⟩ with
          operands := [0] } = .reject := by
  constructor
  · apply Satisfaction.instanceVerdict_accept_iff.mpr
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    apply Satisfaction.opVerdict_accept_iff.mpr
    refine ⟨?_, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
    simp [Satisfaction.segmentedPortsVerdict,
      Definition.portProjection, Definition.boundaryPorts,
      residualYieldDefinition, residualExampleOp,
      Satisfaction.portsVerdict, Satisfaction.portCheck,
      slotBindingVerdicts, bindingsVerdict, Verdict.unanimous,
      Formula.eval,
      Satisfaction.termVerdict, Satisfaction.selfEnv,
      Satisfaction.selfVar, Typing.typeOf?, allVerdict,
      Verdict.and, Term.subst, Term.isGround, Term.beq,
      Term.beqList]
  · apply Satisfaction.instanceVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr
    apply Satisfaction.opVerdict_reject_iff.mpr
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    apply Or.inr; apply Or.inr
    apply Definition.residualFormula_reject_of_mem
      (obligation :=
        ⟨.yieldForwarding (some ⟨"scf", "if"⟩) 0 0
            .parentResults, ⟨"scf", "yield"⟩,
          verdictFormula (Yield.yieldVerdict
            [(0, .ctor .type ⟨"builtin", "f32"⟩ []),
             (1, .ctor .type ⟨"builtin", "i32"⟩ [])]
            [(1, .ctor .type ⟨"builtin", "i32"⟩ [])] [0])⟩)
    · simp [Definition.residualObligations, yieldObligations,
        yieldRegionObligations, yieldBlockObligations,
        yieldOpObligations, yieldRegionsObligations,
        yieldEdgeObligations, Yield.defaultRegistry,
        Yield.Edge.matches, Yield.resolveTarget,
        residualYieldDefinition, residualExampleOp,
        Typing.regionTypedDefs, Typing.blockTypedDefs,
        Typing.opTypedDefs]
    · rw [eval_verdictFormula]
      simp [Yield.yieldVerdict, Typing.typeMatchVerdict,
        Typing.typeOf?, allVerdict, Verdict.and, Term.beq,
        Term.beqList, Term.isGround]

/-- An undetermined forwarding target stays undecided in the
residual: a declared edge into a sibling region the parent
does not have contributes an `unknown` obligation, neither
skipped into acceptance nor manufactured into rejection. -/
example :
    (andFormula ((yieldEdgeObligations []
        (some (residualExampleOp ⟨"scf", "while"⟩)) 0
        ⟨some ⟨"scf", "while"⟩, some 0, ⟨"scf", "condition"⟩,
          1, [.regionEntry 1], "example"⟩
        { residualExampleOp ⟨"scf", "condition"⟩ with
          operands := [0] }).map
        ResidualObligation.formula)).eval (fun _ => none)
        (fun _ => .accept) = .unknown := by
  rw [yieldEdgeObligations_eval]
  simp [Yield.edgeVerdict, Yield.resolveTarget,
    residualExampleOp, allVerdict, Verdict.and]

private def residualBoundaryContext : DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩,
      ⟨[⟨"operand", .single,
         .eq (.var Satisfaction.selfVar)
           (.ctor .type ⟨"builtin", "i32"⟩ [])⟩],
       [], [], [], [], [], .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩,
   ⟨[]⟩⟩

private def residualBoundaryDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[(0, .var 1)], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         operands := [0] }]⟩]⟩⟩,
   "example"⟩

/-- Boundary parameterization decides what ground carriage
leaves undecided: the boundary type is a variable, so the
internal operand obligation is `unknown` at the declared
boundary; assigning the boundary variable the type the
internal constraint requires accepts that obligation, and
assigning a different ground type rejects it. The assignment
is the boundary instance's, not the oracle's. -/
example :
    let obligation : Term → ResidualObligation := fun term =>
      ⟨.operandSlots, ⟨"example", "inner"⟩,
       segmentedPortsResidual
         ⟨[⟨"operand", .single,
            .eq (.var Satisfaction.selfVar)
              (.ctor .type ⟨"builtin", "i32"⟩ [])⟩],
          [], [], [], [], [], .top⟩
         "operandSegmentSizes"
         [⟨"operand", .single,
           .eq (.var Satisfaction.selfVar)
             (.ctor .type ⟨"builtin", "i32"⟩ [])⟩]
         [some term]
         { residualExampleOp ⟨"example", "inner"⟩ with
           operands := [0] }⟩
    obligation (.var 1) ∈
        residualBoundaryDefinition.residualObligations
          residualBoundaryContext .accept ∧
      (obligation (.var 1)).formula.eval (fun _ => none)
          (fun _ => .unknown) = .unknown ∧
      obligation (.ctor .type ⟨"builtin", "i32"⟩ []) ∈
        residualBoundaryDefinition.residualObligationsAt
          residualBoundaryContext .accept
          (fun v => if v = 1 then
            some (.ctor .type ⟨"builtin", "i32"⟩ []) else none) ∧
      (obligation (.ctor .type ⟨"builtin", "i32"⟩ [])).formula.eval
          (fun _ => none) (fun _ => .unknown) = .accept ∧
      obligation (.ctor .type ⟨"builtin", "i64"⟩ []) ∈
        residualBoundaryDefinition.residualObligationsAt
          residualBoundaryContext .accept
          (fun v => if v = 1 then
            some (.ctor .type ⟨"builtin", "i64"⟩ []) else none) ∧
      (obligation (.ctor .type ⟨"builtin", "i64"⟩ [])).formula.eval
          (fun _ => none) (fun _ => .unknown) = .reject := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Definition.residualObligationsAt,
      Definition.instantiate, Definition.restrictedAssignment,
      Definition.boundaryVars, Term.vars,
      Definition.residualObligations, regionObligations,
      blockObligations, opObligationsDeep_eq, opObligations,
      residualBoundaryDefinition, residualBoundaryContext,
      Environment.lookup, residualExampleOp,
      Region.instantiateTerms, Block.instantiateTerms,
      Operation.instantiateTerms, Term.subst,
      segmentedPortsResidual, bindingResidual,
      slotBindingFormulas, portFormula, Formula.instantiate,
      Formula.eval, Term.isGround, Term.beq, Term.beqList,
      Typing.typeOf?, Typing.regionTypedDefs,
      Typing.blockTypedDefs, Typing.opTypedDefs,
      Satisfaction.selfEnv, Satisfaction.selfVar,
      andFormula, Verdict.and]

private def residualInternalDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[(1, .var 1)], []⟩,
    ⟨.ssacfg, [⟨0, [(0, .var 2)],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         operands := [0] }]⟩]⟩⟩,
   "example"⟩

/-- Internal variables are retained named and existential: the
body variable is not a boundary variable, ground carriage
leaves its operand obligation `unknown`, a boundary assignment
cannot decide it, and an internal witness decides it in both
directions. Simultaneous substitution does not capture: a
boundary term mentioning the internal variable is inserted
verbatim while the body's own occurrence takes the witness. -/
example :
    residualInternalDefinition.boundaryVars = [1] ∧
      residualInternalDefinition.internalVars = [2] ∧
      (let obligation : Term → ResidualObligation := fun term =>
        ⟨.operandSlots, ⟨"example", "inner"⟩,
         segmentedPortsResidual
           ⟨[⟨"operand", .single,
              .eq (.var Satisfaction.selfVar)
                (.ctor .type ⟨"builtin", "i32"⟩ [])⟩],
            [], [], [], [], [], .top⟩
           "operandSegmentSizes"
           [⟨"operand", .single,
             .eq (.var Satisfaction.selfVar)
               (.ctor .type ⟨"builtin", "i32"⟩ [])⟩]
           [some term]
           { residualExampleOp ⟨"example", "inner"⟩ with
             operands := [0] }⟩
       obligation (.var 2) ∈
           residualInternalDefinition.residualObligations
             residualBoundaryContext .accept ∧
         (obligation (.var 2)).formula.eval (fun _ => none)
             (fun _ => .unknown) = .unknown ∧
         obligation (.var 2) ∈
           residualInternalDefinition.residualObligationsAt
             residualBoundaryContext .accept
             (fun v => if v = 2 then
               some (.ctor .type ⟨"builtin", "i32"⟩ [])
             else none) ∧
         obligation (.ctor .type ⟨"builtin", "i32"⟩ []) ∈
           residualInternalDefinition.residualObligationsAtWith
             residualBoundaryContext .accept (fun _ => none)
             (fun v => if v = 2 then
               some (.ctor .type ⟨"builtin", "i32"⟩ [])
             else none) ∧
         (obligation (.ctor .type ⟨"builtin", "i32"⟩ [])).formula.eval
             (fun _ => none) (fun _ => .unknown) = .accept ∧
         obligation (.ctor .type ⟨"builtin", "i64"⟩ []) ∈
           residualInternalDefinition.residualObligationsAtWith
             residualBoundaryContext .accept (fun _ => none)
             (fun v => if v = 2 then
               some (.ctor .type ⟨"builtin", "i64"⟩ [])
             else none) ∧
         (obligation (.ctor .type ⟨"builtin", "i64"⟩ [])).formula.eval
             (fun _ => none) (fun _ => .unknown) = .reject) ∧
      Term.subst
          (residualInternalDefinition.combinedAssignment
            (fun v => if v = 1 then some (.var 2) else none)
            (fun v => if v = 2 then
              some (.ctor .type ⟨"builtin", "i32"⟩ [])
            else none))
          (.var 1) = .var 2 ∧
      Term.subst
          (residualInternalDefinition.combinedAssignment
            (fun v => if v = 1 then some (.var 2) else none)
            (fun v => if v = 2 then
              some (.ctor .type ⟨"builtin", "i32"⟩ [])
            else none))
          (.var 2) = .ctor .type ⟨"builtin", "i32"⟩ [] := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Definition.residualObligationsAtWith,
      Definition.instantiateWith, Definition.combinedAssignment,
      Definition.residualObligationsAt,
      Definition.instantiate, Definition.restrictedAssignment,
      Definition.boundaryVars, Definition.internalVars,
      Definition.bodyVars, Term.vars,
      Definition.residualObligations, regionObligations,
      blockObligations, opObligationsDeep_eq, opObligations,
      residualInternalDefinition, residualBoundaryContext,
      Environment.lookup, residualExampleOp,
      Region.instantiateTerms, Block.instantiateTerms,
      Operation.instantiateTerms, Region.carriedTerms,
      Block.carriedTerms, Operation.carriedTerms, Term.subst,
      segmentedPortsResidual, bindingResidual,
      slotBindingFormulas, portFormula, Formula.instantiate,
      Formula.eval, Term.isGround, Term.beq, Term.beqList,
      Typing.typeOf?, Typing.regionTypedDefs,
      Typing.blockTypedDefs, Typing.opTypedDefs,
      Satisfaction.selfEnv, Satisfaction.selfVar,
      andFormula, Verdict.and]

private def residualTotalContext : DeclarationContext :=
  ⟨⟨[⟨⟨"example", "inner"⟩,
      ⟨[], [],
       [⟨"a", ⟨false, none⟩,
         .eq (.var Satisfaction.selfVar)
           (.ctor .type ⟨"builtin", "i32"⟩ [])⟩,
        ⟨"b", ⟨false, none⟩,
         .eq (.var Satisfaction.selfVar)
           (.ctor .type ⟨"builtin", "i64"⟩ [])⟩],
       [], [], [], .top⟩,
      "example", ⟨.exact, .modeled⟩, none, none, none⟩]⟩,
   ⟨[]⟩⟩

private def residualTotalDefinition : Definition :=
  ⟨⟨"example", "composite"⟩,
   ⟨⟨[], []⟩,
    ⟨.ssacfg, [⟨0, [],
      [{ residualExampleOp ⟨"example", "inner"⟩ with
         properties := [("a", .var 2), ("b", .var 2)] }]⟩]⟩⟩,
   "example"⟩

/-- Total universal rejection for re-derivation itself: one
internal variable constrained to two different ground terms
rejects under every total witness, while the empty partial
witness leaves its named property-values obligation undecided
— the same strictness the record-level example above proves
for universal rejection itself. The principal semantics is
the total one; the partial side is its one-sided
approximation, not its equivalent. -/
example :
    residualTotalDefinition.internalVars = [2] ∧
      residualTotalDefinition.residualAllRejectTotalAt
          residualTotalContext .accept (fun _ => none)
          (fun _ => .unknown) ∧
      (attrResidual
          [⟨"a", ⟨false, none⟩,
            .eq (.var Satisfaction.selfVar)
              (.ctor .type ⟨"builtin", "i32"⟩ [])⟩,
           ⟨"b", ⟨false, none⟩,
            .eq (.var Satisfaction.selfVar)
              (.ctor .type ⟨"builtin", "i64"⟩ [])⟩]
          [("a", .var 2), ("b", .var 2)]).eval (fun _ => none)
            (fun _ => .unknown) = .unknown := by
  refine ⟨by
    simp only [Definition.internalVars, Definition.bodyVars,
      Definition.boundaryVars, residualTotalDefinition,
      residualExampleOp, Region.carriedTerms,
      Block.carriedTerms, Operation.carriedTerms,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.mem_cons, List.not_mem_nil,
      or_false, decide_true, if_true, List.filter_nil]
    decide,
    ?_, ?_⟩
  · intro witness htotal
    have hmem2 : 2 ∈ residualTotalDefinition.internalVars := by
      simp only [Definition.internalVars, Definition.bodyVars,
        Definition.boundaryVars, residualTotalDefinition,
        residualExampleOp, Region.carriedTerms,
        Block.carriedTerms, Operation.carriedTerms,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.filter_cons, List.mem_cons, List.not_mem_nil,
        or_false, decide_true, if_true, List.filter_nil]
      decide
    have herase : 2 ∈ [2, 2].eraseDup := by decide
    obtain ⟨t, ht, hground⟩ := htotal 2 hmem2
    apply Definition.residualFormula_reject_of_mem
      (obligation :=
        ⟨.propertyValues, ⟨"example", "inner"⟩,
         attrResidual
           [⟨"a", ⟨false, none⟩,
             .eq (.var Satisfaction.selfVar)
               (.ctor .type ⟨"builtin", "i32"⟩ [])⟩,
            ⟨"b", ⟨false, none⟩,
             .eq (.var Satisfaction.selfVar)
               (.ctor .type ⟨"builtin", "i64"⟩ [])⟩]
           [("a", t), ("b", t)]⟩)
    · simp [Definition.residualObligations,
        Definition.instantiateWith,
        Definition.combinedAssignment,
        Definition.internalVars, Definition.bodyVars,
        Definition.boundaryVars, regionObligations,
        blockObligations, opObligationsDeep_eq, opObligations,
        residualTotalDefinition, residualTotalContext,
        Environment.lookup, residualExampleOp,
        Region.instantiateTerms, Block.instantiateTerms,
        Operation.instantiateTerms, Region.carriedTerms,
        Block.carriedTerms, Operation.carriedTerms, Term.vars,
        Term.subst, ht, hmem2, herase]
    · rw [eval_attrResidual]
      by_cases h32 : t =
          .ctor .type ⟨"builtin", "i32"⟩ []
      · subst h32
        simp [Satisfaction.attrValuesVerdict,
          Satisfaction.termVerdict, Formula.eval,
          Satisfaction.selfEnv, Satisfaction.selfVar,
          Term.subst, Term.isGround, Term.beq, Term.beqList,
          allVerdict, Verdict.and]
      · have hbeq : t.beq
            (.ctor .type ⟨"builtin", "i32"⟩ []) = false := by
          by_contra hb
          simp only [Bool.not_eq_false] at hb
          exact h32 (Term.beq_eq hb)
        simp [Satisfaction.attrValuesVerdict,
          Satisfaction.termVerdict, Formula.eval,
          Satisfaction.selfEnv, Satisfaction.selfVar,
          Term.subst, hground, hbeq, Term.isGround,
          allVerdict, Verdict.and]
  · rw [eval_attrResidual]
    simp [Satisfaction.attrValuesVerdict,
      Satisfaction.termVerdict, Formula.eval,
      Satisfaction.selfEnv, Satisfaction.selfVar, Term.subst,
      Term.isGround, allVerdict, Verdict.and]

#print axioms Definition.instantiate_none
#print axioms Definition.mem_internalVars
#print axioms Definition.instantiateWith_none_witness
#print axioms Definition.instantiateWith_witness_ext
#print axioms Definition.residualExistsAcceptsAt_of_formulaAt_accept
#print axioms Definition.residualFormulaAt_reject_of_allRejectAt
#print axioms Definition.not_allRejectAt_of_existsAcceptsAt
#print axioms Definition.residualObligationsAt_none
#print axioms Definition.residualFormulaAt_reject_of_mem
#print axioms Definition.residualFormulaAt_accept_of_forall
#print axioms eval_unknownFormula
#print axioms eval_verdictFormula
#print axioms conformanceObligations_eval
#print axioms Formula.eval_instantiate
#print axioms slotBindingFormulas_eval
#print axioms bindingResidual_eval
#print axioms bindingResidual_reject_iff
#print axioms bindingResidual_accept_of_bindingsVerdict
#print axioms eval_attrResidual
#print axioms segmentedPortsResidual_accept_of
#print axioms segmentedPortsResidual_reject_iff
/-- The structured-operation component of the trait family does
not preserve decided values wholesale: a memoized-indexing-maps
cache carried as an unresolved variable is malformed and
rejects, while a witness assigning the empty cache accepts.
Decided-value preservation for the trait family therefore
cannot be stated over the whole conjunction; the structured
component is a named gap, and the remaining components must be
identified separately rather than by a blanket claim. -/
theorem linalgObligation_decided_not_preserved :
    ∃ (structured : Option Linalg.DeclSemantics)
      (types : List (ValueId × Term)) (op : Operation)
      (env : BoundaryAssignment),
      Linalg.obligationVerdict structured types op = .reject ∧
        Linalg.obligationVerdict structured types
          (op.instantiateTerms env) = .accept :=
  ⟨some (Linalg.DeclSemantics.mk [] [] [] []), [],
    Operation.mk ⟨"linalg", "generic"⟩ [] [] [] []
      [("linalg.memoized_indexing_maps", Term.var 0)]
      [] [Region.mk .ssacfg [Block.mk 0 [] []]],
    fun n => if n = 0 then some (Term.ctor .attr ⟨"builtin", "array"⟩ []) else none,
    by decide, by
      simp [Operation.instantiateTerms,
        Region.instantiateTerms, Block.instantiateTerms,
        Term.subst, Linalg.obligationVerdict,
        Linalg.instanceSemantics, Linalg.declInstanceVerdict,
        Linalg.memoizedVerdict, Linalg.attrOf,
        Linalg.declVerdict, Linalg.regionVerdict,
        Linalg.pureVerdict, Linalg.typeVarVerdict,
        Linalg.derivedMaps, Linalg.arrayElems]
      decide⟩

#print axioms typingObligations_eval
#print axioms structuralObligations_eval_eq_of_ne_unknown
#print axioms dominanceObligations_eval_eq_of_ne_unknown
#print axioms regionObligations_eval_accept_of_regionVerdict
#print axioms Definition.residualProjection_refines_projection
#print axioms traitObligations_eval
#print axioms Definition.use_refines_residualProjection
#print axioms yieldEdgeObligations_eval
#print axioms yieldRegionObligations_eval
#print axioms yieldObligations_eval
#print axioms Formula.eval_substVar
#print axioms obligations_eliminateEqVar_boundaryEquiv
#print axioms eliminateObligations_not_mem_vars
#print axioms Definition.principalResidual_eliminateEqVar_equiv
#print axioms Definition.residualExistsAcceptsAt_of_totalAt
#print axioms Definition.residualAllRejectTotalAt_of_allRejectAt
#print axioms Definition.not_allRejectTotalAt_of_existsAcceptsTotalAt
#print axioms obligationsExistsAcceptsPartial_of_total
#print axioms obligationsAllRejectTotal_of_partial
#print axioms Definition.principalResidual_eliminateEqVar_total
#print axioms eval_unknownFormula_env
#print axioms eval_verdictFormula_env
#print axioms Formula.eval_ext_of_agree_vars
#print axioms Formula.eval_instantiate_env
#print axioms Formula.instantiate_presented_eq_rederived
#print axioms attrResidual_presented_eq_rederived
#print axioms portFormula_presented_eq_rederived
#print axioms bindingResidual_eval_env
#print axioms bindingResidual_presented_eq_rederived
#print axioms wholeOp_presented_eq_rederived
#print axioms groundObligation_presented_eq_frozen
#print axioms segmentedPortsResidual_presented_eq_rederived
#print axioms segmentedCountResidual_presented_eq_rederived
#print axioms segmentedPortsResidual_rederived_of_presented_decided
#print axioms segmentedCountVerdict_instantiateTerms_of_decided
#print axioms conformanceVerdictWith_instantiateTerms_of_decided
#print axioms conformanceVerdictWith_instantiateTerms_eq_of_invariant
#print axioms regionShapeObligations_instantiateTerms
#print axioms structuralObligations_instantiate
#print axioms dominanceObligations_instantiate
#print axioms entryPredecessorVerdict_instantiateTerms
#print axioms blockVerdict_instantiateTerms
#print axioms regionKindsVerdict_instantiateTerms
#print axioms contextWellFormedObligation_instantiate
#print axioms typingGraphVerdict_instantiate_of_decided
#print axioms yieldGraphVerdict_instantiate_of_decided
#print axioms linalgObligation_decided_not_preserved
#print axioms segmentSizesVerdict_instantiateTerms_of_decided
#print axioms allSameTypesVerdict_substCarried_of_decided
#print axioms elementwiseVerdict_substCarried_of_decided
#print axioms opTokenVerdict_instantiateTerms_of_decided
#print axioms shapedVerdict_decided_not_preserved
#print axioms destinationStyle_decided_not_preserved
#print axioms allMatchObligations_instantiateTerms_of_ground
#print axioms destinationStyleObligation_instantiateTerms_of_ground
#print axioms traitObligationsVerdict_split
#print axioms traitComponentsExceptStructured_preserved

/-! ## Renaming apart from use-site names

Variable identities are natural numbers in one namespace: the
self variable of a declared constraint, boundary variables,
retained internal variables, and use-site names all draw from
it, so a presentation environment assigning use-site names can
decide a declared parameter or a retained variable it was never
meant to reach. That capture is what the silence hypotheses
above exclude by assumption. Renaming discharges it by
construction: a uniform shift moves every variable of the
derived record — declared parameters, boundary variables, and
retained internal variables alike — above a bound the use site
supplies, and a use-site environment assigning only names
below that bound is then silent on the renamed record not by
hypothesis but by disjointness of names. The shift is uniform,
so the self variable is renamed with everything else and the
binding site instantiates at the renamed self name
(`Formula.instantiateAt`); fixing the self variable while
shifting the rest would leave a retained variable named by the
self identity still colliding with it. Renaming changes names,
not verdicts: evaluation of a renamed formula under an
environment is evaluation of the original under the environment
composed with the renaming, in all three values. What renaming
does not yet do is commute with derivation: the renamed record
is derived first and renamed after, and identifying it with the
record derived from a renamed definition remains named. -/

/-- Rename a term's variables. Constructor identity, sort, and
literal content are untouched; renaming is hygiene, not
substitution of values. -/
def Term.rename (ρ : Nat → Nat) : Term → Term
  | .ctor s id params => .ctor s id (params.map (Term.rename ρ))
  | .var v => .var (ρ v)
  | .int n => .int n
  | .str s => .str s

/-- Rename a formula's variables. Opaque predicates are
unchanged: their dependency scope is recorded data, not a term
occurrence, exactly as under substitution. -/
def Formula.rename (ρ : Nat → Nat) : Formula → Formula
  | .top => .top
  | .bot => .bot
  | .eq lhs rhs => .eq (lhs.rename ρ) (rhs.rename ρ)
  | .check pred arg => .check pred (arg.rename ρ)
  | .opaque pred => .opaque pred
  | .and lhs rhs => .and (lhs.rename ρ) (rhs.rename ρ)
  | .or lhs rhs => .or (lhs.rename ρ) (rhs.rename ρ)
  | .not inner => .not (inner.rename ρ)
  | .agree lhs rhs => .agree (lhs.rename ρ) (rhs.rename ρ)

mutual

/-- Renaming neither grounds nor ungrounds a term. -/
theorem Term.isGround_rename (ρ : Nat → Nat) :
    ∀ t : Term, (t.rename ρ).isGround = t.isGround
  | .ctor _ _ ps => by
      simp only [Term.rename, Term.isGround]
      exact Term.isGround_rename_list ρ ps
  | .var _ => by simp [Term.rename, Term.isGround]
  | .int _ => by simp [Term.rename, Term.isGround]
  | .str _ => by simp [Term.rename, Term.isGround]

theorem Term.isGround_rename_list (ρ : Nat → Nat) :
    ∀ ps : List Term,
      (ps.map (Term.rename ρ)).all Term.isGround =
        ps.all Term.isGround
  | [] => rfl
  | p :: ps => by
      simp [Term.isGround_rename ρ p,
        Term.isGround_rename_list ρ ps]

end

mutual

/-- The variables of a renamed term are exactly the renamed
variables of the original: renaming invents no variable and
drops none. -/
theorem Term.mem_vars_rename {ρ : Nat → Nat} {w : Nat} :
    ∀ {t : Term},
      w ∈ (t.rename ρ).vars ↔ ∃ v ∈ t.vars, ρ v = w
  | .ctor _ _ ps => by
      simp only [Term.rename, Term.vars]
      exact Term.mem_vars_rename_list ps
  | .var v => by
      simp [Term.rename, Term.vars, eq_comm]
  | .int _ => by simp [Term.rename, Term.vars]
  | .str _ => by simp [Term.rename, Term.vars]

theorem Term.mem_vars_rename_list {ρ : Nat → Nat} {w : Nat} :
    ∀ ps : List Term,
      w ∈ Term.varsList (ps.map (Term.rename ρ)) ↔
        ∃ v ∈ Term.varsList ps, ρ v = w
  | [] => by simp [Term.varsList]
  | p :: ps => by
      simp only [List.map_cons, Term.varsList,
        List.mem_append, Term.mem_vars_rename,
        Term.mem_vars_rename_list ps]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨v, Or.inl hv, rfl⟩
        · exact ⟨v, Or.inr hv, rfl⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩

end

/-- The variables of a renamed formula are exactly the renamed
variables of the original. -/
theorem Formula.mem_vars_rename {ρ : Nat → Nat} {w : Nat} :
    ∀ {f : Formula},
      w ∈ (f.rename ρ).vars ↔ ∃ v ∈ f.vars, ρ v = w := by
  intro f
  induction f with
  | top => simp [Formula.rename, Formula.vars]
  | bot => simp [Formula.rename, Formula.vars]
  | eq lhs rhs =>
      simp only [Formula.rename, Formula.vars,
        List.mem_append, Term.mem_vars_rename]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨v, Or.inl hv, rfl⟩
        · exact ⟨v, Or.inr hv, rfl⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
  | check pred arg =>
      simp [Formula.rename, Formula.vars, Term.mem_vars_rename]
  | «opaque» pred => simp [Formula.rename, Formula.vars]
  | «and» lhs rhs ihl ihr =>
      simp only [Formula.rename, Formula.vars,
        List.mem_append, ihl, ihr]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨v, Or.inl hv, rfl⟩
        · exact ⟨v, Or.inr hv, rfl⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
  | «or» lhs rhs ihl ihr =>
      simp only [Formula.rename, Formula.vars,
        List.mem_append, ihl, ihr]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨v, Or.inl hv, rfl⟩
        · exact ⟨v, Or.inr hv, rfl⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
  | «not» inner ih =>
      simp [Formula.rename, Formula.vars, ih]
  | agree lhs rhs ihl ihr =>
      simp only [Formula.rename, Formula.vars,
        List.mem_append, ihl, ihr]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨v, Or.inl hv, rfl⟩
        · exact ⟨v, Or.inr hv, rfl⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩

mutual

/-- Substituting into a renamed term grounds it exactly when
substituting the composed environment into the original does:
an unbound renamed variable and its unbound original are both
non-ground, under different names. -/
theorem Term.isGround_subst_rename (ρ : Nat → Nat)
    (env : Nat → Option Term) :
    ∀ t : Term,
      ((t.rename ρ).subst env).isGround =
        (t.subst (fun v => env (ρ v))).isGround
  | .ctor _ _ ps => by
      simp only [Term.rename, Term.subst, Term.isGround,
        List.map_map]
      exact Term.isGround_subst_rename_list ρ env ps
  | .var v => by
      simp only [Term.rename, Term.subst]
      cases env (ρ v) with
      | none => simp [Term.isGround]
      | some t => rfl
  | .int _ => by simp [Term.rename, Term.subst, Term.isGround]
  | .str _ => by simp [Term.rename, Term.subst, Term.isGround]

theorem Term.isGround_subst_rename_list (ρ : Nat → Nat)
    (env : Nat → Option Term) :
    ∀ ps : List Term,
      (ps.map (fun t => (t.rename ρ).subst env)).all
          Term.isGround =
        (ps.map (Term.subst (fun v => env (ρ v)))).all
          Term.isGround
  | [] => rfl
  | p :: ps => by
      simp [Term.isGround_subst_rename ρ env p,
        Term.isGround_subst_rename_list ρ env ps]

end

mutual

/-- When substitution grounds a renamed term, the substituted
term is the original substituted by the composed environment:
no unbound variable survives to carry its renamed name, so the
two results are one term, not merely equally ground. -/
theorem Term.subst_rename_eq_of_ground (ρ : Nat → Nat)
    (env : Nat → Option Term) :
    ∀ {t : Term},
      ((t.rename ρ).subst env).isGround = true →
      (t.rename ρ).subst env =
        t.subst (fun v => env (ρ v))
  | .ctor s id ps, h => by
      simp only [Term.rename, Term.subst, Term.isGround,
        List.map_map] at h ⊢
      congr 1
      exact Term.subst_rename_eq_of_ground_list ρ env ps h
  | .var v, h => by
      simp only [Term.rename, Term.subst] at h ⊢
      cases henv : env (ρ v) with
      | none => simp [henv, Term.isGround] at h
      | some t => simp [henv]
  | .int _, _ => by simp [Term.rename, Term.subst]
  | .str _, _ => by simp [Term.rename, Term.subst]

theorem Term.subst_rename_eq_of_ground_list (ρ : Nat → Nat)
    (env : Nat → Option Term) :
    ∀ (ps : List Term),
      (ps.map (fun t => (t.rename ρ).subst env)).all
          Term.isGround = true →
      ps.map (fun t => (t.rename ρ).subst env) =
        ps.map (Term.subst (fun v => env (ρ v)))
  | [], _ => rfl
  | p :: ps, h => by
      simp only [List.map_cons, List.all_cons,
        Bool.and_eq_true] at h ⊢
      rw [Term.subst_rename_eq_of_ground ρ env h.1,
        Term.subst_rename_eq_of_ground_list ρ env ps h.2]

end

/-- Renaming changes names, not verdicts: a renamed formula
under an environment evaluates as the original under the
environment composed with the renaming, in all three values.
No injectivity is needed; a renaming that identifies variables
identifies their readings on both sides alike. -/
theorem Formula.eval_rename (ρ : Nat → Nat)
    (env : Nat → Option Term) (oracle : Oracle) :
    ∀ f : Formula,
      (f.rename ρ).eval env oracle =
        f.eval (fun v => env (ρ v)) oracle := by
  intro f
  induction f with
  | top => rfl
  | bot => rfl
  | eq lhs rhs =>
      simp only [Formula.rename, Formula.eval]
      rw [← Term.isGround_subst_rename ρ env lhs,
        ← Term.isGround_subst_rename ρ env rhs]
      by_cases hl : ((lhs.rename ρ).subst env).isGround = true
      · by_cases hr : ((rhs.rename ρ).subst env).isGround = true
        · rw [Term.subst_rename_eq_of_ground ρ env hl,
            Term.subst_rename_eq_of_ground ρ env hr]
        · simp [hl, hr]
      · simp [hl]
  | check pred arg =>
      simp only [Formula.rename, Formula.eval]
      rw [← Term.isGround_subst_rename ρ env arg]
      by_cases h : ((arg.rename ρ).subst env).isGround = true
      · rw [Term.subst_rename_eq_of_ground ρ env h]
      · simp [h]
  | «opaque» pred => rfl
  | «and» lhs rhs ihl ihr =>
      simp [Formula.rename, Formula.eval, ihl, ihr]
  | «or» lhs rhs ihl ihr =>
      simp [Formula.rename, Formula.eval, ihl, ihr]
  | «not» inner ih =>
      simp [Formula.rename, Formula.eval, ih]
  | agree lhs rhs ihl ihr =>
      simp [Formula.rename, Formula.eval, ihl, ihr]

/-- Instantiate a constraint at a named self variable: the
binding site names the self identity it binds, so a renamed
constraint is instantiated at its renamed self name rather than
at the unrenamed convention. -/
def Formula.instantiateAt (s : Nat) (term : Term)
    (f : Formula) : Formula :=
  f.substVar s term

/-- Instantiation at the conventional self variable is the
existing instantiation: the named form generalizes it, it does
not replace it. -/
theorem Formula.instantiateAt_selfVar (term : Term) :
    ∀ f : Formula,
      f.instantiateAt Satisfaction.selfVar term =
        f.instantiate term := by
  intro f
  induction f with
  | top => rfl
  | bot => rfl
  | eq lhs rhs => rfl
  | check pred arg => rfl
  | «opaque» pred => rfl
  | «and» lhs rhs ihl ihr =>
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.instantiate]
      rw [← ihl, ← ihr]
      rfl
  | «or» lhs rhs ihl ihr =>
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.instantiate]
      rw [← ihl, ← ihr]
      rfl
  | «not» inner ih =>
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.instantiate]
      rw [← ih]
      rfl
  | agree lhs rhs ihl ihr =>
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.instantiate]
      rw [← ihl, ← ihr]
      rfl

/-- Silence on a constraint's parameters beyond its named self
variable identifies presented and re-derived checks, at any
self name: the existing identification is the conventional-name
instance. -/
theorem Formula.instantiateAt_presented_eq_rederived
    {s : Nat} {env : Nat → Option Term} {oracle : Oracle}
    {constraint : Formula} {term : Term}
    (hsilent : ∀ v ∈ constraint.vars, v ≠ s → env v = none) :
    (constraint.instantiateAt s term).eval env oracle =
      (constraint.instantiateAt s (term.subst env)).eval
        (fun _ => none) oracle := by
  unfold Formula.instantiateAt
  rw [Formula.eval_substVar, Formula.eval_substVar]
  apply Formula.eval_ext_of_agree_vars
  intro v hv
  by_cases hself : v = s
  · subst hself
    simp [updateEnv, Term.subst_none]
  · rw [updateEnv_of_mem_ne hself, hsilent v hv hself]
    simp [updateEnv, hself]

/-- The uniform shift renaming variables apart from use-site
names below the bound: every renamed variable sits at or above
the bound, the self variable included. -/
def shiftApart (k : Nat) : Nat → Nat :=
  fun v => v + k

theorem shiftApart_injective (k : Nat) :
    Function.Injective (shiftApart k) := by
  intro a b h
  simp only [shiftApart] at h
  omega

/-- Silence discharged by construction: a constraint renamed
apart above the bound, instantiated at its renamed self name,
presented under an environment assigning only names at or
below the bound, agrees with its re-derived check. No silence
hypothesis on the constraint's parameters is assumed; the
renamed parameters sit strictly above the bound, where the
environment does not reach, and that disjointness is the whole
argument. The carried term is not renamed: it is the use
site's own term, and renaming the declared parameters apart
from it is exactly the hygiene at issue. -/
theorem Formula.instantiate_shiftApart_presented_eq_rederived
    {k : Nat} {env : Nat → Option Term} {oracle : Oracle}
    {constraint : Formula} {term : Term}
    (hsupport : ∀ w, k < w → env w = none) :
    ((constraint.rename (shiftApart k)).instantiateAt
        (shiftApart k Satisfaction.selfVar) term).eval
        env oracle =
      ((constraint.rename (shiftApart k)).instantiateAt
        (shiftApart k Satisfaction.selfVar)
        (term.subst env)).eval (fun _ => none) oracle := by
  apply Formula.instantiateAt_presented_eq_rederived
  intro w hw hwself
  obtain ⟨v, -, rfl⟩ := Formula.mem_vars_rename.mp hw
  apply hsupport
  simp only [shiftApart, Satisfaction.selfVar] at hwself ⊢
  omega

/-- A renamed formula under an environment assigning only names
below the bound evaluates as under the empty environment: the
use site cannot decide a renamed parameter or retained
variable, whatever it assigns its own names. The undecided
middle is preserved, not collapsed. -/
theorem Formula.eval_rename_shiftApart_of_support
    {k : Nat} {env : Nat → Option Term} {oracle : Oracle}
    (hsupport : ∀ w, k ≤ w → env w = none) (f : Formula) :
    (f.rename (shiftApart k)).eval env oracle =
      f.eval (fun _ => none) oracle := by
  rw [Formula.eval_rename]
  apply Formula.eval_ext_of_agree_vars
  intro v _
  exact hsupport (v + k) (by omega)

/-- Rename a port slot's constraint; name and arity are
structure, not variable occurrences. -/
def PortSlot.rename (ρ : Nat → Nat) (slot : PortSlot) :
    PortSlot :=
  { slot with constraint := slot.constraint.rename ρ }

/-- Rename an attribute slot's constraint; presence is
structure, and its default is recorded text, not a term. -/
def AttrSlot.rename (ρ : Nat → Nat) (slot : AttrSlot) :
    AttrSlot :=
  { slot with constraint := slot.constraint.rename ρ }

/-- Rename a region slot's constraint; kind and block-count
obligations are structure. -/
def RegionSlot.rename (ρ : Nat → Nat) (slot : RegionSlot) :
    RegionSlot :=
  { slot with constraint := slot.constraint.rename ρ }

/-- Rename a successor slot's constraint. -/
def SuccessorSlot.rename (ρ : Nat → Nat)
    (slot : SuccessorSlot) : SuccessorSlot :=
  { slot with constraint := slot.constraint.rename ρ }

/-- Rename every constraint a schema declares, slot by slot and
in its whole-operation formula. -/
def OpSchema.rename (ρ : Nat → Nat) (schema : OpSchema) :
    OpSchema where
  operands := schema.operands.map (PortSlot.rename ρ)
  results := schema.results.map (PortSlot.rename ρ)
  properties := schema.properties.map (AttrSlot.rename ρ)
  inherentAttrs := schema.inherentAttrs.map (AttrSlot.rename ρ)
  regions := schema.regions.map (RegionSlot.rename ρ)
  successors := schema.successors.map (SuccessorSlot.rename ρ)
  formula := schema.formula.rename ρ

/-- Rename an obligation's formula; its kind and operation
identity name its source and do not move. -/
def ResidualObligation.rename (ρ : Nat → Nat)
    (obligation : ResidualObligation) : ResidualObligation :=
  { obligation with
    formula := obligation.formula.rename ρ }

/-- The principal residual renamed apart from use-site names
below the bound: schema constraints, obligation formulas, and
retained internal variables shift uniformly, so no component
keeps a name the use site can reach. -/
def PrincipalResidual.renameApart (k : Nat)
    (record : PrincipalResidual) : PrincipalResidual where
  schema := record.schema.rename (shiftApart k)
  obligations :=
    record.obligations.map
      (ResidualObligation.rename (shiftApart k))
  internalVars := record.internalVars.map (shiftApart k)

/-- Retained internal variables of a renamed record sit at or
above the bound, disjoint from every use-site name below it:
a boundary assignment over use-site names cannot assign a
retained variable by name collision. -/
theorem PrincipalResidual.internalVars_renameApart_ge
    {k : Nat} {record : PrincipalResidual} {w : Nat}
    (h : w ∈ (record.renameApart k).internalVars) :
    k ≤ w := by
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
  simp [shiftApart]

/-- Every variable an obligation of a renamed record mentions
sits at or above the bound: presentation under a use-site
environment assigning only names below the bound is silent on
the whole record by disjointness, obligation by obligation. -/
theorem PrincipalResidual.obligation_vars_renameApart_ge
    {k : Nat} {record : PrincipalResidual}
    {obligation : ResidualObligation} {w : Nat}
    (hobligation :
      obligation ∈ (record.renameApart k).obligations)
    (hw : w ∈ obligation.formula.vars) :
    k ≤ w := by
  obtain ⟨original, -, rfl⟩ := List.mem_map.mp hobligation
  obtain ⟨v, -, rfl⟩ :=
    Formula.mem_vars_rename.mp hw
  simp [shiftApart]

mutual

/-- Renaming commutes with substituting a defining term, at the
renamed variable and with the renamed term, under the shift:
the variable substituted is the one named, before and after,
because the shift is injective. -/
theorem Term.rename_subst_varSubst_shift (k s : Nat)
    (u : Term) :
    ∀ t : Term,
      (t.subst (varSubst s u)).rename (shiftApart k) =
        (t.rename (shiftApart k)).subst
          (varSubst (shiftApart k s) (u.rename (shiftApart k)))
  | .ctor sort id ps => by
      simp only [Term.subst, Term.rename]
      congr 1
      exact Term.rename_subst_varSubst_shift_list k s u ps
  | .var v => by
      by_cases hv : v = s
      · subst hv
        simp [Term.subst, Term.rename, varSubst]
      · have hne : shiftApart k v ≠ shiftApart k s :=
          fun h => hv (shiftApart_injective k h)
        simp [Term.subst, Term.rename, varSubst, hv, hne]
  | .int _ => by simp [Term.subst, Term.rename]
  | .str _ => by simp [Term.subst, Term.rename]

theorem Term.rename_subst_varSubst_shift_list (k s : Nat)
    (u : Term) :
    ∀ ps : List Term,
      (ps.map (Term.subst (varSubst s u))).map
          (Term.rename (shiftApart k)) =
        (ps.map (Term.rename (shiftApart k))).map
          (Term.subst
            (varSubst (shiftApart k s)
              (u.rename (shiftApart k))))
  | [] => rfl
  | p :: ps => by
      simp [Term.rename_subst_varSubst_shift k s u p,
        Term.rename_subst_varSubst_shift_list k s u ps]

end

/-- Renaming commutes with instantiation: instantiating a
renamed constraint at its renamed self name with a renamed
carried term is the renamed instantiation. Derivation may
therefore rename before or after binding the self variable;
what remains unidentified is renaming before or after deriving
the obligation record from the body. -/
theorem Formula.rename_instantiateAt_shift (k s : Nat)
    (term : Term) :
    ∀ f : Formula,
      (f.instantiateAt s term).rename (shiftApart k) =
        (f.rename (shiftApart k)).instantiateAt
          (shiftApart k s) (term.rename (shiftApart k)) := by
  intro f
  induction f with
  | top => rfl
  | bot => rfl
  | eq lhs rhs =>
      simp [Formula.instantiateAt, Formula.substVar,
        Formula.rename,
        Term.rename_subst_varSubst_shift k s term lhs,
        Term.rename_subst_varSubst_shift k s term rhs]
  | check pred arg =>
      simp [Formula.instantiateAt, Formula.substVar,
        Formula.rename,
        Term.rename_subst_varSubst_shift k s term arg]
  | «opaque» pred => rfl
  | «and» lhs rhs ihl ihr =>
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename]
      simp only [Formula.instantiateAt] at ihl ihr
      rw [ihl, ihr]
  | «or» lhs rhs ihl ihr =>
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename]
      simp only [Formula.instantiateAt] at ihl ihr
      rw [ihl, ihr]
  | «not» inner ih =>
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename]
      simp only [Formula.instantiateAt] at ih
      rw [ih]
  | agree lhs rhs ihl ihr =>
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename]
      simp only [Formula.instantiateAt] at ihl ihr
      rw [ihl, ihr]

/-- Capture, concretely: a declared parameter sharing a
use-site name is decided by a use-site assignment, while the
same constraint renamed apart stays undecided under that
assignment. The first acceptance is manufactured by the name
collision; the second `unknown` is the honest verdict. -/
example :
    (Formula.eq (.var 1)
        (.ctor .type ⟨"builtin", "i32"⟩ [])).eval
        (fun v => if v = 1 then
          some (.ctor .type ⟨"builtin", "i32"⟩ []) else none)
        (fun _ => .unknown) = .accept ∧
      ((Formula.eq (.var 1)
          (.ctor .type ⟨"builtin", "i32"⟩ [])).rename
          (shiftApart 10)).eval
          (fun v => if v = 1 then
            some (.ctor .type ⟨"builtin", "i32"⟩ []) else none)
          (fun _ => .unknown) = .unknown := by
  constructor <;>
    simp [Formula.rename, Formula.eval, Term.rename,
      shiftApart, Term.subst, Term.isGround, Term.beq,
      Term.beqList]

#print axioms Formula.eval_rename
#print axioms Formula.instantiate_shiftApart_presented_eq_rederived
#print axioms Formula.eval_rename_shiftApart_of_support
#print axioms PrincipalResidual.internalVars_renameApart_ge
#print axioms PrincipalResidual.obligation_vars_renameApart_ge
#print axioms Formula.rename_instantiateAt_shift

/-! ## One schema carrying the assignment variables

The parameterized residual was a family of schemas indexed by
boundary instance: each assignment re-derived a schema from the
instantiated body. The principal schema is one schema. Its
boundary slots carry the assignment variables themselves — each
slot constraint fixes the bound term to the boundary type, whose
variables are exactly the variables a boundary assignment may
assign — and its whole-operation formula is the residual
formula. A boundary assignment instantiates that one schema by
substitution, restricted to the boundary variables so an
assignment cannot decide a retained internal variable, and with
the self variable excluded so substitution cannot swallow the
slot constraint's bound term. An assignment variable named by
the self identity therefore stays unassigned in the presented
schema: the collision is named, not resolved by fiat, and
renaming apart above a bound is what discharges it.

Instantiation identifies with the family member at the same
assignment in every slot list, exactly, when the self identity
is not itself a boundary variable. The formulas are the
presented residual formula under the assignment and the
re-derived residual formula of the instantiated body; their
identification is the obligation-family identification above,
with its named gaps — the structured-operation component,
ground hypotheses on shaped
components — so instance verdicts against the one schema and
against the family member are equal exactly under that
identification, and no unconditional equivalence is claimed.
Without an assignment the schema's boundary slots judge a
parameterized boundary `unknown`: presenting the variables is
not assigning them. -/

/-- Substitute an assignment environment throughout a formula.
Opaque predicates are unchanged, as under every substitution
here: their dependency scope is recorded data. -/
def Formula.substEnv (env : Nat → Option Term) : Formula → Formula
  | .top => .top
  | .bot => .bot
  | .eq lhs rhs => .eq (lhs.subst env) (rhs.subst env)
  | .check pred arg => .check pred (arg.subst env)
  | .opaque pred => .opaque pred
  | .and lhs rhs => .and (lhs.substEnv env) (rhs.substEnv env)
  | .or lhs rhs => .or (lhs.substEnv env) (rhs.substEnv env)
  | .not inner => .not (inner.substEnv env)
  | .agree lhs rhs => .agree (lhs.substEnv env) (rhs.substEnv env)

/-- Evaluating an assignment-instantiated formula with nothing
bound is evaluating the original under the assignment, in all
three values: instantiation presents the assignment, it does
not decide beyond it. -/
theorem Formula.eval_substEnv_empty (env : Nat → Option Term)
    (oracle : Oracle) : ∀ f : Formula,
    (f.substEnv env).eval (fun _ => none) oracle =
      f.eval env oracle := by
  intro f
  induction f with
  | top => rfl
  | bot => rfl
  | eq lhs rhs =>
      simp [Formula.substEnv, Formula.eval, Term.subst_none]
  | check pred arg =>
      simp [Formula.substEnv, Formula.eval, Term.subst_none]
  | «opaque» pred => rfl
  | «and» lhs rhs ihl ihr =>
      simp [Formula.substEnv, Formula.eval, ihl, ihr]
  | «or» lhs rhs ihl ihr =>
      simp [Formula.substEnv, Formula.eval, ihl, ihr]
  | «not» inner ih =>
      simp [Formula.substEnv, Formula.eval, ih]
  | agree lhs rhs ihl ihr =>
      simp [Formula.substEnv, Formula.eval, ihl, ihr]

/-- The empty assignment instantiates no formula. -/
theorem Formula.substEnv_none : ∀ f : Formula,
    f.substEnv (fun _ => none) = f := by
  intro f
  induction f with
  | top => rfl
  | bot => rfl
  | eq lhs rhs =>
      simp [Formula.substEnv, Term.subst_none]
  | check pred arg =>
      simp [Formula.substEnv, Term.subst_none]
  | «opaque» pred => rfl
  | «and» lhs rhs ihl ihr =>
      simp [Formula.substEnv, ihl, ihr]
  | «or» lhs rhs ihl ihr =>
      simp [Formula.substEnv, ihl, ihr]
  | «not» inner ih =>
      simp [Formula.substEnv, ih]
  | agree lhs rhs ihl ihr =>
      simp [Formula.substEnv, ihl, ihr]

/-- Instantiate a port slot's constraint at an assignment; name
and arity are structure. -/
def PortSlot.instantiate (env : Nat → Option Term)
    (slot : PortSlot) : PortSlot :=
  { slot with constraint := slot.constraint.substEnv env }

/-- Instantiate an attribute slot's constraint at an assignment. -/
def AttrSlot.instantiate (env : Nat → Option Term)
    (slot : AttrSlot) : AttrSlot :=
  { slot with constraint := slot.constraint.substEnv env }

/-- Instantiate a region slot's constraint at an assignment. -/
def RegionSlot.instantiate (env : Nat → Option Term)
    (slot : RegionSlot) : RegionSlot :=
  { slot with constraint := slot.constraint.substEnv env }

/-- Instantiate a successor slot's constraint at an assignment. -/
def SuccessorSlot.instantiate (env : Nat → Option Term)
    (slot : SuccessorSlot) : SuccessorSlot :=
  { slot with constraint := slot.constraint.substEnv env }

/-- Instantiate one schema at an assignment: every slot
constraint and the whole-operation formula substitute the
assignment, so the schema presented to a use site is the same
schema at every boundary instance, instantiated. -/
def OpSchema.instantiate (env : Nat → Option Term)
    (schema : OpSchema) : OpSchema where
  operands := schema.operands.map (PortSlot.instantiate env)
  results := schema.results.map (PortSlot.instantiate env)
  properties := schema.properties.map (AttrSlot.instantiate env)
  inherentAttrs :=
    schema.inherentAttrs.map (AttrSlot.instantiate env)
  regions := schema.regions.map (RegionSlot.instantiate env)
  successors :=
    schema.successors.map (SuccessorSlot.instantiate env)
  formula := schema.formula.substEnv env

private theorem map_eq_self_of_forall {α : Type} {f : α → α}
    (h : ∀ a, f a = a) : ∀ l : List α, l.map f = l
  | [] => rfl
  | a :: l => by simp [h a, map_eq_self_of_forall h l]

/-- The empty assignment presents the schema itself. -/
theorem OpSchema.instantiate_none (schema : OpSchema) :
    schema.instantiate (fun _ => none) = schema := by
  obtain ⟨operands, results, properties, inherentAttrs, regions,
    successors, formula⟩ := schema
  simp only [OpSchema.instantiate, Formula.substEnv_none]
  congr 1 <;>
    · apply map_eq_self_of_forall
      intro slot
      cases slot <;>
        simp [PortSlot.instantiate, AttrSlot.instantiate,
          RegionSlot.instantiate, SuccessorSlot.instantiate,
          Formula.substEnv_none]

namespace Definition

/-- The principal schema of a definition: one schema whose
boundary slots carry the assignment variables in their
constraints and whose whole-operation formula is the residual
formula. It is the residual projection read as a presentation,
not a family indexed by boundary instance. -/
def principalSchema (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) : OpSchema :=
  d.residualProjection ctx noTerminator

theorem principalSchema_operands (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) :
    (d.principalSchema ctx noTerminator).operands =
      boundaryPorts d.graph.boundary.inputs :=
  rfl

theorem principalSchema_results (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) :
    (d.principalSchema ctx noTerminator).results =
      boundaryPorts d.graph.boundary.outputs :=
  rfl

/-- Every assignment variable occurs in a boundary slot
constraint of the principal schema: the slots carry the
variables a boundary assignment may assign, beside the self
variable each constraint binds. No assignment variable is
hidden in the formula alone. -/
theorem mem_boundaryVars_exists_slot {d : Definition} {v : Nat}
    (h : v ∈ d.boundaryVars) (ctx : DeclarationContext)
    (noTerminator : Verdict) :
    ∃ slot ∈ (d.principalSchema ctx noTerminator).operands ++
        (d.principalSchema ctx noTerminator).results,
      v ∈ slot.constraint.vars := by
  obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp h
  obtain hp | hp := List.mem_append.mp hp
  · refine ⟨⟨toString p.1, .single,
      .eq (.var Satisfaction.selfVar) p.2⟩, ?_, ?_⟩
    · rw [principalSchema_operands]
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · simp [Formula.vars, Term.vars, hv]
  · refine ⟨⟨toString p.1, .single,
      .eq (.var Satisfaction.selfVar) p.2⟩, ?_, ?_⟩
    · rw [principalSchema_results]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · simp [Formula.vars, Term.vars, hv]

/-- The assignment as presented to the one schema: restricted
to the boundary variables, so retained internal variables stay
unassigned, and silent on the self variable, so substitution
cannot swallow a slot constraint's bound term. An assignment
variable named by the self identity is therefore not assigned
by presentation; renaming apart discharges that collision. -/
def schemaAssignment (d : Definition)
    (env : BoundaryAssignment) : BoundaryAssignment :=
  fun v => if v = Satisfaction.selfVar then none
    else d.restrictedAssignment env v

/-- When the self identity is not a boundary variable, the
presented assignment is the restricted assignment itself:
exclusion of the self variable excludes nothing the boundary
instance could assign. -/
theorem schemaAssignment_eq_restricted_of_self_not_mem
    {d : Definition} {env : BoundaryAssignment}
    (hself : Satisfaction.selfVar ∉ d.boundaryVars) :
    d.schemaAssignment env = d.restrictedAssignment env := by
  funext v
  by_cases hv : v = Satisfaction.selfVar
  · subst hv
    simp [schemaAssignment,
      restrictedAssignment_of_not_mem hself]
  · simp [schemaAssignment, hv]

/-- The principal schema at a boundary assignment: the one
schema instantiated by the presented assignment. -/
def principalSchemaAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (d : Definition) : OpSchema :=
  (d.principalSchema ctx noTerminator).instantiate
    (d.schemaAssignment env)

/-- At the empty assignment the presented schema is the
principal schema itself. -/
theorem principalSchemaAt_none (ctx : DeclarationContext)
    (noTerminator : Verdict) (d : Definition) :
    d.principalSchemaAt ctx noTerminator (fun _ => none) =
      d.principalSchema ctx noTerminator := by
  have henv : d.schemaAssignment (fun _ => none) =
      (fun _ => none) := by
    funext v
    simp [schemaAssignment, restrictedAssignment]
  simp [principalSchemaAt, henv, OpSchema.instantiate_none]

/-- The presented schema's operand slots are the family
member's operand slots at the same assignment, exactly, when
the self identity is not a boundary variable: one schema
instantiated and the schema re-derived from the instantiated
body declare the same boundary. -/
theorem principalSchemaAt_operands
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {d : Definition}
    (hself : Satisfaction.selfVar ∉ d.boundaryVars) :
    (d.principalSchemaAt ctx noTerminator env).operands =
      (d.residualProjectionAt ctx noTerminator env).operands := by
  unfold principalSchemaAt
  rw [schemaAssignment_eq_restricted_of_self_not_mem hself]
  simp [principalSchema, residualProjection,
    portProjection, OpSchema.instantiate, PortSlot.instantiate,
    boundaryPorts, residualProjectionAt, instantiate,
    Formula.substEnv, Term.subst,
    restrictedAssignment_of_not_mem hself]

theorem principalSchemaAt_results
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {d : Definition}
    (hself : Satisfaction.selfVar ∉ d.boundaryVars) :
    (d.principalSchemaAt ctx noTerminator env).results =
      (d.residualProjectionAt ctx noTerminator env).results := by
  unfold principalSchemaAt
  rw [schemaAssignment_eq_restricted_of_self_not_mem hself]
  simp [principalSchema, residualProjection,
    portProjection, OpSchema.instantiate, PortSlot.instantiate,
    boundaryPorts, residualProjectionAt, instantiate,
    Formula.substEnv, Term.subst,
    restrictedAssignment_of_not_mem hself]

/-- The presented schema declares no attribute, region, or
successor slots, at any assignment, as the family member does
not: a composite boundary exposes values only. -/
theorem principalSchemaAt_no_other_slots
    (ctx : DeclarationContext) (noTerminator : Verdict)
    (env : BoundaryAssignment) (d : Definition) :
    (d.principalSchemaAt ctx noTerminator env).properties = [] ∧
      (d.principalSchemaAt ctx noTerminator env).inherentAttrs =
        [] ∧
      (d.principalSchemaAt ctx noTerminator env).regions = [] ∧
      (d.principalSchemaAt ctx noTerminator env).successors =
        [] := by
  simp [principalSchemaAt, principalSchema, residualProjection,
    portProjection, OpSchema.instantiate]

/-- The presented schema's formula, judged with nothing bound,
is the residual formula under the presented assignment: the
formula component of the one schema is presentation, and its
identification with re-derivation is the named family
identification, not a definitional equality. -/
theorem principalSchemaAt_formula_eval
    (ctx : DeclarationContext) (noTerminator : Verdict)
    (env : BoundaryAssignment) (oracle : Oracle)
    (d : Definition) :
    Satisfaction.objectVerdict oracle
        (d.principalSchemaAt ctx noTerminator env).formula =
      (d.residualFormula ctx noTerminator).eval
        (d.schemaAssignment env) oracle := by
  simp [principalSchemaAt, principalSchema, residualProjection,
    OpSchema.instantiate, Satisfaction.objectVerdict,
    Formula.eval_substEnv_empty]

/-- The instance judgment against the one presented schema at
a boundary assignment. -/
def principalInstanceVerdictAt (ctx : DeclarationContext)
    (noTerminator : Verdict) (env : BoundaryAssignment)
    (oracle : Oracle) (types : List (ValueId × Term))
    (d : Definition) (op : Operation) : Verdict :=
  Satisfaction.instanceVerdict oracle types
    (d.principalSchemaAt ctx noTerminator env) op

end Definition

/-- Instance verdicts against schemas declaring the same slots
differ only through their whole-operation formulas: conformance,
region-kind agreement, and every slot satisfaction component
read the slot lists, so equal slot lists and equal formula
verdicts give one verdict. -/
theorem instanceVerdict_eq_of_slots_eq_of_formula_eq
    {oracle : Oracle} {types : List (ValueId × Term)}
    {s₁ s₂ : OpSchema} {op : Operation}
    (hoperands : s₁.operands = s₂.operands)
    (hresults : s₁.results = s₂.results)
    (hproperties : s₁.properties = s₂.properties)
    (hinherent : s₁.inherentAttrs = s₂.inherentAttrs)
    (hregions : s₁.regions = s₂.regions)
    (hsuccessors : s₁.successors = s₂.successors)
    (hformula : Satisfaction.objectVerdict oracle s₁.formula =
      Satisfaction.objectVerdict oracle s₂.formula) :
    Satisfaction.instanceVerdict oracle types s₁ op =
      Satisfaction.instanceVerdict oracle types s₂ op := by
  simp [Satisfaction.instanceVerdict,
    Satisfaction.instanceVerdictWith, Satisfaction.opVerdict,
    Satisfaction.segmentedPortsVerdict, conformanceVerdictWith,
    segmentedCountVerdict, hoperands, hresults, hproperties,
    hinherent, hregions, hsuccessors, hformula]

/-- The one presented schema and the family member at the same
assignment judge an instance alike exactly under the presented
and re-derived formula identification: slot lists are already
identical, so the whole remaining gap between presentation and
the family is that identification, with its named obligation
families. No unconditional equivalence is claimed. -/
theorem Definition.principalInstanceVerdictAt_eq_family_of_formula_eq
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {env : BoundaryAssignment} {oracle : Oracle}
    {types : List (ValueId × Term)} {d : Definition}
    {op : Operation}
    (hself : Satisfaction.selfVar ∉ d.boundaryVars)
    (hformula :
      (d.residualFormula ctx noTerminator).eval
          (d.restrictedAssignment env) oracle =
        (d.residualFormulaAt ctx noTerminator env).eval
          (fun _ => none) oracle) :
    d.principalInstanceVerdictAt ctx noTerminator env oracle
        types op =
      Satisfaction.instanceVerdict oracle types
        (d.residualProjectionAt ctx noTerminator env) op := by
  apply instanceVerdict_eq_of_slots_eq_of_formula_eq
  · exact principalSchemaAt_operands hself
  · exact principalSchemaAt_results hself
  · obtain ⟨h1, h2, -, -⟩ :=
      principalSchemaAt_no_other_slots ctx noTerminator env d
    simp [h1, residualProjectionAt, residualProjection,
      portProjection]
  · obtain ⟨-, h2, -, -⟩ :=
      principalSchemaAt_no_other_slots ctx noTerminator env d
    simp [h2, residualProjectionAt, residualProjection,
      portProjection]
  · obtain ⟨-, -, h3, -⟩ :=
      principalSchemaAt_no_other_slots ctx noTerminator env d
    simp [h3, residualProjectionAt, residualProjection,
      portProjection]
  · obtain ⟨-, -, -, h4⟩ :=
      principalSchemaAt_no_other_slots ctx noTerminator env d
    simp [h4, residualProjectionAt, residualProjection,
      portProjection]
  · rw [principalSchemaAt_formula_eval,
      schemaAssignment_eq_restricted_of_self_not_mem hself,
      hformula]
    rfl

/-- Presentation without assignment decides nothing about a
parameterized boundary, and presentation at an assignment
decides exactly what the assignment supplies: a boundary slot
carrying an assignment variable judges its instance `unknown`
uninstantiated and accepts the assigned type instantiated. The
one schema neither borrows the assignment nor loses it. -/
example :
    let d : Definition :=
      ⟨⟨"example", "composite"⟩,
       ⟨⟨[(0, .var 1)], []⟩, ⟨.ssacfg, [⟨0, [], []⟩]⟩⟩,
       "example"⟩
    let i32 : Term := .ctor .type ⟨"builtin", "i32"⟩ []
    (∀ slot ∈ (d.principalSchema ⟨⟨[]⟩, ⟨[]⟩⟩ .accept).operands,
        Satisfaction.termVerdict (fun _ => .unknown)
            slot.constraint i32 = .unknown) ∧
      (∀ slot ∈ (d.principalSchemaAt ⟨⟨[]⟩, ⟨[]⟩⟩ .accept
            (fun v => if v = 1 then some i32 else none)).operands,
        Satisfaction.termVerdict (fun _ => .unknown)
            slot.constraint i32 = .accept) := by
  constructor
  · intro slot hslot
    simp [Definition.principalSchema, Definition.residualProjection,
      Definition.portProjection, Definition.boundaryPorts] at hslot
    subst hslot
    simp [Satisfaction.termVerdict, Formula.eval,
      Satisfaction.selfEnv, Satisfaction.selfVar, Term.subst,
      Term.isGround]
  · intro slot hslot
    simp [Definition.principalSchemaAt, Definition.principalSchema,
      Definition.residualProjection, Definition.portProjection,
      Definition.boundaryPorts, OpSchema.instantiate,
      PortSlot.instantiate, Formula.substEnv,
      Definition.schemaAssignment, Definition.restrictedAssignment,
      Definition.boundaryVars, Term.vars, Term.isGround,
      Term.beq, Term.beqList] at hslot
    subst hslot
    simp [Satisfaction.termVerdict, Formula.eval,
      Satisfaction.selfEnv, Satisfaction.selfVar, Term.subst,
      Definition.schemaAssignment, Definition.restrictedAssignment,
      Definition.boundaryVars, Term.vars, Term.isGround,
      Term.beq, Term.beqList]

#print axioms Formula.eval_substEnv_empty
#print axioms OpSchema.instantiate_none
#print axioms Definition.mem_boundaryVars_exists_slot
#print axioms Definition.principalSchemaAt_operands
#print axioms Definition.principalSchemaAt_formula_eval
#print axioms instanceVerdict_eq_of_slots_eq_of_formula_eq
#print axioms
  Definition.principalInstanceVerdictAt_eq_family_of_formula_eq

/-! ## Structured cache groundness and renamed derivation

The structured-operation component was split out of the trait
conjunction because its memoized-indexing-maps cache, carried in
discardable attributes, can reject as malformed while unresolved
and accept once a witness assigns a well-formed cache. Cache
groundness alone does not identify the component: the memoized
judgment also reads the index attributes the derived maps are
computed from, in the property and inherent channels, and an
unresolved index attribute can decide the derivation under a
witness while the cache itself never moves. With the cache
entries and the property and inherent terms ground, the memoized
judgment is unchanged by instantiation, exactly. The whole
structured component is unchanged when every carried term and
every typed definition is ground, the cache included; that
hypothesis is stronger than the trait identification's, and the
difference is the cache and the nested carried terms.

Renaming a definition apart and deriving its record is not the
renamed record, syntactically. The derived record's boundary
slots bind the conventional self variable, because derivation
from a definition always does; the renamed record's slots bind
the renamed self identity. Exact record equality is therefore
false in general, and claiming it would manufacture an
identification the derivation does not make. What identifies
exactly is the retained-variable accounting: the internal
variables derived from the renamed definition are the shifted
internal variables of the original, which are the renamed
record's retained variables, name for name. The obligation
formulas' identification under corresponding environments is
proved below by the mixed renaming, and the ground
obligations' frozen verdicts are invariant family by family,
the trait family included (`Essence.ResidualTraitRename`). -/

private theorem pair_subst_eq_of_ground {α : Type}
    (env : BoundaryAssignment) {ps : List (α × Term)}
    (h : ∀ p ∈ ps, p.2.isGround = true) :
    ps.map (fun p => (p.1, p.2.subst env)) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, t⟩ := p
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq,
        true_and]
      exact ⟨Term.subst_ground env t (h (a, t) (by simp)),
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

private theorem filter_pair_subst_eq_of_ground
    (env : BoundaryAssignment) (name : String)
    {ps : List (String × Term)}
    (h : ∀ p ∈ ps, p.1 = name → p.2.isGround = true) :
    (ps.map (fun p => (p.1, p.2.subst env))).filter
        (fun kv => kv.1 = name) =
      ps.filter (fun kv => kv.1 = name) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, t⟩ := p
      by_cases ha : a = name
      · subst ha
        simp [Term.subst_ground env t
          (h (a, t) (by simp) rfl),
          ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      · simp [ha, ih (fun q hq => h q
          (List.mem_cons_of_mem _ hq))]

/-- The memoized cache entries of an operation, after
instantiation, are the original entries when every cache term
is ground: instantiation cannot repair or break a ground cache. -/
theorem Operation.memoizedEntries_instantiateTerms_of_ground
    (env : BoundaryAssignment) {op : Operation}
    (hcache : ∀ p ∈ op.discardableAttrs,
      p.1 = Linalg.memoizedIndexingMapsName →
      p.2.isGround = true) :
    (op.instantiateTerms env).discardableAttrs.filter
        (fun kv => kv.1 = Linalg.memoizedIndexingMapsName) =
      op.discardableAttrs.filter
        (fun kv => kv.1 = Linalg.memoizedIndexingMapsName) := by
  cases op
  simp only [Operation.instantiateTerms]
  exact filter_pair_subst_eq_of_ground env _ hcache

/-- Attribute lookup is unchanged by instantiation when the
property and inherent terms are ground: the index attributes
the derived maps read do not move. -/
theorem Linalg.attrOf_instantiateTerms_of_ground
    (env : BoundaryAssignment) {op : Operation} (name : String)
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    Linalg.attrOf (op.instantiateTerms env) name =
      Linalg.attrOf op name := by
  cases op
  simp only [Operation.instantiateTerms, Linalg.attrOf,
    pair_subst_eq_of_ground env hproperties,
    pair_subst_eq_of_ground env hinherent]

/-- The derived indexing maps are unchanged by instantiation
under ground property and inherent terms: the derivation reads
only those channels. -/
theorem Linalg.derivedMaps_instantiateTerms_of_ground
    (env : BoundaryAssignment) (d : Linalg.DeclSemantics)
    {op : Operation}
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    Linalg.derivedMaps d (op.instantiateTerms env) =
      Linalg.derivedMaps d op := by
  have harg : ∀ arg : Linalg.DeclArg,
      Linalg.argSubstitutions (op.instantiateTerms env) arg =
        Linalg.argSubstitutions op arg := by
    intro arg
    unfold Linalg.argSubstitutions
    by_cases hkind : arg.kind ≠ .indexAttr
    · simp [hkind]
    · simp only [hkind, ↓reduceIte]
      cases arg.indexAttrMap with
      | none => rfl
      | some m =>
          rw [Linalg.attrOf_instantiateTerms_of_ground env
            arg.name hproperties hinherent]
  unfold Linalg.derivedMaps
  congr 1
  induction d.args with
  | nil => rfl
  | cons arg args ih =>
      simp only [List.mapM_cons, harg arg, ih]

/-- The memoized-indexing-maps judgment is unchanged by
instantiation when the cache entries and the property and
inherent terms are ground, in all three values. Cache
groundness is necessary and not sufficient: the derived maps
read the index attributes, so those terms are in the hypothesis
by name, not absorbed into a blanket groundness claim. -/
theorem Linalg.memoizedVerdict_instantiateTerms_of_ground
    (env : BoundaryAssignment)
    (structured : Option Linalg.DeclSemantics) {op : Operation}
    (hcache : ∀ p ∈ op.discardableAttrs,
      p.1 = Linalg.memoizedIndexingMapsName →
      p.2.isGround = true)
    (hproperties : ∀ p ∈ op.properties, p.2.isGround = true)
    (hinherent : ∀ p ∈ op.inherentAttrs, p.2.isGround = true) :
    Linalg.memoizedVerdict structured (op.instantiateTerms env) =
      Linalg.memoizedVerdict structured op := by
  unfold Linalg.memoizedVerdict
  rw [Operation.memoizedEntries_instantiateTerms_of_ground env
    hcache]
  cases hfilter : op.discardableAttrs.filter
      (fun kv => kv.1 = Linalg.memoizedIndexingMapsName) with
  | nil => rfl
  | cons kv rest =>
      cases rest with
      | nil =>
          obtain ⟨name, term⟩ := kv
          cases structured with
          | none => rfl
          | some d =>
              simp only [Linalg.derivedMaps_instantiateTerms_of_ground
                env d hproperties hinherent]
      | cons kv' rest' => rfl

mutual

/-- A region whose carried terms are all ground is unchanged by
instantiation, nested regions included. -/
theorem Region.instantiateTerms_eq_of_carried_ground
    (env : BoundaryAssignment) : ∀ {r : Region},
      (∀ t ∈ r.carriedTerms, t.isGround = true) →
      r.instantiateTerms env = r
  | ⟨kind, blocks⟩, h => by
      simp only [Region.instantiateTerms, Region.mk.injEq,
        true_and]
      apply Block.instantiateTerms_eq_of_carried_ground_list
      intro t ht
      exact h t (by simpa [Region.carriedTerms] using ht)

theorem Block.instantiateTerms_eq_of_carried_ground_list
    (env : BoundaryAssignment) : ∀ (bs : List Block),
      (∀ t ∈ bs.flatMap Block.carriedTerms,
        t.isGround = true) →
      bs.map (Block.instantiateTerms env) = bs
  | [], _ => rfl
  | b :: bs, h => by
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨Block.instantiateTerms_eq_of_carried_ground env
        (fun t ht => h t (by
          simp only [List.flatMap_cons, List.mem_append]
          exact Or.inl ht)),
        Block.instantiateTerms_eq_of_carried_ground_list env bs
          (fun t ht => h t (by
            simp only [List.flatMap_cons, List.mem_append]
            exact Or.inr ht))⟩

theorem Block.instantiateTerms_eq_of_carried_ground
    (env : BoundaryAssignment) : ∀ {b : Block},
      (∀ t ∈ b.carriedTerms, t.isGround = true) →
      b.instantiateTerms env = b
  | ⟨id, args, ops⟩, h => by
      have hargs : ∀ p ∈ args, p.2.isGround = true := by
        intro p hp
        apply h
        simp only [Block.carriedTerms, List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hops : ∀ t ∈ ops.flatMap Operation.carriedTerms,
          t.isGround = true := by
        intro t ht
        apply h
        simp only [Block.carriedTerms, List.mem_append]
        exact Or.inr ht
      simp only [Block.instantiateTerms, Block.mk.injEq,
        true_and, pair_subst_eq_of_ground env hargs]
      exact Operation.instantiateTerms_eq_of_carried_ground_list
        env ops hops

theorem Operation.instantiateTerms_eq_of_carried_ground_list
    (env : BoundaryAssignment) : ∀ (ops : List Operation),
      (∀ t ∈ ops.flatMap Operation.carriedTerms,
        t.isGround = true) →
      ops.map (Operation.instantiateTerms env) = ops
  | [], _ => rfl
  | op :: ops, h => by
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨Operation.instantiateTerms_eq_of_carried_ground
        env (fun t ht => h t (by
          simp only [List.flatMap_cons, List.mem_append]
          exact Or.inl ht)),
        Operation.instantiateTerms_eq_of_carried_ground_list
          env ops (fun t ht => h t (by
            simp only [List.flatMap_cons, List.mem_append]
            exact Or.inr ht))⟩

theorem Operation.instantiateTerms_eq_of_carried_ground
    (env : BoundaryAssignment) : ∀ {op : Operation},
      (∀ t ∈ op.carriedTerms, t.isGround = true) →
      op.instantiateTerms env = op
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩, h => by
      have hresults : ∀ p ∈ results, p.2.isGround = true := by
        intro p hp
        apply h
        simp only [Operation.carriedTerms, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl
          (List.mem_map.mpr ⟨p, hp, rfl⟩))))
      have hproperties : ∀ p ∈ properties,
          p.2.isGround = true := by
        intro p hp
        apply h
        simp only [Operation.carriedTerms, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr
          (List.mem_map.mpr ⟨p, hp, rfl⟩))))
      have hinherent : ∀ p ∈ inherentAttrs,
          p.2.isGround = true := by
        intro p hp
        apply h
        simp only [Operation.carriedTerms, List.mem_append]
        exact Or.inl (Or.inl (Or.inr
          (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      have hdiscardable : ∀ p ∈ discardableAttrs,
          p.2.isGround = true := by
        intro p hp
        apply h
        simp only [Operation.carriedTerms, List.mem_append]
        exact Or.inl (Or.inr
          (List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hregions : ∀ t ∈
          regions.flatMap Region.carriedTerms,
          t.isGround = true := by
        intro t ht
        apply h
        simp only [Operation.carriedTerms, List.mem_append]
        exact Or.inr ht
      simp only [Operation.instantiateTerms, Operation.mk.injEq,
        true_and, pair_subst_eq_of_ground env hresults,
        pair_subst_eq_of_ground env hproperties,
        pair_subst_eq_of_ground env hinherent,
        pair_subst_eq_of_ground env hdiscardable]
      exact Region.instantiateTerms_eq_of_carried_ground_list
        env regions hregions

theorem Region.instantiateTerms_eq_of_carried_ground_list
    (env : BoundaryAssignment) : ∀ (rs : List Region),
      (∀ t ∈ rs.flatMap Region.carriedTerms,
        t.isGround = true) →
      rs.map (Region.instantiateTerms env) = rs
  | [], _ => rfl
  | r :: rs, h => by
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨Region.instantiateTerms_eq_of_carried_ground env
        (fun t ht => h t (by
          simp only [List.flatMap_cons, List.mem_append]
          exact Or.inl ht)),
        Region.instantiateTerms_eq_of_carried_ground_list env rs
          (fun t ht => h t (by
            simp only [List.flatMap_cons, List.mem_append]
            exact Or.inr ht))⟩

end

/-- The structured-operation component is unchanged by
instantiation when the typed definitions and every carried term
are ground, the memoized cache included. This closes the
component's identification under that hypothesis; without it
the component does not preserve decided values
(`linalgObligation_decided_not_preserved`), and cache
groundness by itself is not the hypothesis, since the derived
maps read the index attributes. -/
theorem structuredObligation_instantiateTerms_of_ground
    (env : BoundaryAssignment)
    (structured : Option Linalg.DeclSemantics)
    {types : List (ValueId × Term)} {op : Operation}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hcarried : ∀ t ∈ op.carriedTerms, t.isGround = true) :
    Linalg.obligationVerdict structured
        (types.map (fun p => (p.1, p.2.subst env)))
        (op.instantiateTerms env) =
      Linalg.obligationVerdict structured types op := by
  rw [Operation.instantiateTerms_eq_of_carried_ground env
    hcarried, pair_subst_eq_of_ground env htypes]

/-- The full trait conjunction, structured component included,
preserves decided values under ground typed definitions and
ground carried terms: the except-structured identification and
the structured identification compose, and the added hypothesis
over the except-structured statement is exactly the discardable
cache and nested carried terms. -/
theorem traitObligationsVerdict_preserved_of_ground
    (ctx : DeclarationContext) (env : BoundaryAssignment)
    {types : List (ValueId × Term)}
    {schema : Option OpSchema}
    {ancestors : WellFormed.Ancestors} {op : Operation}
    (htypes : ∀ p ∈ types, p.2.isGround = true)
    (hcarried : ∀ t ∈ op.carriedTerms, t.isGround = true) :
    verdictPreserved
      (WellFormed.traitObligationsVerdict ctx types schema
        ancestors op)
      (WellFormed.traitObligationsVerdict ctx
        (types.map (fun p => (p.1, p.2.subst env))) schema
        ancestors (op.instantiateTerms env)) := by
  have hresults : ∀ p ∈ op.results, p.2.isGround = true := by
    intro p hp
    apply hcarried
    cases op
    simp only [Operation.carriedTerms, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl
      (List.mem_map.mpr ⟨p, hp, rfl⟩))))
  have hproperties : ∀ p ∈ op.properties,
      p.2.isGround = true := by
    intro p hp
    apply hcarried
    cases op
    simp only [Operation.carriedTerms, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_map.mpr ⟨p, hp, rfl⟩))))
  have hinherent : ∀ p ∈ op.inherentAttrs,
      p.2.isGround = true := by
    intro p hp
    apply hcarried
    cases op
    simp only [Operation.carriedTerms, List.mem_append]
    exact Or.inl (Or.inl (Or.inr
      (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  rw [traitObligationsVerdict_split, traitObligationsVerdict_split,
    Operation.decl_instantiateTerms]
  apply verdictPreserved_and
  · exact traitComponentsExceptStructured_preserved ctx env
      htypes hresults hproperties hinherent
  · exact verdictPreserved_of_eq
      (structuredObligation_instantiateTerms_of_ground env _
        htypes hcarried)

/-- The shift as a substitution environment: renaming carried
terms is instantiating them at their renamed names. -/
def shiftEnv (k : Nat) : BoundaryAssignment :=
  fun v => some (.var (shiftApart k v))

mutual

theorem Term.subst_shiftEnv (k : Nat) : ∀ t : Term,
    t.subst (shiftEnv k) = t.rename (shiftApart k)
  | .ctor s id ps => by
      simp only [Term.subst, Term.rename]
      congr 1
      exact Term.subst_shiftEnv_list k ps
  | .var v => by simp [Term.subst, Term.rename, shiftEnv]
  | .int _ => by simp [Term.subst, Term.rename]
  | .str _ => by simp [Term.subst, Term.rename]

theorem Term.subst_shiftEnv_list (k : Nat) :
    ∀ ps : List Term,
      ps.map (Term.subst (shiftEnv k)) =
        ps.map (Term.rename (shiftApart k))
  | [] => rfl
  | p :: ps => by
      simp [Term.subst_shiftEnv k p, Term.subst_shiftEnv_list k ps]

end

namespace Definition

/-- A definition renamed apart above the bound: boundary types
and every carried term shift uniformly. Declared constraints in
the context do not move; renaming a definition is hygiene of
its own names, not of the declarations it uses. -/
def renameApart (k : Nat) (d : Definition) : Definition :=
  ⟨d.id,
   ⟨⟨d.graph.boundary.inputs.map
        (fun p => (p.1, p.2.rename (shiftApart k))),
      d.graph.boundary.outputs.map
        (fun p => (p.1, p.2.rename (shiftApart k)))⟩,
    d.graph.body.instantiateTerms (shiftEnv k)⟩,
   d.provenance⟩

theorem mem_boundaryVars_renameApart {k : Nat}
    {d : Definition} {w : Nat} :
    w ∈ (d.renameApart k).boundaryVars ↔
      ∃ v ∈ d.boundaryVars, shiftApart k v = w := by
  have hrenamed : (d.renameApart k).boundaryVars =
      (d.graph.boundary.inputs ++
        d.graph.boundary.outputs).flatMap
        (fun p => (p.2.rename (shiftApart k)).vars) := by
    simp [renameApart, boundaryVars, List.flatMap_append,
      List.flatMap_map]
  rw [hrenamed]
  constructor
  · intro h
    obtain ⟨p, hp, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := Term.mem_vars_rename.mp hw
    exact ⟨v, List.mem_flatMap.mpr ⟨p, hp, hv⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hv
    exact List.mem_flatMap.mpr
      ⟨p, hp, Term.mem_vars_rename.mpr ⟨v, hvp, rfl⟩⟩

mutual

theorem Region.carriedTerms_instantiateTerms_shiftEnv
    (k : Nat) : ∀ r : Region,
      (r.instantiateTerms (shiftEnv k)).carriedTerms =
        r.carriedTerms.map (Term.rename (shiftApart k))
  | ⟨kind, blocks⟩ => by
      simp only [Region.instantiateTerms, Region.carriedTerms,
        List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr
      intro b _
      exact Block.carriedTerms_instantiateTerms_shiftEnv k b

theorem Block.carriedTerms_instantiateTerms_shiftEnv
    (k : Nat) : ∀ b : Block,
      (b.instantiateTerms (shiftEnv k)).carriedTerms =
        b.carriedTerms.map (Term.rename (shiftApart k))
  | ⟨id, args, ops⟩ => by
      simp only [Block.instantiateTerms, Block.carriedTerms,
        List.map_append, List.flatMap_map]
      congr 1
      · simp only [List.map_map, Function.comp_def,
          Term.subst_shiftEnv]
      · rw [List.map_flatMap]
        apply List.flatMap_congr
        intro op _
        exact Operation.carriedTerms_instantiateTerms_shiftEnv
          k op

theorem Operation.carriedTerms_instantiateTerms_shiftEnv
    (k : Nat) : ∀ op : Operation,
      (op.instantiateTerms (shiftEnv k)).carriedTerms =
        op.carriedTerms.map (Term.rename (shiftApart k))
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩ => by
      simp only [Operation.instantiateTerms,
        Operation.carriedTerms, List.map_append, List.map_map,
        Function.comp_def, Term.subst_shiftEnv,
        List.map_flatMap]
      congr 1
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro r _
      exact Region.carriedTerms_instantiateTerms_shiftEnv k r

end

private theorem mem_eraseDup_nat {a : Nat} :
    ∀ {l : List Nat}, a ∈ l.eraseDup ↔ a ∈ l
  | [] => by simp [List.eraseDup, List.pwFilter]
  | b :: l => by
      have ih : a ∈ l.eraseDup ↔ a ∈ l := mem_eraseDup_nat
      by_cases hcond : ∀ y ∈ l.eraseDup, (b != y) = true
      · have hcons : (b :: l).eraseDup = b :: l.eraseDup := by
          unfold List.eraseDup List.pwFilter at hcond ⊢
          simp only [List.foldr_cons]
          rw [if_pos hcond]
        rw [hcons]
        simp [ih]
      · have hcons : (b :: l).eraseDup = l.eraseDup := by
          unfold List.eraseDup List.pwFilter at hcond ⊢
          simp only [List.foldr_cons]
          rw [if_neg hcond]
        rw [hcons, ih]
        constructor
        · intro h; exact List.mem_cons_of_mem b h
        · intro h
          cases List.mem_cons.mp h with
          | inl h =>
              subst h
              by_contra ha
              apply hcond
              intro y hy
              by_cases hay : a = y
              · subst hay; exact absurd (ih.mp hy) ha
              · simp [hay]
          | inr h => exact h

theorem mem_bodyVars_renameApart {k : Nat}
    {d : Definition} {w : Nat} :
    w ∈ (d.renameApart k).bodyVars ↔
      ∃ v ∈ d.bodyVars, shiftApart k v = w := by
  simp only [renameApart, bodyVars, mem_eraseDup_nat,
    Region.carriedTerms_instantiateTerms_shiftEnv,
    List.flatMap_map]
  constructor
  · intro h
    obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := Term.mem_vars_rename.mp hw
    exact ⟨v, List.mem_flatMap.mpr ⟨t, ht, hv⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨t, ht, hvt⟩ := List.mem_flatMap.mp hv
    exact List.mem_flatMap.mpr
      ⟨t, ht, Term.mem_vars_rename.mpr ⟨v, hvt, rfl⟩⟩

/-- The internal variables derived from a renamed definition are
the shifted internal variables of the original: renaming the
definition neither creates nor drops a retained variable, and
boundary membership shifts with it, so no internal variable
becomes boundary or the reverse. -/
theorem mem_internalVars_renameApart {k : Nat}
    {d : Definition} {w : Nat} :
    w ∈ (d.renameApart k).internalVars ↔
      ∃ v ∈ d.internalVars, shiftApart k v = w := by
  constructor
  · intro h
    obtain ⟨hbody, hboundary⟩ := mem_internalVars.mp h
    obtain ⟨v, hv, rfl⟩ := mem_bodyVars_renameApart.mp hbody
    refine ⟨v, mem_internalVars.mpr ⟨hv, ?_⟩, rfl⟩
    intro hvb
    exact hboundary (mem_boundaryVars_renameApart.mpr
      ⟨v, hvb, rfl⟩)
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hbody, hboundary⟩ := mem_internalVars.mp hv
    apply mem_internalVars.mpr
    refine ⟨mem_bodyVars_renameApart.mpr ⟨v, hbody, rfl⟩, ?_⟩
    intro h
    obtain ⟨u, hu, hshift⟩ := mem_boundaryVars_renameApart.mp h
    have : u = v := shiftApart_injective k hshift
    exact hboundary (this ▸ hu)

/-- Retained-variable identification between the two records:
the record derived from the renamed definition and the renamed
record retain the same variables, name for name. -/
theorem principalResidual_internalVars_renameApart
    (ctx : DeclarationContext) (noTerminator : Verdict)
    (k : Nat) (d : Definition) {w : Nat} :
    w ∈ ((d.renameApart k).principalResidual ctx
        noTerminator).internalVars ↔
      w ∈ ((d.principalResidual ctx noTerminator).renameApart
        k).internalVars := by
  simp only [principalResidual_internalVars,
    PrincipalResidual.renameApart, List.mem_map]
  exact mem_internalVars_renameApart

/-- The derived record's boundary slots bind the conventional
self variable over renamed boundary types; the renamed record's
slots bind the renamed self identity. The two presentations
differ in exactly that name. -/
theorem principalResidual_schema_operands_renameApart
    (ctx : DeclarationContext) (noTerminator : Verdict)
    (k : Nat) (d : Definition) :
    ((d.renameApart k).principalResidual ctx
        noTerminator).schema.operands =
      boundaryPorts (d.graph.boundary.inputs.map
        (fun p => (p.1, p.2.rename (shiftApart k)))) ∧
    ((d.principalResidual ctx noTerminator).renameApart
        k).schema.operands =
      (boundaryPorts d.graph.boundary.inputs).map
        (PortSlot.rename (shiftApart k)) := by
  constructor
  · rfl
  · rfl

/-- Exact record equality between deriving after renaming and
renaming after deriving is false in general: with a nonempty
boundary and a positive shift, the boundary slot constraints
bind different self names. The identification is therefore
verdict- and accounting-level, not syntactic, and no equality
is claimed. -/
theorem principalResidual_renameApart_ne_derived
    {ctx : DeclarationContext} {noTerminator : Verdict}
    {k : Nat} (hk : 0 < k) {d : Definition}
    {p : ValueId × Term} {rest : List (ValueId × Term)}
    (hinputs : d.graph.boundary.inputs = p :: rest) :
    ((d.renameApart k).principalResidual ctx noTerminator) ≠
      ((d.principalResidual ctx noTerminator).renameApart k) := by
  intro heq
  have hoperands := congrArg
    (fun r : PrincipalResidual => r.schema.operands) heq
  obtain ⟨hderived, hrenamed⟩ :=
    principalResidual_schema_operands_renameApart ctx
      noTerminator k d
  rw [hderived, hrenamed] at hoperands
  simp only [hinputs, boundaryPorts, List.map_cons,
    List.cons.injEq] at hoperands
  have hconstraint := congrArg PortSlot.constraint hoperands.1
  simp only [PortSlot.rename, Formula.rename, Term.rename] at hconstraint
  have hself : Satisfaction.selfVar =
      shiftApart k Satisfaction.selfVar := by
    injection hconstraint with h1 _
    injection h1 with h2
  simp only [Satisfaction.selfVar, shiftApart] at hself
  omega

end Definition

#print axioms Linalg.memoizedVerdict_instantiateTerms_of_ground
#print axioms structuredObligation_instantiateTerms_of_ground
#print axioms traitObligationsVerdict_preserved_of_ground
#print axioms Definition.mem_internalVars_renameApart
#print axioms Definition.principalResidual_internalVars_renameApart
#print axioms Definition.principalResidual_renameApart_ne_derived

/-! ## Obligation formulas under corresponding environments

The record derived from a renamed definition and the renamed
record differ in exactly the declared names. Derivation renames
the definition's carried terms and leaves declared constraints
in place, so its obligation formulas mention declared
parameters at their declared names and carried variables at
their shifted names. Renaming the derived record shifts both.
The two are therefore related by a mixed renaming: declared
names shift, every other name — the shifted carried variables
included — stays. Evaluation under corresponding environments
is evaluation of the derived formula under the environment
composed with that mixed renaming: a declared parameter reads
the value the renamed record's environment assigns its shifted
name, and a shifted carried variable reads its own name on
both sides.

The mixed renaming identifies the two records' formula
obligations exactly when no shifted carried variable is itself
a declared name. That collision is real: a declared parameter
named by a shifted carried variable is one name in the derived
record doing two jobs, and no corresponding environment can
assign it the two values the renamed record assigns its two
names. The hypothesis is stated, not defaulted, and a
counterexample below fixes its necessity. Ground obligations
are environment-independent on both sides; identifying their
frozen verdicts between the two records is verdict invariance
under renaming the definition, a separate obligation named at
the end of this section. -/

/-- The mixed renaming relating the two records: declared
names shift apart, every other name stays. -/
def declaredShift (k : Nat) (declared : List Nat) :
    Nat → Nat :=
  fun v => if v ∈ declared then shiftApart k v else v

theorem declaredShift_of_mem {k : Nat} {declared : List Nat}
    {v : Nat} (h : v ∈ declared) :
    declaredShift k declared v = shiftApart k v := by
  simp [declaredShift, h]

theorem declaredShift_of_not_mem {k : Nat}
    {declared : List Nat} {v : Nat} (h : v ∉ declared) :
    declaredShift k declared v = v := by
  simp [declaredShift, h]

mutual

/-- Renamings agreeing on a term's variables rename it alike:
only the names that occur matter. -/
theorem Term.rename_ext_of_agree_vars {ρ σ : Nat → Nat} :
    ∀ {t : Term},
      (∀ v ∈ t.vars, ρ v = σ v) →
      t.rename ρ = t.rename σ
  | .ctor s id ps, h => by
      simp only [Term.rename, Term.vars] at h ⊢
      congr 1
      exact Term.rename_ext_of_agree_vars_list ps
        (fun v hv => h v hv)
  | .var v, h => by
      simp only [Term.rename, Term.vars, List.mem_singleton]
        at h ⊢
      rw [h v rfl]
  | .int _, _ => by simp only [Term.rename]
  | .str _, _ => by simp only [Term.rename]

theorem Term.rename_ext_of_agree_vars_list {ρ σ : Nat → Nat} :
    ∀ (ps : List Term),
      (∀ v ∈ Term.varsList ps, ρ v = σ v) →
      ps.map (Term.rename ρ) = ps.map (Term.rename σ)
  | [], _ => rfl
  | p :: ps, h => by
      simp only [Term.varsList, List.mem_append] at h
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨Term.rename_ext_of_agree_vars
          (fun v hv => h v (Or.inl hv)),
        Term.rename_ext_of_agree_vars_list ps
          (fun v hv => h v (Or.inr hv))⟩

end

mutual

/-- Renaming by the identity leaves a term unchanged. -/
theorem Term.rename_id : ∀ t : Term, t.rename id = t
  | .ctor s id ps => by
      simp only [Term.rename]
      congr 1
      exact Term.rename_id_list ps
  | .var v => by simp [Term.rename]
  | .int _ => by simp only [Term.rename]
  | .str _ => by simp only [Term.rename]

theorem Term.rename_id_list :
    ∀ ps : List Term, ps.map (Term.rename id) = ps
  | [] => rfl
  | p :: ps => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨Term.rename_id p, Term.rename_id_list ps⟩

end

/-- A renaming fixing a term's variables leaves the term
unchanged. -/
theorem Term.rename_eq_of_fixes {ρ : Nat → Nat} {t : Term}
    (h : ∀ v ∈ t.vars, ρ v = v) :
    t.rename ρ = t :=
  (Term.rename_ext_of_agree_vars
    (ρ := ρ) (σ := id) (t := t) h).trans (Term.rename_id t)

/-- Renamings agreeing on a formula's variables rename it
alike. Opaque predicates carry no variable occurrence and are
unchanged by both. -/
theorem Formula.rename_ext_of_agree_vars {ρ σ : Nat → Nat} :
    ∀ {f : Formula},
      (∀ v ∈ f.vars, ρ v = σ v) →
      f.rename ρ = f.rename σ := by
  intro f
  induction f with
  | top => intro _; rfl
  | bot => intro _; rfl
  | eq lhs rhs =>
      intro h
      simp only [Formula.rename, Formula.vars,
        List.mem_append] at h ⊢
      rw [Term.rename_ext_of_agree_vars
          (fun v hv => h v (Or.inl hv)),
        Term.rename_ext_of_agree_vars
          (fun v hv => h v (Or.inr hv))]
  | check pred arg =>
      intro h
      simp only [Formula.rename, Formula.vars] at h ⊢
      rw [Term.rename_ext_of_agree_vars h]
  | «opaque» pred => intro _; rfl
  | «and» lhs rhs ihl ihr =>
      intro h
      simp only [Formula.rename, Formula.vars,
        List.mem_append] at h ⊢
      rw [ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]
  | «or» lhs rhs ihl ihr =>
      intro h
      simp only [Formula.rename, Formula.vars,
        List.mem_append] at h ⊢
      rw [ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]
  | «not» inner ih =>
      intro h
      simp only [Formula.rename, Formula.vars] at h ⊢
      rw [ih h]
  | agree lhs rhs ihl ihr =>
      intro h
      simp only [Formula.rename, Formula.vars,
        List.mem_append] at h ⊢
      rw [ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]

mutual

/-- Renaming commutes with substituting a defining term when
the renaming fixes the defining term's variables and does not
identify another occurring variable with the substituted one.
The defining term is inserted verbatim on both sides; a
renaming moving its variables would rename the inserted
occurrences on one side only. -/
theorem Term.rename_subst_varSubst_of_fixes {ρ : Nat → Nat}
    {s : Nat} {u : Term}
    (hu : ∀ v ∈ u.vars, ρ v = v) :
    ∀ {t : Term},
      (∀ v ∈ t.vars, v ≠ s → ρ v ≠ ρ s) →
      (t.subst (varSubst s u)).rename ρ =
        (t.rename ρ).subst (varSubst (ρ s) u)
  | .ctor sort id ps, h => by
      simp only [Term.subst, Term.rename, Term.vars] at h ⊢
      congr 1
      exact Term.rename_subst_varSubst_of_fixes_list hu ps
        (fun v hv => h v hv)
  | .var v, h => by
      by_cases hv : v = s
      · subst hv
        simp only [Term.subst, varSubst, if_pos rfl,
          Term.rename]
        exact Term.rename_eq_of_fixes hu
      · have hne : ρ v ≠ ρ s :=
          h v (by simp [Term.vars]) hv
        simp [Term.subst, varSubst, hv, hne, Term.rename]
  | .int _, _ => by simp only [Term.subst, Term.rename]
  | .str _, _ => by simp only [Term.subst, Term.rename]

theorem Term.rename_subst_varSubst_of_fixes_list
    {ρ : Nat → Nat} {s : Nat} {u : Term}
    (hu : ∀ v ∈ u.vars, ρ v = v) :
    ∀ (ps : List Term),
      (∀ v ∈ Term.varsList ps, v ≠ s → ρ v ≠ ρ s) →
      (ps.map (Term.subst (varSubst s u))).map
          (Term.rename ρ) =
        (ps.map (Term.rename ρ)).map
          (Term.subst (varSubst (ρ s) u))
  | [], _ => rfl
  | p :: ps, h => by
      simp only [Term.varsList, List.mem_append] at h
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨Term.rename_subst_varSubst_of_fixes hu
          (fun v hv => h v (Or.inl hv)),
        Term.rename_subst_varSubst_of_fixes_list hu ps
          (fun v hv => h v (Or.inr hv))⟩

end

/-- Renaming commutes with instantiation at a named self
variable under the same two conditions: the renaming fixes
the carried term's variables and identifies no other occurring
variable with the self variable. -/
theorem Formula.rename_instantiateAt_of_fixes {ρ : Nat → Nat}
    {s : Nat} {u : Term}
    (hu : ∀ v ∈ u.vars, ρ v = v) :
    ∀ {f : Formula},
      (∀ v ∈ f.vars, v ≠ s → ρ v ≠ ρ s) →
      (f.instantiateAt s u).rename ρ =
        (f.rename ρ).instantiateAt (ρ s) u := by
  intro f
  induction f with
  | top => intro _; rfl
  | bot => intro _; rfl
  | eq lhs rhs =>
      intro h
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename, Formula.vars, List.mem_append] at h ⊢
      rw [Term.rename_subst_varSubst_of_fixes hu
          (fun v hv => h v (Or.inl hv)),
        Term.rename_subst_varSubst_of_fixes hu
          (fun v hv => h v (Or.inr hv))]
  | check pred arg =>
      intro h
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename, Formula.vars] at h ⊢
      rw [Term.rename_subst_varSubst_of_fixes hu h]
  | «opaque» pred => intro _; rfl
  | «and» lhs rhs ihl ihr =>
      intro h
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename, Formula.vars, List.mem_append] at h ⊢
      simp only [Formula.instantiateAt] at ihl ihr
      rw [ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]
  | «or» lhs rhs ihl ihr =>
      intro h
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename, Formula.vars, List.mem_append] at h ⊢
      simp only [Formula.instantiateAt] at ihl ihr
      rw [ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]
  | «not» inner ih =>
      intro h
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename, Formula.vars] at h ⊢
      simp only [Formula.instantiateAt] at ih
      rw [ih h]
  | agree lhs rhs ihl ihr =>
      intro h
      simp only [Formula.instantiateAt, Formula.substVar,
        Formula.rename, Formula.vars, List.mem_append] at h ⊢
      simp only [Formula.instantiateAt] at ihl ihr
      rw [ihl (fun v hv => h v (Or.inl hv)),
        ihr (fun v hv => h v (Or.inr hv))]

/-- The slot-instantiation identification. The derived record
instantiates the declared constraint, unrenamed, at the shifted
carried term; the renamed record instantiates the shifted
constraint at the same shifted term. The mixed renaming carries
the first to the second exactly when every constraint variable
is declared — the self identity included, so it shifts with
the declared parameters — and no shifted carried variable is
a declared name. The second condition is the collision
boundary: without it one derived name does two jobs. -/
theorem Formula.instantiate_renameApart_eq_rename_declaredShift
    {k : Nat} {declared : List Nat} {f : Formula} {t : Term}
    (hdeclared : ∀ v ∈ f.vars, v ∈ declared)
    (hself : Satisfaction.selfVar ∈ declared)
    (hcarried : ∀ u ∈ t.vars,
      shiftApart k u ∉ declared) :
    (f.instantiate (t.rename (shiftApart k))).rename
        (declaredShift k declared) =
      (f.instantiate t).rename (shiftApart k) := by
  have hfixes : ∀ w ∈ (t.rename (shiftApart k)).vars,
      declaredShift k declared w = w := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Term.mem_vars_rename.mp hw
    exact declaredShift_of_not_mem (hcarried u hu)
  have hne : ∀ v ∈ f.vars, v ≠ Satisfaction.selfVar →
      declaredShift k declared v ≠
        declaredShift k declared Satisfaction.selfVar := by
    intro v hv hvself hEq
    rw [declaredShift_of_mem (hdeclared v hv),
      declaredShift_of_mem hself] at hEq
    exact hvself (shiftApart_injective k hEq)
  have hconstraint :
      f.rename (declaredShift k declared) =
        f.rename (shiftApart k) :=
    Formula.rename_ext_of_agree_vars
      (fun v hv => declaredShift_of_mem (hdeclared v hv))
  calc (f.instantiate (t.rename (shiftApart k))).rename
          (declaredShift k declared)
      = (f.rename (declaredShift k declared)).instantiateAt
          (declaredShift k declared Satisfaction.selfVar)
          (t.rename (shiftApart k)) := by
        rw [← Formula.instantiateAt_selfVar]
        exact Formula.rename_instantiateAt_of_fixes hfixes hne
    _ = (f.rename (shiftApart k)).instantiateAt
          (shiftApart k Satisfaction.selfVar)
          (t.rename (shiftApart k)) := by
        rw [hconstraint, declaredShift_of_mem hself]
    _ = (f.instantiate t).rename (shiftApart k) := by
        rw [← Formula.instantiateAt_selfVar]
        exact (Formula.rename_instantiateAt_shift k
          Satisfaction.selfVar t f).symm

/-- Corresponding environments, stated as evaluation: the
renamed slot obligation under an environment is the derived
slot obligation under that environment composed with the mixed
renaming. A declared parameter reads its shifted name; a
shifted carried variable, not being a declared name, reads
itself. No verdict is gained or lost, in all three values. -/
theorem Formula.instantiate_renameApart_eval_corresponding
    {k : Nat} {declared : List Nat} {f : Formula} {t : Term}
    {env : Nat → Option Term} {oracle : Oracle}
    (hdeclared : ∀ v ∈ f.vars, v ∈ declared)
    (hself : Satisfaction.selfVar ∈ declared)
    (hcarried : ∀ u ∈ t.vars,
      shiftApart k u ∉ declared) :
    ((f.instantiate t).rename (shiftApart k)).eval env
        oracle =
      (f.instantiate (t.rename (shiftApart k))).eval
        (fun w => env (declaredShift k declared w)) oracle := by
  rw [← Formula.instantiate_renameApart_eq_rename_declaredShift
    hdeclared hself hcarried, Formula.eval_rename]

/-- The whole-operation identification: a declared formula
renamed apart evaluates as the declared formula itself under
the corresponding environment, declared parameters reading
their shifted names. There is no carried term, so no collision
condition arises. -/
theorem Formula.renameApart_eval_corresponding
    {k : Nat} {declared : List Nat} {f : Formula}
    {env : Nat → Option Term} {oracle : Oracle}
    (hdeclared : ∀ v ∈ f.vars, v ∈ declared) :
    (f.rename (shiftApart k)).eval env oracle =
      f.eval (fun w => env (declaredShift k declared w))
        oracle := by
  rw [Formula.eval_rename]
  apply Formula.eval_ext_of_agree_vars
  intro v hv
  rw [declaredShift_of_mem (hdeclared v hv)]

/-- Renaming a conjunction is the conjunction of the renamed
formulas, in order. -/
theorem andFormula_rename (ρ : Nat → Nat) :
    ∀ fs : List Formula,
      (andFormula fs).rename ρ =
        andFormula (fs.map (Formula.rename ρ))
  | [] => rfl
  | f :: fs => by
      simp only [andFormula, List.foldr_cons, List.map_cons,
        Formula.rename]
      rw [show (List.foldr Formula.and Formula.top fs).rename ρ =
          List.foldr Formula.and Formula.top
            (fs.map (Formula.rename ρ)) from
        andFormula_rename ρ fs]

/-- The attribute-value identification: present values renamed
apart instantiate the declared slot constraints in the derived
record, and the renamed record's attribute obligation is the
mixed renaming of that, under the same collision condition on
every present value's variables. Duplicate declared names and
undeclared present names contribute the same `unknown` and
rejection on both sides. -/
theorem attrResidual_renameApart_eq_rename_declaredShift
    {k : Nat} {declared : List Nat}
    {slots : List AttrSlot} {present : List (String × Term)}
    (hdeclared : ∀ slot ∈ slots,
      ∀ v ∈ slot.constraint.vars, v ∈ declared)
    (hself : Satisfaction.selfVar ∈ declared)
    (hcarried : ∀ p ∈ present, ∀ u ∈ p.2.vars,
      shiftApart k u ∉ declared) :
    (attrResidual slots
        (present.map (fun p =>
          (p.1, p.2.rename (shiftApart k))))).rename
        (declaredShift k declared) =
      (attrResidual slots present).rename (shiftApart k) := by
  unfold attrResidual
  by_cases hdup : ¬ (slots.map AttrSlot.name).Nodup
  · simp [hdup, unknownFormula, Formula.rename]
  · simp only [hdup, if_false, andFormula_rename,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    cases hfind : slots.find? (fun s => s.name = p.1) with
    | none => simp [hfind, Formula.rename]
    | some slot =>
        have hslot : slot ∈ slots :=
          List.mem_of_find?_eq_some hfind
        simp only [hfind, Function.comp_apply]
        exact Formula.instantiate_renameApart_eq_rename_declaredShift
          (hdeclared slot hslot) hself (hcarried p hp)

/-- The port-check identification: a carried type renamed
apart, or no carried type, under the same conditions. A
missing type stays `unknown` on both sides; neither record
invents one. -/
theorem portFormula_renameApart_eq_rename_declaredShift
    {k : Nat} {declared : List Nat} {slot : PortSlot}
    {term : Option Term}
    (hdeclared : ∀ v ∈ slot.constraint.vars, v ∈ declared)
    (hself : Satisfaction.selfVar ∈ declared)
    (hcarried : ∀ t ∈ term, ∀ u ∈ t.vars,
      shiftApart k u ∉ declared) :
    (portFormula slot
        (term.map (Term.rename (shiftApart k)))).rename
        (declaredShift k declared) =
      (portFormula slot term).rename (shiftApart k) := by
  cases term with
  | none => simp [portFormula, unknownFormula, Formula.rename]
  | some t =>
      simp only [Option.map_some, portFormula]
      exact Formula.instantiate_renameApart_eq_rename_declaredShift
        hdeclared hself (hcarried t rfl)

/-- Renaming the feasible-binding formulas is enumerating the
bindings with renamed checks: feasibility is arity structure,
which renaming does not move. -/
theorem slotBindingFormulas_map_rename {α β : Type}
    (ρ : Nat → Nat) (arityOf : α → SlotArity)
    (check : α → β → Formula) :
    ∀ (slots : List α) (items : List β),
      (slotBindingFormulas arityOf check slots items).map
          (Formula.rename ρ) =
        slotBindingFormulas arityOf
          (fun slot item => (check slot item).rename ρ)
          slots items := by
  intro slots
  induction slots with
  | nil =>
      intro items
      cases items with
      | nil => simp [slotBindingFormulas, Formula.rename]
      | cons r rs => simp [slotBindingFormulas]
  | cons slot rest ih =>
      intro items
      cases harity : arityOf slot with
      | single =>
          cases items with
          | nil => simp [slotBindingFormulas, harity]
          | cons r rs =>
              simp only [slotBindingFormulas, harity]
              rw [← ih rs, List.map_map, List.map_map]
              apply List.map_congr_left
              intro f _
              simp [Formula.rename]
      | optional =>
          cases items with
          | nil =>
              simp only [slotBindingFormulas, harity,
                List.map_append]
              rw [ih []]
              simp
          | cons r rs =>
              simp only [slotBindingFormulas, harity,
                List.map_append]
              rw [ih (r :: rs), ← ih rs, List.map_map,
                List.map_map]
              congr 1
      | variadic =>
          simp only [slotBindingFormulas, harity,
            List.map_flatMap]
          apply List.flatMap_congr
          intro k _
          rw [← ih (items.drop k), List.map_map,
            List.map_map]
          apply List.map_congr_left
          intro f _
          simp only [Function.comp_apply, Formula.rename]
          rw [andFormula_rename, List.map_map]
          simp only [Function.comp_def]
      | variadicOfVariadic n =>
          simp only [slotBindingFormulas, harity,
            List.map_flatMap]
          apply List.flatMap_congr
          intro k _
          rw [← ih (items.drop k), List.map_map,
            List.map_map]
          apply List.map_congr_left
          intro f _
          simp only [Function.comp_apply, Formula.rename]
          rw [andFormula_rename, List.map_map]
          simp only [Function.comp_def]

/-- Renaming an agreement fold is folding agreement over the
renamed formulas. -/
theorem foldl_agree_rename (ρ : Nat → Nat) :
    ∀ (fs : List Formula) (init : Formula),
      (fs.foldl Formula.agree init).rename ρ =
        (fs.map (Formula.rename ρ)).foldl Formula.agree
          (init.rename ρ)
  | [], _ => rfl
  | f :: fs, init => by
      simp only [List.foldl_cons, List.map_cons]
      rw [foldl_agree_rename ρ fs (Formula.agree init f)]
      simp [Formula.rename]

/-- Renaming a binding residual is the binding residual of the
renamed checks, split bindings included: agreement neither
gains nor loses a binding under renaming. -/
theorem bindingResidual_rename {α β : Type} (ρ : Nat → Nat)
    (arityOf : α → SlotArity) (check : α → β → Formula)
    (slots : List α) (items : List β) :
    (bindingResidual arityOf check slots items).rename ρ =
      bindingResidual arityOf
        (fun slot item => (check slot item).rename ρ)
        slots items := by
  unfold bindingResidual
  cases hforms : slotBindingFormulas arityOf check slots items
      with
  | nil =>
      have hmap := slotBindingFormulas_map_rename ρ arityOf
        check slots items
      rw [hforms] at hmap
      simp only [List.map_nil] at hmap
      rw [← hmap]
      simp [Formula.rename]
  | cons f fs =>
      have hmap := slotBindingFormulas_map_rename ρ arityOf
        check slots items
      rw [hforms] at hmap
      simp only [List.map_cons] at hmap
      rw [← hmap, foldl_agree_rename]

/-- Binding residuals with corresponding checks over
corresponding items are one residual: the feasible bindings
are the same, and each binding's check formula is identified
by hypothesis, for the slots and items that actually occur.
The item correspondence is a map, so counts — hence
feasibility — cannot drift between the two records. -/
theorem slotBindingFormulas_ext_map {α β γ : Type}
    (arityOf : α → SlotArity) (φ : β → γ)
    (checkD : α → γ → Formula) (checkR : α → β → Formula) :
    ∀ (slots : List α) (items : List β),
      (∀ slot ∈ slots, ∀ item ∈ items,
        checkD slot (φ item) = checkR slot item) →
      slotBindingFormulas arityOf checkD slots
          (items.map φ) =
        slotBindingFormulas arityOf checkR slots items := by
  intro slots
  induction slots with
  | nil =>
      intro items _
      cases items with
      | nil => rfl
      | cons r rs => rfl
  | cons slot rest ih =>
      intro items hcheck
      have hslot : ∀ item ∈ items,
          checkD slot (φ item) = checkR slot item :=
        fun item hitem =>
          hcheck slot ((by simp)) item hitem
      have hrest : ∀ s ∈ rest, ∀ item ∈ items,
          checkD s (φ item) = checkR s item :=
        fun s hs item hitem =>
          hcheck s (List.mem_cons_of_mem slot hs) item hitem
      cases harity : arityOf slot with
      | single =>
          cases items with
          | nil => simp [slotBindingFormulas, harity]
          | cons r rs =>
              simp only [slotBindingFormulas, harity,
                List.map_cons,
                ih rs (fun s hs item hitem => hrest s hs item
                  (List.mem_cons_of_mem r hitem)),
                hslot r ((by simp))]
      | optional =>
          cases items with
          | nil =>
              simp only [slotBindingFormulas, harity,
                List.map_nil]
              have h := ih [] (fun s hs item hitem => by
                simp at hitem)
              simpa using h
          | cons r rs =>
              simp only [slotBindingFormulas, harity]
              rw [ih (r :: rs) hrest]
              congr 1
              simp only [List.map_cons,
                ih rs (fun s hs item hitem => hrest s hs item
                  (List.mem_cons_of_mem r hitem)),
                hslot r ((by simp))]
      | variadic =>
          simp only [slotBindingFormulas, harity,
            List.length_map]
          apply List.flatMap_congr
          intro k _
          have hdrop : (items.map φ).drop k =
              (items.drop k).map φ := by
            rw [List.map_drop]
          have htake : (items.map φ).take k =
              (items.take k).map φ := by
            rw [List.map_take]
          rw [hdrop,
            ih (items.drop k) (fun s hs item hitem =>
              hrest s hs item (List.drop_subset k items hitem)),
            htake]
          apply List.map_congr_left
          intro f _
          congr 1
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro item hitem
          exact hslot item (List.take_subset k items hitem)
      | variadicOfVariadic n =>
          simp only [slotBindingFormulas, harity,
            List.length_map]
          apply List.flatMap_congr
          intro k _
          have hdrop : (items.map φ).drop k =
              (items.drop k).map φ := by
            rw [List.map_drop]
          have htake : (items.map φ).take k =
              (items.take k).map φ := by
            rw [List.map_take]
          rw [hdrop,
            ih (items.drop k) (fun s hs item hitem =>
              hrest s hs item (List.drop_subset k items hitem)),
            htake]
          apply List.map_congr_left
          intro f _
          congr 1
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro item hitem
          exact hslot item (List.take_subset k items hitem)

theorem bindingResidual_ext_map {α β γ : Type}
    (arityOf : α → SlotArity) (φ : β → γ)
    (checkD : α → γ → Formula) (checkR : α → β → Formula)
    (slots : List α) (items : List β)
    (hcheck : ∀ slot ∈ slots, ∀ item ∈ items,
      checkD slot (φ item) = checkR slot item) :
    bindingResidual arityOf checkD slots (items.map φ) =
      bindingResidual arityOf checkR slots items := by
  unfold bindingResidual
  rw [slotBindingFormulas_ext_map arityOf φ checkD checkR
    slots items hcheck]

/-- The count-bound port identification: carried types renamed
apart bind against the declared slots in the derived record,
and the mixed renaming carries that binding residual to the
renamed record's, split bindings staying `unknown` on both
sides through the agreement connective. -/
theorem bindingResidual_portFormula_renameApart
    {k : Nat} {declared : List Nat} {slots : List PortSlot}
    {terms : List (Option Term)}
    (hdeclared : ∀ slot ∈ slots,
      ∀ v ∈ slot.constraint.vars, v ∈ declared)
    (hself : Satisfaction.selfVar ∈ declared)
    (hcarried : ∀ term ∈ terms, ∀ t ∈ term, ∀ u ∈ t.vars,
      shiftApart k u ∉ declared) :
    (bindingResidual PortSlot.arity portFormula slots
        (terms.map
          (Option.map (Term.rename (shiftApart k))))).rename
        (declaredShift k declared) =
      (bindingResidual PortSlot.arity portFormula slots
        terms).rename (shiftApart k) := by
  rw [bindingResidual_rename, bindingResidual_rename]
  exact bindingResidual_ext_map PortSlot.arity
    (Option.map (Term.rename (shiftApart k)))
    (fun slot term =>
      (portFormula slot term).rename
        (declaredShift k declared))
    (fun slot term =>
      (portFormula slot term).rename (shiftApart k))
    slots terms
    (fun slot hslot term hterm =>
      portFormula_renameApart_eq_rename_declaredShift
        (hdeclared slot hslot) hself (hcarried term hterm))

/-- The region/successor binding identification: the declared
slot constraints are the checks themselves, uninstantiated, so
the derived record's checks are the declared constraints and
the renamed record's are their shifts; the mixed renaming
identifies them when every constraint variable is declared.
The items — regions or successors renamed apart — enter only
through their count, which the map correspondence preserves. -/
theorem bindingResidual_constraint_renameApart
    {α β : Type} {k : Nat} {declared : List Nat}
    {arityOf : α → SlotArity} {constraintOf : α → Formula}
    {slots : List α} {items : List β} {φ : β → β}
    (hdeclared : ∀ slot ∈ slots,
      ∀ v ∈ (constraintOf slot).vars, v ∈ declared) :
    (bindingResidual arityOf (fun slot _ => constraintOf slot)
        slots (items.map φ)).rename
        (declaredShift k declared) =
      (bindingResidual arityOf (fun slot _ => constraintOf slot)
        slots items).rename (shiftApart k) := by
  rw [bindingResidual_rename, bindingResidual_rename]
  exact bindingResidual_ext_map arityOf φ
    (fun slot _ =>
      (constraintOf slot).rename (declaredShift k declared))
    (fun slot _ =>
      (constraintOf slot).rename (shiftApart k))
    slots items
    (fun slot hslot _ _ =>
      Formula.rename_ext_of_agree_vars
        (fun v hv => declaredShift_of_mem
          (hdeclared slot hslot v hv)))

mutual

/-- Renaming a ground term leaves it unchanged: it has no
variable to rename. -/
theorem Term.rename_eq_of_ground (ρ : Nat → Nat) :
    ∀ {t : Term}, t.isGround = true → t.rename ρ = t
  | .ctor s id ps, h => by
      simp only [Term.rename, Term.isGround] at h ⊢
      congr 1
      exact Term.rename_eq_of_ground_list ρ ps h
  | .var _, h => by simp [Term.isGround] at h
  | .int _, _ => by simp only [Term.rename]
  | .str _, _ => by simp only [Term.rename]

theorem Term.rename_eq_of_ground_list (ρ : Nat → Nat) :
    ∀ (ps : List Term),
      ps.all Term.isGround = true →
      ps.map (Term.rename ρ) = ps
  | [], _ => rfl
  | p :: ps, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨Term.rename_eq_of_ground ρ h.1,
        Term.rename_eq_of_ground_list ρ ps h.2⟩

end

/-- Segment runs over renamed carried types are the renamed
runs: segment sizes count items, and renaming moves no count. -/
theorem segmentRuns_map_rename (k : Nat) :
    ∀ (sizes : List Int) (terms : List (Option Term)),
      Satisfaction.segmentRuns sizes
          (terms.map
            (Option.map (Term.rename (shiftApart k)))) =
        (Satisfaction.segmentRuns sizes terms).map
          (List.map
            (Option.map (Term.rename (shiftApart k))))
  | [], _ => rfl
  | n :: rest, terms => by
      simp only [Satisfaction.segmentRuns, List.map_cons,
        List.cons.injEq, ← List.map_drop]
      refine ⟨?_, segmentRuns_map_rename k rest
        (terms.drop n.toNat)⟩
      rw [List.map_take]


/-- Every term in a segment run occurs in the segmented list:
runs are takes and drops, never inventions. -/
theorem mem_segmentRuns {sizes : List Int}
    {terms : List (Option Term)} {run : List (Option Term)}
    {term : Option Term}
    (hrun : run ∈ Satisfaction.segmentRuns sizes terms)
    (hterm : term ∈ run) : term ∈ terms := by
  induction sizes generalizing terms with
  | nil => simp [Satisfaction.segmentRuns] at hrun
  | cons n rest ih =>
      simp only [Satisfaction.segmentRuns, List.mem_cons] at hrun
      cases hrun with
      | inl h =>
          subst h
          exact List.take_subset n.toNat terms hterm
      | inr h =>
          exact List.drop_subset n.toNat terms (ih h)

/-- Zipping slots with renamed runs is renaming the zipped
pairs' runs. -/
theorem zip_map_map {α β : Type} (φ : β → β) :
    ∀ (slots : List α) (runs : List (List β)),
      slots.zip (runs.map (List.map φ)) =
        (slots.zip runs).map (fun p => (p.1, p.2.map φ))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | slot :: slots, run :: runs => by
      simp only [List.map_cons, List.zip_cons_cons]
      rw [zip_map_map φ slots runs]

theorem orFormula_rename (ρ : Nat → Nat) :
    ∀ fs : List Formula,
      (orFormula fs).rename ρ =
        orFormula (fs.map (Formula.rename ρ))
  | [] => rfl
  | f :: fs => by
      simp only [orFormula, List.foldr_cons, List.map_cons,
        Formula.rename]
      congr 1
      exact orFormula_rename ρ fs

/-- Renaming a size-vector formula renames the size term and
each alternative's check; the enumerated vectors and their
ground terms do not move. -/
theorem segmentSizesFormula_rename (ρ : Nat → Nat)
    (arities : List SlotArity) (actual : Nat) (term : Term)
    (check : List Int → Formula) :
    (segmentSizesFormula arities actual term check).rename ρ =
      segmentSizesFormula arities actual (term.rename ρ)
        (fun sizes => (check sizes).rename ρ) := by
  unfold segmentSizesFormula
  have hground : ∀ sizes : List Int,
      (segmentTerm sizes).rename ρ = segmentTerm sizes :=
    fun sizes => Term.rename_eq_of_ground ρ
      (segmentTerm_isGround sizes)
  simp only [Formula.rename, orFormula_rename, List.map_map]
  congr 2
  apply List.map_congr_left
  intro sizes _
  simp only [Function.comp_apply, Formula.rename, hground]

/-- The segmented port identification. The derived record's
segment-size attribute is the renamed size term, and the
size-vector formula renames with it: the same alternatives are
enumerated on both sides, ground or not, and each alternative's
runs correspond item by item. Without the declared segment
slot this is the count-bound identification above. -/
theorem segmentedPortsResidual_renameApart
    {k : Nat} {declared : List Nat} {schema : OpSchema}
    {segmentName : String} {slots : List PortSlot}
    {terms : List (Option Term)} {op : Operation}
    (hdeclared : ∀ slot ∈ slots,
      ∀ v ∈ slot.constraint.vars, v ∈ declared)
    (hself : Satisfaction.selfVar ∈ declared)
    (hcarried : ∀ term ∈ terms, ∀ t ∈ term, ∀ u ∈ t.vars,
      shiftApart k u ∉ declared)
    (hsegmentTerm : ∀ p ∈ op.inherentAttrs, p.1 = segmentName →
      ∀ u ∈ p.2.vars, shiftApart k u ∉ declared) :
    (segmentedPortsResidual schema segmentName slots
        (terms.map
          (Option.map (Term.rename (shiftApart k))))
        { op with
          inherentAttrs := op.inherentAttrs.map
            (fun p => (p.1, p.2.rename (shiftApart k))) }).rename
        (declaredShift k declared) =
      (segmentedPortsResidual schema segmentName slots terms
        op).rename (shiftApart k) := by
  unfold segmentedPortsResidual
  by_cases hsegment :
      segmentName ∉ schema.inherentAttrs.map AttrSlot.name
  · simp only [hsegment, if_true]
    exact bindingResidual_portFormula_renameApart hdeclared
      hself hcarried
  · simp only [hsegment, if_false]
    have hfilter :
        (op.inherentAttrs.map
            (fun p => (p.1, p.2.rename (shiftApart k)))).filter
            (fun p => p.1 = segmentName) =
          (op.inherentAttrs.filter
            (fun p => p.1 = segmentName)).map
            (fun p => (p.1, p.2.rename (shiftApart k))) := by
      rw [List.filter_map]
      congr 1
    rw [hfilter]
    cases hcases : op.inherentAttrs.filter
        (fun p => p.1 = segmentName) with
    | nil => simp [Formula.rename]
    | cons p ps =>
        cases ps with
        | cons q qs => simp [Formula.rename]
        | nil =>
            obtain ⟨name, term⟩ := p
            simp only [List.map_cons, List.map_nil,
              List.length_map, segmentSizesFormula_rename]
            have hterm : (term.rename (shiftApart k)).rename
                  (declaredShift k declared) =
                term.rename (shiftApart k) := by
              apply Term.rename_eq_of_fixes
              intro w hw
              obtain ⟨u, hu, rfl⟩ := Term.mem_vars_rename.mp hw
              apply declaredShift_of_not_mem
              have hmem : (name, term) ∈
                  op.inherentAttrs.filter
                    (fun p => p.1 = segmentName) := by
                rw [hcases]; simp
              have hname : name = segmentName := by
                have h := (List.mem_filter.mp hmem).2
                simpa using h
              exact hsegmentTerm (name, term)
                (List.mem_of_mem_filter hmem) hname u hu
            rw [hterm]
            congr 1
            funext sizes
            simp only [andFormula_rename, List.map_map]
            rw [segmentRuns_map_rename, zip_map_map,
              List.map_map]
            congr 1
            apply List.map_congr_left
            intro p hp
            obtain ⟨slot, run⟩ := p
            simp only [Function.comp_apply]
            have hslot : slot ∈ slots :=
              (List.of_mem_zip hp).1
            have hrun :
                run ∈ Satisfaction.segmentRuns sizes terms :=
              (List.of_mem_zip hp).2
            rw [andFormula_rename, andFormula_rename,
              List.map_map, List.map_map, List.map_map]
            congr 1
            apply List.map_congr_left
            intro term hterm
            exact
              portFormula_renameApart_eq_rename_declaredShift
                (hdeclared slot hslot) hself
                (hcarried term (mem_segmentRuns hrun hterm))

/-- Ground obligations rename to themselves: a frozen verdict
mentions no variable, so the mixed renaming and the uniform
shift both leave it unchanged. Identifying the two records'
ground obligations is therefore not a formula question but a
verdict question — whether the verdict frozen by derivation
from the renamed definition equals the verdict frozen by the
original derivation — named below. -/
theorem verdictFormula_rename (ρ : Nat → Nat) (v : Verdict) :
    (verdictFormula v).rename ρ = verdictFormula v := by
  cases v <;> simp [verdictFormula, unknownFormula,
    Formula.rename]

/-- The boundary-slot identification: the derived record's
boundary slot fixes the conventional self variable to the
shifted boundary type, the renamed record's fixes the shifted
self identity to the same shifted type, and the mixed renaming
declaring only the self identity carries the first to the
second. Boundary variables are carried variables here, not
declared parameters, so they do not shift twice. -/
theorem boundarySlot_constraint_renameApart (k : Nat)
    (boundaryType : Term) :
    (Formula.eq (.var Satisfaction.selfVar)
        (boundaryType.rename (shiftApart k))).rename
        (declaredShift k [Satisfaction.selfVar]) =
      Formula.eq (.var (shiftApart k Satisfaction.selfVar))
        (boundaryType.rename (shiftApart k)) := by
  have hfixes :
      ∀ w ∈ (boundaryType.rename (shiftApart k)).vars,
        declaredShift k [Satisfaction.selfVar] w = w := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Term.mem_vars_rename.mp hw
    by_cases hw0 : shiftApart k v = Satisfaction.selfVar
    · have hk : k = 0 := by
        simp only [shiftApart, Satisfaction.selfVar] at hw0
        omega
      subst hk
      simp [declaredShift, shiftApart, Satisfaction.selfVar]
    · exact declaredShift_of_not_mem (by
        simp [hw0])
  simp only [Formula.rename, Term.rename,
    Term.rename_eq_of_fixes hfixes,
    declaredShift_of_mem (show Satisfaction.selfVar ∈
      [Satisfaction.selfVar] by simp)]

/-- The collision condition is necessary, concretely. With
shift ten, a declared parameter named eleven, and a carried
variable named one, the derived slot obligation mentions the
name eleven in both jobs — declared parameter and shifted
carried variable — and accepts under the corresponding
environment, which reads eleven as the renamed record's
twenty-one. The renamed obligation keeps the two names apart
and rejects under that environment, which assigns them
different types. No corresponding environment identifies the
two, because the derived record has one name where the
renamed record has two; the hypothesis excluding a shifted
carried variable from the declared names is what stands
between identification and this manufacture. -/
example :
    ((Formula.eq (.var 11) (.var Satisfaction.selfVar)).instantiate
        ((Term.var 1).rename (shiftApart 10))).eval
        (fun w => (fun v =>
          if v = 11 then
            some (.ctor .type ⟨"builtin", "i32"⟩ [])
          else if v = 21 then
            some (.ctor .type ⟨"builtin", "i64"⟩ [])
          else none) (declaredShift 10 [0, 11] w))
        (fun _ => .unknown) = .accept ∧
      (((Formula.eq (.var 11)
          (.var Satisfaction.selfVar)).instantiate
          (.var 1)).rename (shiftApart 10)).eval
        (fun v =>
          if v = 11 then
            some (.ctor .type ⟨"builtin", "i32"⟩ [])
          else if v = 21 then
            some (.ctor .type ⟨"builtin", "i64"⟩ [])
          else none)
        (fun _ => .unknown) = .reject := by
  constructor <;>
    simp [Formula.instantiate, Formula.substVar, Formula.rename,
      Formula.eval, Term.rename, Term.subst, Term.isGround,
      Term.beq, Term.beqList, declaredShift, shiftApart,
      Satisfaction.selfVar, Satisfaction.selfEnv, varSubst]

/-! ## Ground-obligation invariance under renaming

Ground obligations rename to themselves, so identifying the two
records' ground obligations is verdict invariance under renaming
the definition. Renaming is not instantiation: the shift is
injective and neither grounds nor ungrounds a term, so a frozen
verdict that instantiation could only preserve at decided values
is invariant here in all three values. The proof route is the
left inverse: unshifting a renamed body recovers the original
body exactly, so decided-value preservation under substitution,
applied in both directions, excludes a decided verdict on either
side that the other side does not share. An undecided component
therefore stays undecided; renaming decides nothing. -/

/-- The left inverse of the shift, as a substitution
environment: names at or above the bound read their unshifted
name, names below it are unassigned. Applied to a renamed body
it recovers the original, because every variable there sits at
or above the bound. -/
def unshiftEnv (k : Nat) : BoundaryAssignment :=
  fun v => if k ≤ v then some (.var (v - k)) else none

mutual

/-- Unshifting a renamed term recovers the term. -/
theorem Term.subst_unshiftEnv_rename_shiftApart (k : Nat) :
    ∀ t : Term,
      (t.rename (shiftApart k)).subst (unshiftEnv k) = t
  | .ctor s id ps => by
      simp only [Term.rename, Term.subst]
      congr 1
      exact Term.subst_unshiftEnv_rename_shiftApart_list k ps
  | .var v => by
      simp [Term.rename, Term.subst, unshiftEnv, shiftApart]
  | .int _ => by simp [Term.rename, Term.subst]
  | .str _ => by simp [Term.rename, Term.subst]

theorem Term.subst_unshiftEnv_rename_shiftApart_list
    (k : Nat) :
    ∀ ps : List Term,
      (ps.map (Term.rename (shiftApart k))).map
          (Term.subst (unshiftEnv k)) = ps
  | [] => rfl
  | p :: ps => by
      simp [Term.subst_unshiftEnv_rename_shiftApart k p,
        Term.subst_unshiftEnv_rename_shiftApart_list k ps]

end

/-- Unshifting a shifted term recovers the term: shift
substitution is renaming, and unshifting undoes it. -/
theorem Term.subst_unshiftEnv_subst_shiftEnv (k : Nat)
    (t : Term) :
    (t.subst (shiftEnv k)).subst (unshiftEnv k) = t := by
  rw [Term.subst_shiftEnv]
  exact Term.subst_unshiftEnv_rename_shiftApart k t

/-- Unshifting a shifted typed-definition list recovers it,
identity by identity. -/
theorem map_pair_subst_unshiftEnv_shiftEnv {α : Type}
    (k : Nat) (ps : List (α × Term)) :
    ps.map (fun p => (p.1,
      (p.2.subst (shiftEnv k)).subst (unshiftEnv k))) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, t⟩ := p
      simp [Term.subst_unshiftEnv_subst_shiftEnv k t, ih]

mutual

/-- Unshifting a shifted region recovers the region: renaming
a definition and unshifting its body is the identity on the
body, structure and carried terms alike. -/
theorem Region.instantiateTerms_unshiftEnv_shiftEnv
    (k : Nat) : ∀ r : Region,
      (r.instantiateTerms (shiftEnv k)).instantiateTerms
          (unshiftEnv k) = r
  | ⟨kind, blocks⟩ => by
      simp only [Region.instantiateTerms, List.map_map,
        Function.comp_def]
      congr 1
      nth_rewrite 2 [← List.map_id blocks]
      apply List.map_congr_left
      intro b _
      exact Block.instantiateTerms_unshiftEnv_shiftEnv k b

theorem Block.instantiateTerms_unshiftEnv_shiftEnv
    (k : Nat) : ∀ b : Block,
      (b.instantiateTerms (shiftEnv k)).instantiateTerms
          (unshiftEnv k) = b
  | ⟨id, args, ops⟩ => by
      simp only [Block.instantiateTerms, List.map_map,
        Function.comp_def, map_pair_subst_unshiftEnv_shiftEnv]
      congr 1
      nth_rewrite 2 [← List.map_id ops]
      apply List.map_congr_left
      intro op _
      exact Operation.instantiateTerms_unshiftEnv_shiftEnv k op

theorem Operation.instantiateTerms_unshiftEnv_shiftEnv
    (k : Nat) : ∀ op : Operation,
      (op.instantiateTerms (shiftEnv k)).instantiateTerms
          (unshiftEnv k) = op
  | ⟨decl, operands, results, properties, inherentAttrs,
      discardableAttrs, successors, regions⟩ => by
      simp only [Operation.instantiateTerms, List.map_map,
        Function.comp_def, map_pair_subst_unshiftEnv_shiftEnv]
      congr 1
      nth_rewrite 2 [← List.map_id regions]
      apply List.map_congr_left
      intro r _
      exact Region.instantiateTerms_unshiftEnv_shiftEnv k r

end

/-- Decided-value preservation in both directions is equality
in all three values: if neither side can hold a decided
verdict the other does not share, the undecided middle is
shared as well. This is what the shift's left inverse buys
over a general witness, which has no inverse and may decide
the middle. -/
theorem verdict_eq_of_decided_preserved_both {a b : Verdict}
    (h₁ : ∀ v : Verdict, v ≠ .unknown → a = v → b = v)
    (h₂ : ∀ v : Verdict, v ≠ .unknown → b = v → a = v) :
    b = a := by
  cases a with
  | accept => exact h₁ .accept (by simp) rfl
  | reject => exact h₁ .reject (by simp) rfl
  | unknown =>
      cases b with
      | accept =>
          have h := h₂ .accept (by simp) rfl
          simp at h
      | reject =>
          have h := h₂ .reject (by simp) rfl
          simp at h
      | unknown => rfl

/-- Segmented count verdicts are invariant under the shift in
all three values: a ground size term is fixed by renaming, a
non-ground one stays non-ground, and neither side decides
what the other leaves undecided. -/
theorem segmentedCountVerdict_shiftEnv (k : Nat)
    (schema : OpSchema) (segmentName : String)
    (arities : List SlotArity) (actual : Nat) (op : Operation) :
    segmentedCountVerdict schema segmentName arities actual
        (op.instantiateTerms (shiftEnv k)) =
      segmentedCountVerdict schema segmentName arities actual
        op := by
  apply verdict_eq_of_decided_preserved_both
  · intro v hv h
    exact segmentedCountVerdict_instantiateTerms_of_decided
      hv h
  · intro v hv h
    have h' := segmentedCountVerdict_instantiateTerms_of_decided
      (env := unshiftEnv k) hv h
    rwa [Operation.instantiateTerms_unshiftEnv_shiftEnv] at h'

theorem segmentedCountResidual_shiftEnv (k : Nat)
    (schema : OpSchema) (segmentName : String)
    (arities : List SlotArity) (actual : Nat) (op : Operation) :
    segmentedCountResidual schema segmentName arities actual
        (op.instantiateTerms (shiftEnv k)) =
      (segmentedCountResidual schema segmentName arities actual
        op).rename (shiftApart k) := by
  unfold segmentedCountResidual
  by_cases hdeclared :
      segmentName ∈ schema.inherentAttrs.map AttrSlot.name
  · rw [if_neg (by simpa using hdeclared),
      if_neg (by simpa using hdeclared),
      Operation.inherentAttrs_filter_instantiateTerms]
    cases hfilter :
        op.inherentAttrs.filter (fun p => p.1 = segmentName) with
    | nil => simp [hfilter, Formula.rename]
    | cons p ps =>
        cases ps with
        | cons q qs => simp [hfilter, Formula.rename]
        | nil =>
            obtain ⟨name, term⟩ := p
            simp only [hfilter, List.map_cons, List.map_nil,
              segmentSizesFormula_rename, Term.subst_shiftEnv,
              Formula.rename]
  · rw [if_pos (by simpa using hdeclared),
      if_pos (by simpa using hdeclared), verdictFormula_rename]

/-- Conformance obligations derived from a renamed definition
are the renamed obligations of the original record, obligation
for obligation: counts, presence, and channel disjointness are
ground structure renaming leaves unchanged, and the segmented
count formulas rename with their size terms. -/
theorem conformanceObligations_shiftEnv (k : Nat)
    (knownDiscardable : List String) (schema : OpSchema)
    (op : Operation) :
    conformanceObligations knownDiscardable schema
        (op.instantiateTerms (shiftEnv k)) =
      (conformanceObligations knownDiscardable schema op).map
        (ResidualObligation.rename (shiftApart k)) := by
  unfold conformanceObligations
  simp only [List.map_cons, List.map_nil,
    ResidualObligation.rename, verdictFormula_rename]
  rw [Operation.decl_instantiateTerms,
    Operation.operands_length_instantiateTerms,
    Operation.results_length_instantiateTerms,
    Operation.regions_length_instantiateTerms,
    Operation.successors_length_instantiateTerms,
    Operation.properties_names_instantiateTerms,
    Operation.inherentAttrs_names_instantiateTerms,
    Operation.discardableAttrs_names_instantiateTerms,
    regionBlockCountsVerdict_instantiateTerms,
    segmentedCountResidual_shiftEnv,
    segmentedCountResidual_shiftEnv]

/-- Carried-type verdicts are invariant under the shift in
all three values: a ground type constructor stays ground, a
wrong sort stays wrong, and an unresolved variable stays
unresolved under its shifted name. -/
theorem typeTermVerdict_shiftEnv (k : Nat) (t : Term) :
    Typing.typeTermVerdict (t.subst (shiftEnv k)) =
      Typing.typeTermVerdict t := by
  apply verdict_eq_of_decided_preserved_both
  · intro v hv h
    exact typeTermVerdict_subst_of_decided _ hv h
  · intro v hv h
    have h' := typeTermVerdict_subst_of_decided
      (env := unshiftEnv k) hv h
    rwa [Term.subst_unshiftEnv_subst_shiftEnv] at h'

/-- Type-match verdicts are invariant under the shift:
identity of carried types is preserved by the injective
renaming, ground mismatch stays ground mismatch, and a
missing definition stays missing. -/
theorem typeMatchVerdict_shiftEnv (k : Nat)
    (types : List (ValueId × Term)) (v : ValueId)
    (expected : Term) :
    Typing.typeMatchVerdict
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k)))) v
        (expected.subst (shiftEnv k)) =
      Typing.typeMatchVerdict types v expected := by
  apply verdict_eq_of_decided_preserved_both
  · intro w hw h
    exact typeMatchVerdict_subst_of_decided _ hw h
  · intro w hw h
    have h' := typeMatchVerdict_subst_of_decided
      (env := unshiftEnv k) hw h
    rw [List.map_map] at h'
    simp only [Function.comp_def,
      Term.subst_unshiftEnv_subst_shiftEnv] at h'
    simpa using h'

/-- Identity consistency is invariant under the shift:
conflicting ground types stay conflicting, identical
unresolved types stay identical, and no conflict is created
or dissolved by renaming. -/
theorem consistencyVerdict_shiftEnv (k : Nat)
    (types : List (ValueId × Term)) :
    Typing.consistencyVerdict
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k)))) =
      Typing.consistencyVerdict types := by
  apply verdict_eq_of_decided_preserved_both
  · intro v hv h
    exact consistencyVerdict_subst_of_decided _ hv h
  · intro v hv h
    have h' := consistencyVerdict_subst_of_decided
      (env := unshiftEnv k) hv h
    rw [List.map_map] at h'
    simp only [Function.comp_def] at h'
    rw [map_pair_subst_unshiftEnv_shiftEnv] at h'
    exact h'

/-- Successor-edge verdicts are invariant under the shift at
every depth: target resolution and counts are structure, and
each forwarded type match is invariant. -/
theorem regionSuccessorVerdicts_shiftEnv (k : Nat)
    (types : List (ValueId × Term)) (r : Region) :
    allVerdict (Typing.regionSuccessorVerdicts
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (r.instantiateTerms (shiftEnv k))) =
      allVerdict (Typing.regionSuccessorVerdicts types r) := by
  apply verdict_eq_of_decided_preserved_both
  · intro v hv h
    exact regionSuccessorVerdicts_subst_of_decided _ _ _ hv _ h
  · intro v hv h
    have h' := regionSuccessorVerdicts_subst_of_decided
      (unshiftEnv k) _ _ hv _ h
    rw [Region.instantiateTerms_unshiftEnv_shiftEnv,
      List.map_map] at h'
    simp only [Function.comp_def] at h'
    rw [map_pair_subst_unshiftEnv_shiftEnv] at h'
    exact h'

/-- Typing obligations are invariant under renaming the
definition, obligation for obligation: identity consistency,
carried type terms, boundary output types, and successor edge
types each recompute to their frozen verdicts, undecided
components included. -/
theorem typingObligations_renameApart (k : Nat)
    (d : Definition) :
    typingObligations (d.renameApart k) =
      typingObligations d := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  have htypes :
      (inputs.map (fun p =>
          (p.1, p.2.subst (shiftEnv k))) ++
        Typing.regionTypedDefs
          (body.instantiateTerms (shiftEnv k))) =
        (inputs ++ Typing.regionTypedDefs body).map
          (fun p => (p.1, p.2.subst (shiftEnv k))) := by
    rw [Typing.regionTypedDefs_instantiateTerms,
      List.map_append]
  have hcarried :
      allVerdict (((inputs ++
          Typing.regionTypedDefs body).map
          (fun p => (p.1, p.2.subst (shiftEnv k)))).map
          (fun p => Typing.typeTermVerdict p.2)) =
        allVerdict ((inputs ++
          Typing.regionTypedDefs body).map
          (fun p => Typing.typeTermVerdict p.2)) := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact typeTermVerdict_shiftEnv k p.2
  have hboundary :
      allVerdict ((outputs.map
          (fun p => (p.1, p.2.subst (shiftEnv k)))).map
          (fun p => Verdict.and
            (Typing.typeTermVerdict p.2)
            (Typing.typeMatchVerdict
              ((inputs ++ Typing.regionTypedDefs body).map
                (fun q => (q.1, q.2.subst (shiftEnv k))))
              p.1 p.2))) =
        allVerdict (outputs.map (fun p => Verdict.and
          (Typing.typeTermVerdict p.2)
          (Typing.typeMatchVerdict
            (inputs ++ Typing.regionTypedDefs body)
            p.1 p.2))) := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    obtain ⟨v, t⟩ := p
    simp only [Function.comp_def]
    rw [typeTermVerdict_shiftEnv, typeMatchVerdict_shiftEnv]
  unfold typingObligations Definition.renameApart
  dsimp only
  simp only [← Term.subst_shiftEnv]
  rw [htypes, consistencyVerdict_shiftEnv, hcarried,
    hboundary, regionSuccessorVerdicts_shiftEnv]

/-- Structural obligations are invariant under renaming the
definition, obligation for obligation: duplicate definitions,
undefined uses, and region shape read identities, kinds, and
successor targets, none of which renaming touches. -/
theorem structuralObligations_renameApart
    (env : Environment) (k : Nat) (d : Definition) :
    structuralObligations env (d.renameApart k) =
      structuralObligations env d := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  unfold structuralObligations Definition.renameApart
  dsimp only
  rw [map_fst_map_pair, map_fst_map_pair,
    Graph.regionDefs_instantiateTerms,
    Graph.regionUses_instantiateTerms,
    regionShapeObligations_instantiateTerms]

/-- Boundary-output scope is invariant under renaming: the
outer identities, top-level definitions, region kind, entry
identity, and visibility are structure. -/
theorem dominanceOutputVerdict_renameApart (k : Nat)
    (d : Definition) (v : ValueId) :
    dominanceOutputVerdict (d.renameApart k).graph v =
      dominanceOutputVerdict d.graph v := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  unfold dominanceOutputVerdict Definition.renameApart
  exact Dominance.outputVerdict_instantiateTerms _ inputs outputs
    _ body v _

theorem dominanceObligations_renameApart (k : Nat)
    (d : Definition) :
    dominanceObligations (d.renameApart k) =
      dominanceObligations d := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  unfold dominanceObligations Definition.renameApart
  dsimp only
  rw [map_fst_map_pair,
    dominanceRegionObligations_instantiateTerms]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro o _
  obtain ⟨v, t⟩ := o
  simp only [Function.comp_def]
  exact congrArg
    (fun w => (⟨.boundaryOutputScope, id,
      verdictFormula w⟩ : ResidualObligation))
    (dominanceOutputVerdict_renameApart k
      ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ v)

/-- Forwarding verdicts are invariant under the shift in all
three values: count is structure, and each forwarded type
match is invariant. -/
theorem yieldVerdict_shiftEnv (k : Nat)
    (types target : List (ValueId × Term))
    (operands : List ValueId) :
    Yield.yieldVerdict
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (target.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        operands =
      Yield.yieldVerdict types target operands := by
  apply verdict_eq_of_decided_preserved_both
  · intro v hv h
    exact yieldVerdict_subst_of_decided _ hv h
  · intro v hv h
    have h' := yieldVerdict_subst_of_decided
      (env := unshiftEnv k) hv h
    rw [List.map_map, List.map_map] at h'
    simp only [Function.comp_def] at h'
    rw [map_pair_subst_unshiftEnv_shiftEnv,
      map_pair_subst_unshiftEnv_shiftEnv] at h'
    exact h'

/-- Per-edge yield obligations are invariant under the shift:
the dropped prefix is a count, target resolution commutes
with instantiation, and each target's forwarding verdict is
invariant, multi-target edges included. -/
theorem yieldEdgeObligations_shiftEnv (k : Nat)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat)
    (e : Yield.Edge) (op : Operation) :
    yieldEdgeObligations
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (parent.map (Operation.instantiateTerms (shiftEnv k)))
        regionIndex e (op.instantiateTerms (shiftEnv k)) =
      yieldEdgeObligations types parent regionIndex e op := by
  have hparent :
      (parent.map (Operation.instantiateTerms (shiftEnv k))).map
          Operation.decl =
        parent.map Operation.decl := by
    cases parent with
    | none => rfl
    | some p => simp [Operation.decl_instantiateTerms]
  unfold yieldEdgeObligations
  rw [hparent, Operation.decl_instantiateTerms,
    Operation.operands_length_instantiateTerms,
    Operation.operands_instantiateTerms]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [Yield.resolveTarget_instantiateTerms]
  cases htarget : Yield.resolveTarget parent t with
  | none => simp [htarget]
  | some target =>
      simp only [htarget, Option.map_some]
      rw [yieldVerdict_shiftEnv]

/-- Yield obligations of a region are invariant under the
shift at every depth: edge matching is by declaration
identity, which renaming fixes, and nested regions are judged
under their renamed holders. -/
theorem yieldRegionObligations_shiftEnv (k : Nat)
    (registry : List Yield.Edge)
    (types : List (ValueId × Term))
    (parent : Option Operation) (regionIndex : Nat)
    (r : Region) :
    yieldRegionObligations registry
        (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
        (parent.map (Operation.instantiateTerms (shiftEnv k)))
        regionIndex (r.instantiateTerms (shiftEnv k)) =
      yieldRegionObligations registry types parent
        regionIndex r := by
  induction parent, regionIndex, r using
      Yield.regionVerdicts.induct
    (motive2 := fun parent regionIndex b =>
      yieldBlockObligations registry
          (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
          (parent.map
            (Operation.instantiateTerms (shiftEnv k)))
          regionIndex (b.instantiateTerms (shiftEnv k)) =
        yieldBlockObligations registry types parent
          regionIndex b)
    (motive3 := fun parent regionIndex op =>
      yieldOpObligations registry
          (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
          (parent.map
            (Operation.instantiateTerms (shiftEnv k)))
          regionIndex (op.instantiateTerms (shiftEnv k)) =
        yieldOpObligations registry types parent
          regionIndex op)
    (motive4 := fun parent regionIndex regions =>
      yieldRegionsObligations registry
          (types.map (fun p => (p.1, p.2.subst (shiftEnv k))))
          (parent.instantiateTerms (shiftEnv k)) regionIndex
          (regions.map
            (Region.instantiateTerms (shiftEnv k))) =
        yieldRegionsObligations registry types parent
          regionIndex regions) with
  | case1 parent regionIndex kind blocks ih =>
      simp only [Region.instantiateTerms,
        yieldRegionObligations, List.flatMap_map]
      exact List.flatMap_congr ih
  | case2 parent regionIndex id args ops ih =>
      simp only [Block.instantiateTerms,
        yieldBlockObligations, List.flatMap_map]
      exact List.flatMap_congr ih
  | case3 parent regionIndex op _ ih =>
      have hparent :
          (parent.map
              (Operation.instantiateTerms (shiftEnv k))).map
              Operation.decl =
            parent.map Operation.decl := by
        cases parent with
        | none => rfl
        | some p => simp [Operation.decl_instantiateTerms]
      have hregions :
          (op.instantiateTerms (shiftEnv k)).regions =
            op.regions.map
              (Region.instantiateTerms (shiftEnv k)) := by
        cases op; simp [Operation.instantiateTerms]
      simp only [yieldOpObligations, hparent,
        Operation.decl_instantiateTerms, hregions]
      congr 1
      · apply List.flatMap_congr
        intro e _
        exact yieldEdgeObligations_shiftEnv k types parent
          regionIndex e op
  | case4 parent regionIndex =>
      simp [yieldRegionsObligations]
  | case5 parent regionIndex region regions ih1 ih2 =>
      simp only [List.map_cons, yieldRegionsObligations]
      rw [show (some (parent.instantiateTerms (shiftEnv k)) :
            Option Operation) =
          (some parent).map
            (Operation.instantiateTerms (shiftEnv k)) from rfl,
        ih1, ih2]

/-- Yield obligations are invariant under renaming the
definition, obligation for obligation, under the same
registry the graph judgment consumes. -/
theorem yieldObligations_renameApart (k : Nat)
    (registry : List Yield.Edge) (d : Definition) :
    yieldObligations registry (d.renameApart k) =
      yieldObligations registry d := by
  obtain ⟨id, ⟨⟨inputs, outputs⟩, body⟩, provenance⟩ := d
  have htypes :
      (inputs.map (fun p =>
          (p.1, p.2.subst (shiftEnv k))) ++
        Typing.regionTypedDefs
          (body.instantiateTerms (shiftEnv k))) =
        (inputs ++ Typing.regionTypedDefs body).map
          (fun p => (p.1, p.2.subst (shiftEnv k))) := by
    rw [Typing.regionTypedDefs_instantiateTerms,
      List.map_append]
  unfold yieldObligations Definition.renameApart
  dsimp only
  simp only [← Term.subst_shiftEnv]
  rw [htypes]
  exact yieldRegionObligations_shiftEnv k registry _ none 0
    body

/-- Entry-predecessor obligations are invariant under the
shift: successor edges and the entry identity are structure. -/
theorem entryPredecessorObligation_shiftEnv (k : Nat)
    (owner : CtorId) (r : Region) :
    (⟨.entryPredecessor, owner, verdictFormula
        (WellFormed.entryPredecessorVerdict
          (r.instantiateTerms (shiftEnv k)))⟩ :
        ResidualObligation) =
      ⟨.entryPredecessor, owner, verdictFormula
        (WellFormed.entryPredecessorVerdict r)⟩ := by
  rw [entryPredecessorVerdict_instantiateTerms]

/-- Terminator-discipline obligations are invariant under
the shift: operation identities, successor presence, and
block shape are structure. -/
theorem terminatorObligation_shiftEnv (k : Nat)
    (ctx : DeclarationContext) (owner : CtorId)
    (singleBlock : Bool) (noTerminator : Verdict) (b : Block) :
    (⟨.terminatorDiscipline, owner, verdictFormula
        (WellFormed.blockVerdict ctx singleBlock noTerminator
          (b.instantiateTerms (shiftEnv k)))⟩ :
        ResidualObligation) =
      ⟨.terminatorDiscipline, owner, verdictFormula
        (WellFormed.blockVerdict ctx singleBlock noTerminator
          b)⟩ := by
  rw [blockVerdict_instantiateTerms]

/-- Region-kind agreement obligations are invariant under
the shift: declared kinds against actual kinds mention no
carried term. -/
theorem regionKindObligation_shiftEnv (k : Nat)
    (slots : List RegionSlot) (op : Operation) :
    (⟨.regionKindAgreement, op.decl, verdictFormula
        (regionKindsVerdict slots
          (op.instantiateTerms (shiftEnv k)).regions)⟩ :
        ResidualObligation) =
      ⟨.regionKindAgreement, op.decl, verdictFormula
        (regionKindsVerdict slots op.regions)⟩ := by
  rw [regionKindsVerdict_instantiateTerms]

/-- The context obligation is invariant under renaming the
definition: it mentions the context and the definition
identity, neither of which renaming touches. -/
theorem contextObligation_renameApart (k : Nat)
    (ctx : DeclarationContext) (d : Definition) :
    (⟨.contextWellFormed, (d.renameApart k).id,
        verdictFormula ctx.wellFormedVerdict⟩ :
        ResidualObligation) =
      ⟨.contextWellFormed, d.id,
        verdictFormula ctx.wellFormedVerdict⟩ := by
  obtain ⟨id, graph, provenance⟩ := d
  rfl

#print axioms conformanceObligations_shiftEnv
#print axioms typingObligations_renameApart
#print axioms structuralObligations_renameApart
#print axioms dominanceObligations_renameApart
#print axioms yieldObligations_renameApart

/-! What remains named after this identification is the
fuel-adequacy boundary below. Formula
obligations — whole-operation, attribute values, count-bound
and segmented ports, region and successor bindings, boundary
slots — are identified under corresponding environments,
declared parameters reading their shifted names and shifted
carried variables reading themselves, under the collision
condition the counterexample shows necessary. Ground obligations rename to
themselves, so their identification is verdict invariance
under renaming the definition, proved above for every ground
family other than the trait family and in
`Essence.ResidualTraitRename` for the trait family, structured
component included. Closing the record identification still
waits on the fuel-adequacy boundary; no syntactic record
equality is claimed, and the refinement remains strict. -/

#print axioms
  Formula.instantiate_renameApart_eq_rename_declaredShift
#print axioms Formula.instantiate_renameApart_eval_corresponding
#print axioms Formula.renameApart_eval_corresponding
#print axioms attrResidual_renameApart_eq_rename_declaredShift
#print axioms bindingResidual_portFormula_renameApart
#print axioms bindingResidual_constraint_renameApart
#print axioms segmentedPortsResidual_renameApart
#print axioms boundarySlot_constraint_renameApart


end Essence
