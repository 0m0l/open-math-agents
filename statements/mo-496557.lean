import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Topology.Compactification.StoneCech

/-!
# Which sets of sentences can be "continuously" decided in an ultraproduct?

Source: https://mathoverflow.net/questions/496557
Author: Noah Schweber

For a sequence `A = (Aᵢ)_{i ∈ ℕ}` of structures in a common first-order language `L`, call a
sentence `φ` of full second-order logic *L-clopen* with respect to `A` if the set of ultrafilters
`u ∈ βℕ` whose ultraproduct `∏ Aᵢ / u` satisfies `φ` is clopen in `Ultrafilter ℕ`, and
*nonprincipally L-clopen* if its restriction to the nonprincipal ultrafilters `βℕ \ ℕ` is clopen
in the subspace topology. Does there exist, for every `n : ℕ`, a first-order language `L` and a
sequence `A` of nonempty `L`-structures such that every `Σ^1_n` sentence is L-clopen with respect
to `A` while some `Σ^1_{n+1}` sentence is not? And does the same hold when `βℕ` is replaced by
`βℕ \ ℕ`?
-/

namespace OMA.S_mo_496557

/-- Second-order formulas over a first-order language `L`, indexed by the arity list `ctx` of free
second-order relation variables and the number `m` of free first-order variables. -/
inductive SOFormula (L : FirstOrder.Language.{0, 0}) : List ℕ → ℕ → Type
  | falsum {ctx : List ℕ} {m : ℕ} : SOFormula L ctx m
  | equal {ctx : List ℕ} {m : ℕ} : L.Term (Fin m) → L.Term (Fin m) → SOFormula L ctx m
  | rel {ctx : List ℕ} {m k : ℕ} :
      L.Relations k → (Fin k → L.Term (Fin m)) → SOFormula L ctx m
  | relVar {ctx : List ℕ} {m : ℕ} (j : Fin ctx.length) :
      (Fin (ctx.get j) → L.Term (Fin m)) → SOFormula L ctx m
  | imp {ctx : List ℕ} {m : ℕ} : SOFormula L ctx m → SOFormula L ctx m → SOFormula L ctx m
  | allFO {ctx : List ℕ} {m : ℕ} : SOFormula L ctx (m + 1) → SOFormula L ctx m
  | allSO {ctx : List ℕ} {m : ℕ} (r : ℕ) : SOFormula L (r :: ctx) m → SOFormula L ctx m
  | exSO {ctx : List ℕ} {m : ℕ} (r : ℕ) : SOFormula L (r :: ctx) m → SOFormula L ctx m

/-- A second-order sentence over `L` has no free relation or individual variables. -/
abbrev SOSentence (L : FirstOrder.Language.{0, 0}) : Type := SOFormula L [] 0

/-- Interpretation environment for free second-order relation variables over a carrier `M`. -/
def RelEnv (M : Type) : List ℕ → Type
  | [] => PUnit
  | r :: ctx => Set (Fin r → M) × RelEnv M ctx

/-- Lookup of the `j`-th relation variable in a `RelEnv`. -/
def RelEnv.get {M : Type} :
    {ctx : List ℕ} → RelEnv M ctx → (j : Fin ctx.length) → Set (Fin (ctx.get j) → M)
  | _ :: _, (S, _), ⟨0, _⟩ => S
  | _ :: _, (_, env), ⟨j + 1, h⟩ => env.get ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Standard (full) second-order satisfaction in an `L`-structure `M`. -/
def SOFormula.Realize {L : FirstOrder.Language.{0, 0}} (M : Type) [L.Structure M] :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → RelEnv M ctx → (Fin m → M) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal t₁ t₂, _, v => t₁.realize v = t₂.realize v
  | _, _, .rel R ts, _, v =>
      FirstOrder.Language.Structure.RelMap R (fun i => (ts i).realize v)
  | _, _, .relVar j ts, env, v => (fun i => (ts i).realize v) ∈ env.get j
  | _, _, .imp φ ψ, env, v => φ.Realize M env v → ψ.Realize M env v
  | _, _, .allFO φ, env, v => ∀ x : M, φ.Realize M env (Fin.cons x v)
  | _, _, .allSO r φ, env, v => ∀ S : Set (Fin r → M), φ.Realize M (S, env) v
  | _, _, .exSO r φ, env, v => ∃ S : Set (Fin r → M), φ.Realize M (S, env) v

/-- Standard (full) satisfaction of a second-order sentence in `M`. -/
def SOSentence.Realize {L : FirstOrder.Language.{0, 0}} (M : Type) [L.Structure M]
    (φ : SOSentence L) : Prop :=
  SOFormula.Realize M φ PUnit.unit Fin.elim0

/-- A second-order formula is first-order if it contains no second-order quantifiers. -/
def SOFormula.IsFirstOrder {L : FirstOrder.Language.{0, 0}} :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .relVar _ _ => True
  | _, _, .imp φ ψ => φ.IsFirstOrder ∧ ψ.IsFirstOrder
  | _, _, .allFO φ => φ.IsFirstOrder
  | _, _, .allSO _ _ => False
  | _, _, .exSO _ _ => False

/-- Closure under zero or more leading existential second-order quantifiers. -/
inductive IsExSOBlock {L : FirstOrder.Language.{0, 0}}
    (P : {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop) :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | base {ctx : List ℕ} {m : ℕ} {φ : SOFormula L ctx m} : P φ → IsExSOBlock P φ
  | exSO {ctx : List ℕ} {m : ℕ} (r : ℕ) {φ : SOFormula L (r :: ctx) m} :
      IsExSOBlock P φ → IsExSOBlock P (.exSO r φ)

/-- Closure under zero or more leading universal second-order quantifiers. -/
inductive IsAllSOBlock {L : FirstOrder.Language.{0, 0}}
    (P : {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop) :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | base {ctx : List ℕ} {m : ℕ} {φ : SOFormula L ctx m} : P φ → IsAllSOBlock P φ
  | allSO {ctx : List ℕ} {m : ℕ} (r : ℕ) {φ : SOFormula L (r :: ctx) m} :
      IsAllSOBlock P φ → IsAllSOBlock P (.allSO r φ)

/-- Prenex second-order hierarchy with `n` alternating quantifier blocks and leading polarity `b`
(`true` for existential `Σ^1_n`, `false` for universal `Π^1_n`). -/
def SOFormula.IsPrenex {L : FirstOrder.Language.{0, 0}} :
    ℕ → Bool → {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | 0, _, _, _, φ => φ.IsFirstOrder
  | n + 1, true, _, _, φ => IsExSOBlock (fun ψ => ψ.IsPrenex n false) φ
  | n + 1, false, _, _, φ => IsAllSOBlock (fun ψ => ψ.IsPrenex n true) φ

/-- Prenex second-order `Σ^1_n` formulas (`n` alternating blocks starting with `∃`). -/
def SOFormula.IsSigma1 {L : FirstOrder.Language.{0, 0}} {ctx : List ℕ} {m : ℕ}
    (n : ℕ) (φ : SOFormula L ctx m) : Prop :=
  φ.IsPrenex n true

/-- A second-order sentence `φ` is L-clopen with respect to `A` if the set of ultrafilters on `ℕ`
whose ultraproduct satisfies `φ` is clopen in `βℕ`. -/
def IsLClopen {L : FirstOrder.Language.{0, 0}} (A : ℕ → Type) [∀ i, L.Structure (A i)]
    (φ : SOSentence L) : Prop :=
  IsClopen {u : Ultrafilter ℕ | φ.Realize ((u : Filter ℕ).Product A)}

/-- A second-order sentence `φ` is nonprincipally L-clopen with respect to `A` if the set of
nonprincipal ultrafilters on `ℕ` whose ultraproduct satisfies `φ` is clopen in `βℕ \ ℕ`. -/
def IsLClopenNonprincipal {L : FirstOrder.Language.{0, 0}} (A : ℕ → Type)
    [∀ i, L.Structure (A i)] (φ : SOSentence L) : Prop :=
  IsClopen {u : {u : Ultrafilter ℕ // ∀ i : ℕ, u ≠ pure i} |
    φ.Realize ((u.1 : Filter ℕ).Product A)}

theorem main :
    (∀ n : ℕ, ∃ (L : FirstOrder.Language.{0, 0}) (A : ℕ → Type) (_ : ∀ i, L.Structure (A i)),
      (∀ i, Nonempty (A i)) ∧
      (∀ φ : SOSentence L, φ.IsSigma1 n → IsLClopen A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ¬ IsLClopen A ψ)) ∧
    (∀ n : ℕ, ∃ (L : FirstOrder.Language.{0, 0}) (A : ℕ → Type) (_ : ∀ i, L.Structure (A i)),
      (∀ i, Nonempty (A i)) ∧
      (∀ φ : SOSentence L, φ.IsSigma1 n → IsLClopenNonprincipal A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ¬ IsLClopenNonprincipal A ψ)) := by
  sorry

end OMA.S_mo_496557
