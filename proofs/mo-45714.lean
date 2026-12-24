/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @AkiRA-COM-FP (upstream commit 2022fb8fae8c2c5d48bcc5d471f9b604e29c27a1).
Proof from @apullin (PR #172227, commit d44324a73688d572e9107c6356fb1cb88e37e955).
Source: https://github.com/apullin/open-math-agents/blob/d44324a73688d572e9107c6356fb1cb88e37e955/proofs/mo-45714.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_45714

-- Problem: mo-45714
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_45714.main) := by ...). No sorry, no axiom, no native_decide.

/-!
Construction (exponent-two groups, q0 = ZMod 2), adapted from the Elastic Council Round-0 sketch:
* E-part: for a dense subgroup `H` of `q0^q77`, every continuous character is `x ↦ (-1)^⟨c,x⟩`
  with `c` finitely supported; if all compact subsets of the dual are finite, the bidual is the
  compact-span hull `q46 H` with the subspace topology (`q57`).
* q73 tower `q73 0 = q0^ℝ`, `q73 (n+1) = q68 (q73 n)` where `q68` twists by all linear functionals with
  countably supported defects (replicated over `ℝ`), and `q81 = ∏ q73 (n+1) × q0^(ℕ × q76)`.
* `q46 q81 = q82` (q94, G4), compact subsets of `q81^` are finite (q129), `q82 ≅ q81` by a coordinate
  shift (G6), and an explicit element of `q46 q81 \ q81` shows the evaluation is not onto (G7).
-/

open Topology Filter Set Function

noncomputable section

namespace MO45714

abbrev q0 := ZMod 2

/-! ### The sign character `q0 → Circle` -/

def q1 (a : q0) : Circle := ZMod.toCircle a

lemma q2 (a b : q0) : q1 (a + b) = q1 a * q1 b := AddChar.map_add_eq_mul _ a b

@[simp] lemma sgn_zero : q1 0 = 1 := AddChar.map_zero_eq_one _

lemma q3 : Injective q1 := ZMod.injective_toCircle

lemma q4 : q1 1 ≠ 1 := by
  intro h
  have := q3 (h.trans sgn_zero.symm)
  exact absurd this (by decide)

lemma q5 (a : q0) : q1 a = 1 ↔ a = 0 := by
  constructor
  · intro h; exact q3 (h.trans sgn_zero.symm)
  · rintro rfl; exact sgn_zero

lemma q6 (a : q0) : a + a = 0 := by
  fin_cases a <;> decide

lemma q7 (a : q0) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma q8 : q1 1 * q1 1 = 1 := by
  rw [← q2, q6, sgn_zero]

lemma q9 {z : Circle} (hz : z * z = 1) : z = 1 ∨ z = q1 1 := by
  have key : ∀ w : Circle, w * w = 1 → w = 1 ∨ (w : ℂ) = -1 := by
    intro w hw
    have h1 : (w : ℂ) * (w : ℂ) = 1 := by
      rw [← Circle.coe_mul, hw, Circle.coe_one]
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · left; exact Circle.ext (by simpa using h)
    · right; exact h
  rcases key z hz with h | h
  · exact Or.inl h
  · right
    rcases key (q1 1) q8 with h' | h'
    · exact absurd h' q4
    · exact Circle.ext (h.trans h'.symm)

open scoped Classical in
/-- decoding a sign back into `q0` -/
def q10 (z : Circle) : q0 := if z = 1 then 0 else 1

open scoped Classical in
lemma q11 {z : Circle} (hz : z = 1 ∨ z = q1 1) : q1 (q10 z) = z := by
  rcases hz with rfl | rfl
  · simp [q10]
  · simp [q10, q4]

open scoped Classical in
@[simp] lemma lg_sgn (a : q0) : q10 (q1 a) = a := by
  rcases q7 a with rfl | rfl
  · simp [q10]
  · simp [q10, q4]

lemma q12 : Continuous q1 := continuous_of_discreteTopology

/-! ### The pairing between finitely supported and arbitrary vectors -/

section pairing
variable {q77 : Type*}

def q13 (c : q77 →₀ q0) (y : q77 → q0) : q0 := c.sum (fun x a => a * y x)

lemma q14 (c c' : q77 →₀ q0) (y : q77 → q0) : q13 (c + c') y = q13 c y + q13 c' y := by
  unfold q13
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma q15 (c : q77 →₀ q0) (y y' : q77 → q0) : q13 c (y + y') = q13 c y + q13 c y' := by
  unfold q13
  simp only [Pi.add_apply, mul_add]
  exact Finsupp.sum_add

lemma q16 (c : q77 →₀ q0) (a : q0) (y : q77 → q0) : q13 c (a • y) = a * q13 c y := by
  unfold q13
  simp only [Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr (fun _ _ => by ring)

@[simp] lemma pair_zero_left (y : q77 → q0) : q13 0 y = 0 := by simp [q13]

@[simp] lemma pair_zero_right (c : q77 →₀ q0) : q13 c 0 = 0 := by simp [q13]

lemma q17 (x : q77) (a : q0) (y : q77 → q0) : q13 (Finsupp.single x a) y = a * y x := by
  unfold q13
  exact Finsupp.sum_single_index (by simp)

lemma q18 {c : q77 →₀ q0} {y y' : q77 → q0} (h : ∀ x ∈ c.support, y x = y' x) :
    q13 c y = q13 c y' := by
  unfold q13
  exact Finsupp.sum_congr (fun x hx => by rw [h x hx])

lemma q19 (S : Finset q77) (b : q77 → q0) (y : q77 → q0) :
    q13 (∑ s ∈ S, Finsupp.single s (b s)) y = ∑ s ∈ S, b s * y s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, q14, q17, ih]

lemma q20 [DecidableEq q77] (c : q77 →₀ q0) (s : q77) : q13 c (Pi.single s 1) = c s := by
  unfold q13
  rw [Finsupp.sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · intro _; simp

lemma q21 (c : q77 →₀ q0) : Continuous (fun y : q77 → q0 => q13 c y) := by
  unfold q13 Finsupp.sum
  exact continuous_finsetSum _ (fun x _ =>
    (continuous_of_discreteTopology (f := fun a : q0 => c x * a)).comp (continuous_apply x))

end pairing

/-! ### Compact-open neighbourhoods in Pontryagin duals -/

section CO
variable {G : Type*} [Monoid G] [TopologicalSpace G]

omit [Monoid G] in
lemma q22 {Z : Type*} [TopologicalSpace Z] {O : Set C(G, Z)} (hO : IsOpen O) :
    ∀ f ∈ O, ∃ K : Set G, IsCompact K ∧ {g : C(G, Z) | ∀ k ∈ K, g k = f k} ⊆ O := by
  change @IsOpen _ ContinuousMap.compactOpen O at hO
  rw [ContinuousMap.compactOpen_eq] at hO
  induction hO with
  | basic s hs =>
    obtain ⟨K, hK, U, hU, rfl⟩ := hs
    intro f hf
    refine ⟨K, hK, fun g hg k hk => ?_⟩
    rw [hg k hk]; exact hf hk
  | univ => intro f _; exact ⟨∅, isCompact_empty, subset_univ _⟩
  | inter s t _ _ ihs iht =>
    rintro f ⟨hfs, hft⟩
    obtain ⟨K1, hK1, h1⟩ := ihs f hfs
    obtain ⟨K2, hK2, h2⟩ := iht f hft
    exact ⟨K1 ∪ K2, hK1.union hK2, fun g hg =>
      ⟨h1 fun k hk => hg k (Or.inl hk), h2 fun k hk => hg k (Or.inr hk)⟩⟩
  | sUnion S _ ih =>
    rintro f ⟨s, hs, hfs⟩
    obtain ⟨K, hK, h⟩ := ih s hs f hfs
    exact ⟨K, hK, fun g hg => ⟨s, hs, h hg⟩⟩

lemma q23 {O : Set (PontryaginDual G)} (hO : IsOpen O) {χ : PontryaginDual G}
    (hχ : χ ∈ O) : ∃ K : Set G, IsCompact K ∧ {ψ : PontryaginDual G | ∀ k ∈ K, ψ k = χ k} ⊆ O := by
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨K, hK, h⟩ := q22 hO' _ hχ
  exact ⟨K, hK, fun ψ hψ => h hψ⟩

end CO

instance instCECDual {q73 : Type*} [Monoid q73] [TopologicalSpace q73] :
    ContinuousEvalConst (PontryaginDual q73) q73 Circle :=
  inferInstanceAs (ContinuousEvalConst (q73 →ₜ* Circle) q73 Circle)

/-! ### Exponent-two groups and their characters -/

lemma q24 {G : Type*} [Monoid G] [TopologicalSpace G] (h2 : ∀ g : G, g * g = 1)
    (χ : PontryaginDual G) (g : G) : χ g = 1 ∨ χ g = q1 1 :=
  q9 (by rw [← map_mul, h2, map_one])

lemma q25 {G : Type*} [Monoid G] [TopologicalSpace G] (h2 : ∀ g : G, g * g = 1)
    (χ : PontryaginDual G) : χ * χ = 1 := by
  refine PontryaginDual.ext fun g => ?_
  show χ g * χ g = 1
  rcases q24 h2 χ g with h | h
  · rw [h, mul_one]
  · rw [h, q8]

lemma q26 {G : Type*} [Monoid G] [TopologicalSpace G] (h2 : ∀ g : G, g * g = 1)
    {K : Set G} (hK : IsCompact K) (χ : PontryaginDual G) :
    IsOpen {ψ : PontryaginDual G | ∀ k ∈ K, ψ k = χ k} := by
  have hN : IsOpen {ψ : PontryaginDual G | MapsTo ψ K {z | z ≠ q1 1}} :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_ne)
  have : {ψ : PontryaginDual G | ∀ k ∈ K, ψ k = χ k} =
      (fun ψ => ψ * χ⁻¹) ⁻¹' {ψ : PontryaginDual G | MapsTo ψ K {z | z ≠ q1 1}} := by
    ext ψ
    simp only [Set.mem_ofPred_eq, mem_preimage, MapsTo]
    constructor
    · intro h k hk
      have : (ψ * χ⁻¹) k = ψ k * (χ k)⁻¹ := rfl
      rw [this, h k hk, mul_inv_cancel]
      exact q4.symm
    · intro h k hk
      have h' := h hk
      have e : (ψ * χ⁻¹) k = ψ k * (χ k)⁻¹ := rfl
      rcases q24 h2 (ψ * χ⁻¹) k with h1 | h1
      · rw [e, mul_inv_eq_one] at h1; exact h1
      · exact absurd h1 h'
  rw [this]
  exact hN.preimage (continuous_mul_const _)

section q27
variable {q77 : Type}

abbrev q27 (H : Submodule q0 (q77 → q0)) := Multiplicative ↥H

variable {H : Submodule q0 (q77 → q0)}

def q28 (k : q27 H) : q77 → q0 := ((Multiplicative.toAdd k : H) : q77 → q0)

lemma q29 : Continuous (q28 (H := H)) :=
  continuous_subtype_val.comp continuous_toAdd

@[simp] lemma val_mul (k k' : q27 H) : q28 (k * k') = q28 k + q28 k' := rfl
@[simp] lemma val_one : q28 (1 : q27 H) = 0 := rfl
@[simp] lemma val_ofAdd (h : H) : q28 (Multiplicative.ofAdd h) = (h : q77 → q0) := rfl

lemma q30 (k : q27 H) : k * k = 1 := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext x
  show q28 k x + q28 k x = 0
  exact q6 _

open scoped Classical in
/-- weak density -/
def q31 (H : Submodule q0 (q77 → q0)) : Prop :=
  ∀ (S : Finset q77) (s : q77), ∃ h ∈ H, ∀ t ∈ S, h t = if t = s then 1 else 0

/-- the linear functional attached to a character -/
def q32 (χ : PontryaginDual (q27 H)) : H →ₗ[q0] q0 where
  toFun h := q10 (χ (Multiplicative.ofAdd h))
  map_add' h h' := by
    apply q3
    rw [q2, q11 (q24 q30 χ _), q11 (q24 q30 χ _),
      q11 (q24 q30 χ _), ofAdd_add, map_mul]
  map_smul' a h := by
    rcases q7 a with rfl | rfl
    · simp only [zero_smul, ofAdd_zero, map_one, RingHom.id_apply]
      apply q3
      rw [q11 (Or.inl rfl), sgn_zero]
    · simp

lemma q33 (χ : PontryaginDual (q27 H)) (h : H) :
    q1 (q32 χ h) = χ (Multiplicative.ofAdd h) := q11 (q24 q30 χ _)

lemma q34 (hd : q31 H) (χ : PontryaginDual (q27 H)) :
    ∃ c : q77 →₀ q0, ∀ h : H, q32 χ h = q13 c (h : q77 → q0) := by
  classical
  have hc : Continuous (fun h : H => χ (Multiplicative.ofAdd h)) :=
    χ.continuous.comp continuous_ofAdd
  have hU : IsOpen ((fun h : H => χ (Multiplicative.ofAdd h)) ⁻¹' {z | z ≠ q1 1}) :=
    isOpen_ne.preimage hc
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hU
  have h0V : (0 : q77 → q0) ∈ V := by
    have : (0 : H) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]
      simp only [mem_preimage, ofAdd_zero, map_one, Set.mem_ofPred_eq]
      exact q4.symm
    simpa using this
  obtain ⟨S, u, hu, hSV⟩ := isOpen_pi_iff.mp hV 0 h0V
  have key : ∀ h : H, (∀ s ∈ S, (h : q77 → q0) s = 0) → q32 χ h = 0 := by
    intro h hh
    have hmem : (h : q77 → q0) ∈ V := hSV (fun s hs => by
      show (h : q77 → q0) s ∈ u s
      rw [hh s hs]; exact (hu s hs).2)
    have hne : χ (Multiplicative.ofAdd h) ≠ q1 1 := by
      have : h ∈ (fun h : H => χ (Multiplicative.ofAdd h)) ⁻¹' {z | z ≠ q1 1} := by
        rw [← hVeq]; exact hmem
      exact this
    apply q3
    rw [q33, sgn_zero]
    rcases q24 q30 χ (Multiplicative.ofAdd h) with h1 | h1
    · exact h1
    · exact absurd h1 hne
  choose w hwH hw using fun s => hd S s
  let w' : q77 → H := fun s => ⟨w s, hwH s⟩
  refine ⟨∑ s ∈ S, Finsupp.single s (q32 χ (w' s)), fun h => ?_⟩
  rw [q19]
  set r : H := h - ∑ s ∈ S, (h : q77 → q0) s • w' s with hr_def
  have hr : ∀ t ∈ S, (r : q77 → q0) t = 0 := by
    intro t ht
    simp only [r, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w']
    rw [Finset.sum_eq_single t]
    · simp [hw t t ht]
    · intro b _ hbt
      rw [hw b t ht, if_neg (Ne.symm hbt)]
      simp
    · intro h'; exact absurd ht h'
  have hsplit : h = r + ∑ s ∈ S, (h : q77 → q0) s • w' s := by simp [r]
  rw [hsplit, map_add, key r hr, zero_add, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  simp [r, w']

def q35 (hd : q31 H) (χ : PontryaginDual (q27 H)) : q77 →₀ q0 :=
  Classical.choose (q34 hd χ)

lemma q36 (hd : q31 H) (χ : PontryaginDual (q27 H)) (h : H) :
    q32 χ h = q13 (q35 hd χ) (h : q77 → q0) :=
  Classical.choose_spec (q34 hd χ) h

lemma q37 (hd : q31 H) (χ : PontryaginDual (q27 H)) (k : q27 H) :
    χ k = q1 (q13 (q35 hd χ) (q28 k)) := by
  calc χ k = χ (Multiplicative.ofAdd (Multiplicative.toAdd k)) := rfl
  _ = q1 (q32 χ (Multiplicative.toAdd k)) := (q33 χ _).symm
  _ = q1 (q13 (q35 hd χ) (q28 k)) := by rw [q36]; rfl

lemma q38 (hd : q31 H) {c c' : q77 →₀ q0}
    (h : ∀ k : H, q13 c (k : q77 → q0) = q13 c' (k : q77 → q0)) : c = c' := by
  classical
  ext s
  obtain ⟨w, hwH, hw⟩ := hd (c.support ∪ c'.support ∪ {s}) s
  have e1 : q13 c w = c s := by
    rw [← q20 c s]
    apply q18
    intro x hx
    rw [hw x (by simp [hx])]
    by_cases hxs : x = s
    · subst hxs; simp
    · simp [hxs]
  have e2 : q13 c' w = c' s := by
    rw [← q20 c' s]
    apply q18
    intro x hx
    rw [hw x (by simp [hx])]
    by_cases hxs : x = s
    · subst hxs; simp
    · simp [hxs]
  have := h ⟨w, hwH⟩
  simp only at this
  rw [e1, e2] at this
  exact this

/-- the character attached to a finitely supported vector -/
def q39 (c : q77 →₀ q0) : PontryaginDual (q27 H) :=
  { toFun := fun k => q1 (q13 c (q28 k))
    map_one' := by simp
    map_mul' := fun k k' => by rw [val_mul, q15, q2]
    continuous_toFun := q12.comp ((q21 c).comp q29) }

@[simp] lemma chr_apply (c : q77 →₀ q0) (k : q27 H) : q39 c k = q1 (q13 c (q28 k)) := rfl

lemma q40 (hd : q31 H) (c : q77 →₀ q0) : q35 hd (q39 (H := H) c) = c := by
  apply q38 hd
  intro k
  apply q3
  rw [← val_ofAdd k, ← q37 hd, chr_apply]

lemma q41 (hd : q31 H) (χ : PontryaginDual (q27 H)) : q39 (q35 hd χ) = χ := by
  refine PontryaginDual.ext fun k => ?_
  rw [chr_apply, q37 hd]

lemma q42 (c c' : q77 →₀ q0) : q39 (H := H) (c + c') = q39 c * q39 c' := by
  refine PontryaginDual.ext fun k => ?_
  show q1 (q13 (c + c') (q28 k)) = q1 (q13 c (q28 k)) * q1 (q13 c' (q28 k))
  rw [q14, q2]

lemma q43 : q39 (H := H) 0 = 1 := by
  refine PontryaginDual.ext fun k => ?_
  show q1 (q13 0 (q28 k)) = 1
  simp

lemma q44 (hd : q31 H) (χ ψ : PontryaginDual (q27 H)) :
    q35 hd (χ * ψ) = q35 hd χ + q35 hd ψ := by
  conv_lhs => rw [← q41 hd χ, ← q41 hd ψ, ← q42, q40]

lemma q45 (hd : q31 H) : q35 hd (1 : PontryaginDual (q27 H)) = 0 := by
  rw [← q43, q40]

/-! ### The bidual of a dense exponent-two group -/

/-- compact-span hull -/
def q46 (H : Submodule q0 (q77 → q0)) : Submodule q0 (q77 → q0) where
  carrier := {y | ∃ K : Set (q27 H), IsCompact K ∧
    ∀ c : q77 →₀ q0, (∀ k ∈ K, q13 c (q28 k) = 0) → q13 c y = 0}
  add_mem' := by
    rintro y y' ⟨K, hK, h⟩ ⟨K', hK', h'⟩
    refine ⟨K ∪ K', hK.union hK', fun c hc => ?_⟩
    rw [q15, h c (fun k hk => hc k (Or.inl hk)), h' c (fun k hk => hc k (Or.inr hk)),
      add_zero]
  zero_mem' := ⟨∅, isCompact_empty, fun c _ => pair_zero_right c⟩
  smul_mem' := by
    rintro a y ⟨K, hK, h⟩
    exact ⟨K, hK, fun c hc => by rw [q16, h c hc, mul_zero]⟩

lemma q47 (χ : PontryaginDual (q27 H)) : χ * χ = 1 := q25 q30 χ

/-- evaluation of a hull vector as a homomorphism on the dual -/
def q48 (hd : q31 H) (y : q77 → q0) : PontryaginDual (q27 H) →* Circle where
  toFun χ := q1 (q13 (q35 hd χ) y)
  map_one' := by rw [q45]; simp
  map_mul' χ ψ := by rw [q44, q14, q2]

lemma q49 (hd : q31 H) {y : q77 → q0} (hy : y ∈ q46 H) :
    Continuous (q48 hd y) := by
  obtain ⟨K, hK, hKy⟩ := hy
  apply continuous_of_continuousAt_one
  have hN : IsOpen {ψ : PontryaginDual (q27 H) | ∀ k ∈ K, ψ k = (1 : PontryaginDual (q27 H)) k} :=
    q26 q30 hK 1
  have h1N : (1 : PontryaginDual (q27 H)) ∈
      {ψ : PontryaginDual (q27 H) | ∀ k ∈ K, ψ k = (1 : PontryaginDual (q27 H)) k} :=
    fun _ _ => rfl
  intro W hW
  rw [map_one] at hW
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hN.mem_nhds h1N) (fun χ hχ => ?_)
  have : q48 hd y χ = 1 := by
    show q1 (q13 (q35 hd χ) y) = 1
    rw [hKy (q35 hd χ) (fun k hk => ?_), sgn_zero]
    have := hχ k hk
    rw [q37 hd χ k] at this
    exact (q5 _).mp this
  show q48 hd y χ ∈ W
  rw [this]
  exact mem_of_mem_nhds hW

def q50 (hd : q31 H) (y : q46 H) : PontryaginDual (PontryaginDual (q27 H)) :=
  { q48 hd (y : q77 → q0) with continuous_toFun := q49 hd y.2 }

@[simp] lemma bidualOf_apply (hd : q31 H) (y : q46 H) (χ : PontryaginDual (q27 H)) :
    q50 hd y χ = q1 (q13 (q35 hd χ) (y : q77 → q0)) := rfl

/-- decoding a bidual element -/
def q51 (Ψ : PontryaginDual (PontryaginDual (q27 H))) : q77 → q0 :=
  fun x => q10 (Ψ (q39 (Finsupp.single x 1)))

lemma q52 (Ψ : PontryaginDual (PontryaginDual (q27 H))) (c : q77 →₀ q0) :
    Ψ (q39 c) = q1 (q13 c (q51 Ψ)) := by
  induction c using Finsupp.induction with
  | zero => rw [q43, map_one, pair_zero_left, sgn_zero]
  | single_add x a c _ _ ih =>
    rw [q42, map_mul, ih, q14, q2]
    congr 1
    rcases q7 a with rfl | rfl
    · rw [Finsupp.single_zero, q43, map_one, pair_zero_left, sgn_zero]
    · rw [q17, one_mul]
      exact (q11 (q24 q47 Ψ _)).symm

lemma q53 (_hd : q31 H) (Ψ : PontryaginDual (PontryaginDual (q27 H))) :
    q51 Ψ ∈ q46 H := by
  have hO : IsOpen (Ψ ⁻¹' {z | z ≠ q1 1}) := isOpen_ne.preimage Ψ.continuous
  have h1 : (1 : PontryaginDual (q27 H)) ∈ Ψ ⁻¹' {z | z ≠ q1 1} := by
    show Ψ 1 ≠ q1 1
    rw [map_one]; exact q4.symm
  obtain ⟨K, hK, hKO⟩ := q23 hO h1
  refine ⟨K, hK, fun c hc => ?_⟩
  have hmem : q39 c ∈ {ψ : PontryaginDual (q27 H) | ∀ k ∈ K, ψ k = (1 : PontryaginDual (q27 H)) k} := by
    intro k hk
    rw [chr_apply, hc k hk, sgn_zero]
    rfl
  have hne : Ψ (q39 c) ≠ q1 1 := hKO hmem
  rw [q52] at hne
  rcases q7 (q13 c (q51 Ψ)) with h | h
  · exact h
  · rw [h] at hne; exact absurd rfl hne

lemma q54 (hd : q31 H) (Ψ : PontryaginDual (PontryaginDual (q27 H))) :
    q50 hd ⟨q51 Ψ, q53 hd Ψ⟩ = Ψ := by
  refine PontryaginDual.ext fun χ => ?_
  rw [bidualOf_apply, ← q52, q41]

lemma q55 (hd : q31 H) (y : q46 H) : q51 (q50 hd y) = y := by
  funext x
  simp only [q51, bidualOf_apply, q40, q17, one_mul, lg_sgn]

lemma q56 : Continuous (q51 (H := H)) := by
  apply continuous_pi
  intro x
  have hev : Continuous (fun Ψ : PontryaginDual (PontryaginDual (q27 H)) =>
      Ψ (q39 (Finsupp.single x 1))) :=
    continuous_eval_const (q39 (H := H) (Finsupp.single x 1))
  apply continuous_discrete_rng.mpr
  intro b
  rcases q7 b with rfl | rfl
  · have : (fun Ψ : PontryaginDual (PontryaginDual (q27 H)) => q51 Ψ x) ⁻¹' {0} =
        (fun Ψ : PontryaginDual (PontryaginDual (q27 H)) => Ψ (q39 (Finsupp.single x 1))) ⁻¹'
          {z | z ≠ q1 1} := by
      ext Ψ
      simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, q51]
      rcases q24 q47 Ψ (q39 (Finsupp.single x 1)) with h | h
      · rw [h]; simp [q10, q4.symm]
      · rw [h]; simp [q10, q4]
    rw [this]; exact isOpen_ne.preimage hev
  · have : (fun Ψ : PontryaginDual (PontryaginDual (q27 H)) => q51 Ψ x) ⁻¹' {1} =
        (fun Ψ : PontryaginDual (PontryaginDual (q27 H)) => Ψ (q39 (Finsupp.single x 1))) ⁻¹'
          {z | z ≠ 1} := by
      ext Ψ
      simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, q51]
      rcases q24 q47 Ψ (q39 (Finsupp.single x 1)) with h | h
      · rw [h]; simp [q10]
      · rw [h]; simp [q10, q4]
    rw [this]; exact isOpen_ne.preimage hev

/-- E3: the bidual of a dense exponent-two group whose dual has only finite compact sets. -/
def q57 (hd : q31 H)
    (hfin : ∀ L : Set (PontryaginDual (q27 H)), IsCompact L → L.Finite) :
    q27 (q46 H) ≃ₜ* PontryaginDual (PontryaginDual (q27 H)) where
  toFun y := q50 hd (Multiplicative.toAdd y)
  invFun Ψ := Multiplicative.ofAdd ⟨q51 Ψ, q53 hd Ψ⟩
  left_inv y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact q55 hd _
  right_inv Ψ := q54 hd Ψ
  map_mul' y y' := by
    refine PontryaginDual.ext fun χ => ?_
    show q1 (q13 (q35 hd χ) (q28 (y * y'))) =
      q1 (q13 (q35 hd χ) (q28 y)) * q1 (q13 (q35 hd χ) (q28 y'))
    rw [val_mul, q15, q2]
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_compactOpen.mpr
    intro L hL U hU
    have hLf := hfin L hL
    show IsOpen {y : q27 (q46 H) | MapsTo (fun χ => q50 hd (Multiplicative.toAdd y) χ) L U}
    have : {y : q27 (q46 H) | MapsTo (fun χ => q50 hd (Multiplicative.toAdd y) χ) L U} =
        ⋂ χ ∈ L, {y : q27 (q46 H) | q1 (q13 (q35 hd χ) (q28 y)) ∈ U} := by
      ext y
      simp only [MapsTo, Set.mem_ofPred_eq, mem_iInter]
      rfl
    rw [this]
    exact hLf.isOpen_biInter (fun χ _ =>
      hU.preimage (q12.comp ((q21 _).comp q29)))
  continuous_invFun := by
    apply continuous_ofAdd.comp
    exact Continuous.subtype_mk q56 _

end q27



/-! ### Linear algebra over `q0` -/

lemma q58 {q77 ι : Type*} (t : Finset ι) (c : ι → q77 →₀ q0) (y : q77 → q0) :
    q13 (∑ i ∈ t, c i) y = ∑ i ∈ t, q13 (c i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, q14, ih]

lemma q59 {ι V : Type*} [AddCommGroup V] [Module q0 V] {v : ι → V}
    (hv : LinearIndependent q0 v) (c : ι → q0) : ∃ f : V →ₗ[q0] q0, ∀ i, f (v i) = c i := by
  let b := Module.Basis.span hv
  let f0 := b.constr q0 c
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f0
  refine ⟨g, fun i => ?_⟩
  have h1 : (b i : V) = v i := congrArg Subtype.val (Module.Basis.span_apply hv i)
  have : g (b i : V) = f0 (b i) := by
    rw [← hg]; rfl
  rw [← h1, this]
  exact b.constr_basis q0 c i

lemma q60 {V : Type*} [AddCommGroup V] [Module q0 V] {a : ℕ → V}
    (ha : LinearIndependent q0 a) (w : V) :
    ∃ M : ℕ, ∃ f : V →ₗ[q0] q0, f w = 0 ∧ ∀ m, M ≤ m → f (a m) = 1 := by
  classical
  by_cases hw : w ∈ Submodule.span q0 (Set.range a)
  · obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hw
    obtain ⟨f, hf⟩ := q59 ha (fun m => if m ∈ c.support then 0 else 1)
    refine ⟨c.support.sup id + 1, f, ?_, fun m hm => ?_⟩
    · rw [← hc, map_finsuppSum]
      apply Finset.sum_eq_zero
      intro i hi
      show f (c i • a i) = 0
      rw [map_smul, hf, if_pos hi, smul_zero]
    · rw [hf, if_neg]
      intro hmem
      have : m ≤ c.support.sup id := Finset.le_sup (f := id) hmem
      omega
  · have hli : LinearIndependent q0 (fun o : Option ℕ => o.casesOn' w a) :=
      linearIndependent_option'.mpr ⟨ha, hw⟩
    obtain ⟨f, hf⟩ := q59 hli (fun o => o.casesOn' 0 (fun _ => 1))
    exact ⟨0, f, hf none, fun m _ => hf (some m)⟩

lemma q61 {V : Type*} [AddCommGroup V] [Module q0 V] {s : Set V}
    (hs : s.Finite) : (Submodule.span q0 s : Set V).Finite := by
  have : Finite s := hs.to_subtype
  have : Finite (s →₀ q0) :=
    Finite.of_injective (fun f : s →₀ q0 => (f : s → q0)) DFunLike.coe_injective
  have hr : (Submodule.span q0 s : Set V) =
      Set.range (Finsupp.linearCombination q0 ((↑) : s → V)) := by
    rw [← LinearMap.coe_range, Finsupp.range_linearCombination, Subtype.range_coe]
  rw [hr]
  exact Set.finite_range _

lemma q62 {V : Type*} [AddCommGroup V] [Module q0 V] {s : Set V}
    (hs : s.Infinite) : ∃ a : ℕ → V, LinearIndependent q0 a ∧ ∀ m, a m ∈ s := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent q0 s
  have hbinf : b.Infinite := by
    intro hbf
    apply hs
    have := q61 hbf
    rw [hspan] at this
    exact this.subset Submodule.subset_span
  let e := hbinf.natEmbedding
  refine ⟨fun m => (e m : V), ?_, fun m => hbs (e m).2⟩
  exact hli.comp e e.injective

/-- separation of a vector from a finite subspace by a finitely supported functional -/
lemma q63 {I : Type*} {W : Submodule q0 (I → q0)} (hW : (W : Set (I → q0)).Finite)
    {v : I → q0} (hv : v ∉ W) :
    ∃ c : I →₀ q0, (∀ w ∈ W, q13 c w = 0) ∧ q13 c v = 1 := by
  classical
  -- coordinates separating v from each element of W
  have hsep : ∀ w : I → q0, w ∈ W → ∃ i, w i ≠ v i := by
    intro w hw
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hv (funext h ▸ hw)
  obtain ⟨i0, -⟩ := hsep 0 W.zero_mem
  have : Nonempty I := ⟨i0⟩
  choose! idx hidx using hsep
  let S : Finset I := hW.toFinset.image idx
  let ρ : (I → q0) →ₗ[q0] (S → q0) := LinearMap.funLeft q0 q0 (Subtype.val : S → I)
  have hρv : ρ v ∉ W.map ρ := by
    rintro ⟨w, hw, hwv⟩
    have hi : idx w ∈ S := Finset.mem_image.mpr ⟨w, hW.mem_toFinset.mpr hw, rfl⟩
    have := congrFun hwv ⟨idx w, hi⟩
    exact hidx w hw this
  obtain ⟨g, hg, hgW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hρv inferInstance
  have hg1 : g (ρ v) = 1 := by
    rcases q7 (g (ρ v)) with h | h
    · exact absurd h hg
    · exact h
  have key : ∀ u : I → q0, q13 (∑ s : S, Finsupp.single (s : I) (g (Pi.single s 1))) u =
      g (ρ u) := by
    intro u
    rw [q58]
    have hρu : ρ u = ∑ s : S, u s • (Pi.single s 1 : S → q0) := by
      conv_lhs => rw [← Finset.univ_sum_single (ρ u)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rfl
    rw [hρu, map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [q17, map_smul, smul_eq_mul, mul_comm]
  refine ⟨∑ s : S, Finsupp.single (s : I) (g (Pi.single s 1)), fun w hw => ?_, ?_⟩
  · rw [key]
    have : g (ρ w) ∈ Submodule.map g (W.map ρ) := ⟨ρ w, ⟨w, hw, rfl⟩, rfl⟩
    rw [hgW] at this
    exact this
  · rw [key, hg1]


/-! ### The twisting construction -/

abbrev q64 (I : Type) : Type := ((I → q0) →ₗ[q0] q0) × ℝ

def q65 {I : Type} : (I ⊕ q64 I → q0) →ₗ[q0] (q64 I → q0) where
  toFun x := fun j => x (Sum.inr j) - j.1 (x ∘ Sum.inl)
  map_add' x y := by
    funext j
    have : (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl := rfl
    simp only [Pi.add_apply, this, map_add]
    ring
  map_smul' a x := by
    funext j
    have : (a • x) ∘ Sum.inl = a • (x ∘ Sum.inl) := rfl
    simp only [Pi.smul_apply, this, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

lemma q66 {I : Type} (x : I ⊕ q64 I → q0) (j : q64 I) :
    q65 x j = x (Sum.inr j) - j.1 (x ∘ Sum.inl) := rfl

lemma q67 {I : Type} (x : I ⊕ q64 I → q0) (j : q64 I) :
    x (Sum.inr j) = j.1 (x ∘ Sum.inl) + q65 x j := by
  rw [q66]; ring

def q68 {I : Type} (B : Submodule q0 (I → q0)) : Submodule q0 (I ⊕ q64 I → q0) where
  carrier := {x | x ∘ Sum.inl ∈ B ∧ (Function.support (q65 x)).Countable}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨B.add_mem hx1 hy1, (hx2.union hy2).mono ?_⟩
    intro j hj
    rw [map_add] at hj
    by_contra h
    simp only [mem_union, mem_support, not_or, not_not] at h
    apply hj
    simp [h.1, h.2]
  zero_mem' := ⟨B.zero_mem, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx1, hx2⟩
    refine ⟨B.smul_mem a hx1, hx2.mono ?_⟩
    intro j hj
    rw [map_smul] at hj
    by_contra h
    simp only [mem_support, not_not] at h
    apply hj
    simp [h]

lemma q69 {I : Type} {B : Submodule q0 (I → q0)} {x : I ⊕ q64 I → q0} :
    x ∈ q68 B ↔ x ∘ Sum.inl ∈ B ∧ (Function.support (q65 x)).Countable := Iff.rfl

def q70 {I : Type} (B : Submodule q0 (I → q0)) : Prop :=
  ∀ S : Set I, S.Countable → ∀ t : I → q0, ∃ b ∈ B, ∀ i ∈ S, b i = t i

lemma q71 {I : Type} {B : Submodule q0 (I → q0)} (hB : q70 B) : q70 (q68 B) := by
  classical
  intro S hS t
  obtain ⟨b, hb, hbt⟩ := hB (Sum.inl ⁻¹' S) (hS.preimage Sum.inl_injective) (t ∘ Sum.inl)
  let x : I ⊕ q64 I → q0 := Sum.elim b
    (fun j => j.1 b + (if Sum.inr j ∈ S then t (Sum.inr j) - j.1 b else 0))
  have hx1 : x ∘ Sum.inl = b := rfl
  refine ⟨x, ⟨by rw [hx1]; exact hb, ?_⟩, ?_⟩
  · apply (hS.preimage Sum.inr_injective).mono
    intro j hj
    rw [mem_support, q66, hx1] at hj
    by_contra h
    have h' : Sum.inr j ∉ S := h
    apply hj
    simp only [x, Sum.elim_inr, if_neg h', add_zero, sub_self]
  · rintro (i | j) hi
    · exact hbt i hi
    · simp only [x, Sum.elim_inr, if_pos hi]
      ring

def q72 : ℕ → Type
  | 0 => ℝ
  | n+1 => q72 n ⊕ q64 (q72 n)

def q73 : (n : ℕ) → Submodule q0 (q72 n → q0)
  | 0 => ⊤
  | n+1 => q68 (q73 n)

lemma q74 (n : ℕ) : q73 (n+1) = q68 (q73 n) := rfl

lemma q75 (n : ℕ) : q70 (q73 n) := by
  induction n with
  | zero => intro S _ t; exact ⟨t, Submodule.mem_top, fun _ _ => rfl⟩
  | succ n ih => exact q71 ih

abbrev q76 : Type := ℝ ⊕ (Σ n, q64 (q72 n))
abbrev q77 : Type := (Σ n, q72 (n+1)) ⊕ (ℕ × q76)

def q78 (n : ℕ) (x : q77 → q0) : q72 (n+1) → q0 := fun i => x (Sum.inl ⟨n, i⟩)

def q79 (n : ℕ) (i : q72 n) : q77 := Sum.inl ⟨n, Sum.inl i⟩
def q80 (n : ℕ) (j : q64 (q72 n)) : q77 := Sum.inl ⟨n, Sum.inr j⟩

def q81 : Submodule q0 (q77 → q0) where
  carrier := {x | ∀ n, q78 n x ∈ q73 (n+1)}
  add_mem' hx hy n := (q73 (n+1)).add_mem (hx n) (hy n)
  zero_mem' n := (q73 (n+1)).zero_mem
  smul_mem' a _ hx n := (q73 (n+1)).smul_mem a (hx n)

def q82 : Submodule q0 (q77 → q0) where
  carrier := {x | ∀ n, q78 n x ∘ Sum.inl ∈ q73 n}
  add_mem' hx hy n := (q73 n).add_mem (hx n) (hy n)
  zero_mem' n := (q73 n).zero_mem
  smul_mem' a _ hx n := (q73 n).smul_mem a (hx n)

lemma q83 : q70 q81 := by
  classical
  intro S hS t
  have hSn : ∀ n, ({i : q72 (n+1) | Sum.inl ⟨n, i⟩ ∈ S} : Set _).Countable := fun n =>
    hS.preimage (Sum.inl_injective.comp sigma_mk_injective)
  choose b hb hbt using fun n => q75 (n+1) _ (hSn n) (fun i => t (Sum.inl ⟨n, i⟩))
  let g : q77 → q0 := Sum.elim (fun p => b p.1 p.2) (fun p => t (Sum.inr p))
  refine ⟨g, fun n => hb n, ?_⟩
  rintro (⟨n, i⟩ | p) hx
  · exact hbt n i hx
  · rfl

lemma q84 {H : Submodule q0 (q77 → q0)} (h : q70 H) : q31 H := by
  classical
  intro S s
  obtain ⟨g, hg, hgt⟩ := h (S : Set q77) S.countable_toSet (fun t => if t = s then 1 else 0)
  refine ⟨g, hg, fun t ht => ?_⟩
  rw [hgt t ht]
  split_ifs <;> rfl

lemma q85 : q31 q81 := q84 q83

/-- lifting a family of I-part vectors to an element with zero defect -/
def q86 (a : ∀ n, q72 n → q0) : q77 → q0
  | Sum.inl ⟨n, i⟩ => Sum.elim (a n) (fun j => j.1 (a n)) i
  | Sum.inr _ => 0

lemma q87 (a : ∀ n, q72 n → q0) (n : ℕ) :
    q78 n (q86 a) = Sum.elim (a n) (fun j => j.1 (a n)) := rfl

lemma q88 {a : ∀ n, q72 n → q0} (ha : ∀ n, a n ∈ q73 n) : q86 a ∈ q81 := by
  intro n
  show (Sum.elim (a n) (fun j => j.1 (a n)) : q72 n ⊕ q64 (q72 n) → q0) ∈ q68 (q73 n)
  refine ⟨ha n, ?_⟩
  have : q65 (Sum.elim (a n) (fun j => j.1 (a n)) : q72 n ⊕ q64 (q72 n) → q0) = 0 := by
    funext j
    rw [q66]
    simp
  rw [this, support_zero]
  exact countable_empty

/-! ### q94: compact subsets of `q81` have finite block projections -/

/-- the I-part of block `n` -/
def q89 (n : ℕ) (x : q77 → q0) : q72 n → q0 := q78 n x ∘ Sum.inl

lemma q90 (k : q27 q81) : q28 k ∈ q81 := (Multiplicative.toAdd k).2

lemma q91 (k : q27 q81) (n : ℕ) : q89 n (q28 k) ∈ q73 n := (q90 k n).1

lemma q92 (k : q27 q81) (n : ℕ) :
    (Function.support (q65 (q78 n (q28 k)))).Countable := (q90 k n).2

lemma q93 (x : q77 → q0) (n : ℕ) (j : q64 (q72 n)) :
    x (q80 n j) = j.1 (q89 n x) + q65 (q78 n x) j :=
  q67 (q78 n x) j

lemma q94 (K : Set (q27 q81)) (hK : IsCompact K) (n : ℕ) :
    ((fun k : q27 q81 => q89 n (q28 k)) '' K).Finite := by
  classical
  by_contra hinf
  obtain ⟨a, hli, haK⟩ := q62 hinf
  choose k hkK hka using haK
  have : (Filter.map k cofinite).NeBot := Filter.map_neBot
  obtain ⟨ks, hksK, hcl⟩ := hK.exists_clusterPt (f := Filter.map k cofinite)
    (le_principal_iff.mpr (mem_map.mpr (Filter.Eventually.of_forall hkK)))
  obtain ⟨M, f, hf0, hf1⟩ := q60 hli (q89 n (q28 ks))
  let D : Set (q64 (q72 n)) := (⋃ m, Function.support (q65 (q78 n (q28 (k m))))) ∪
    Function.support (q65 (q78 n (q28 ks)))
  have hD : D.Countable :=
    (countable_iUnion fun m => q92 (k m) n).union (q92 ks n)
  have hDu : ((Prod.mk f) ⁻¹' D).Countable := hD.preimage (Prod.mk_right_injective f)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u ∉ (Prod.mk f) ⁻¹' D := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply Cardinal.not_countable_real
    exact hDu.mono (fun u _ => h u)
  have hu1 : ∀ m, q65 (q78 n (q28 (k m))) (f, u) = 0 := by
    intro m
    by_contra h
    exact hu (Or.inl (mem_iUnion.mpr ⟨m, h⟩))
  have hu2 : q65 (q78 n (q28 ks)) (f, u) = 0 := by
    by_contra h
    exact hu (Or.inr h)
  let j0 : q64 (q72 n) := (f, u)
  let O : Set (q27 q81) := {g | q28 g (q80 n j0) = 0}
  have hO : IsOpen O :=
    (isOpen_discrete ({0} : Set q0)).preimage ((continuous_apply _).comp q29)
  have hksO : ks ∈ O := by
    show q28 ks (q80 n j0) = 0
    rw [q93 (q28 ks) n j0, hu2]
    show f (q89 n (q28 ks)) + 0 = 0
    rw [hf0, add_zero]
  have hfreq := (mapClusterPt_iff_frequently.mp hcl) O (hO.mem_nhds hksO)
  rw [Filter.frequently_cofinite_iff_infinite] at hfreq
  apply hfreq
  apply (Set.finite_lt_nat M).subset
  intro m hm
  simp only [Set.mem_ofPred_eq] at hm ⊢
  by_contra hmM
  have hmM' : M ≤ m := not_lt.mp hmM
  have : q28 (k m) (q80 n j0) = 1 := by
    rw [q93 (q28 (k m)) n j0, hu1 m]
    show f (q89 n (q28 (k m))) + 0 = 1
    rw [add_zero]
    have hkm : q89 n (q28 (k m)) = a m := hka m
    rw [hkm]
    exact hf1 m hmM'
  change q28 (k m) (q80 n j0) = 0 at hm
  rw [this] at hm
  exact absurd hm (by decide)



/-! ### Special compact subsets of `q81` -/

lemma q95 (m n : ℕ) (i : q72 m) (j : q64 (q72 n)) : q79 m i ≠ q80 n j := by
  intro h
  have h1 : (⟨m, Sum.inl i⟩ : Σ k, q72 (k+1)) = ⟨n, Sum.inr j⟩ := Sum.inl_injective h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  have h3 : (Sum.inl i : q72 m ⊕ q64 (q72 m)) = Sum.inr j := eq_of_heq h2
  cases h3

lemma q96 {p q : Σ n, q64 (q72 n)} (h : q80 p.1 p.2 = q80 q.1 q.2) : p = q := by
  obtain ⟨n, a⟩ := p
  obtain ⟨m, b⟩ := q
  have h1 : (⟨n, Sum.inr a⟩ : Σ k, q72 (k+1)) = ⟨m, Sum.inr b⟩ := Sum.inl_injective h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  have h3 : (Sum.inr a : q72 n ⊕ q64 (q72 n)) = Sum.inr b := eq_of_heq h2
  cases h3
  rfl

lemma q97 (n : ℕ) : Injective (q80 n) := by
  intro a b h
  have := q96 (p := ⟨n, a⟩) (q := ⟨n, b⟩) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp this).2

/-- the defect at block `m`, written without dependent coercions -/
def q98 (m : ℕ) (x : q77 → q0) (j : q64 (q72 m)) : q0 := x (q80 m j) - j.1 (q89 m x)

lemma q99 {x : q77 → q0} :
    x ∈ q81 ↔ ∀ m, q89 m x ∈ q73 m ∧ (Function.support (q98 m x)).Countable := Iff.rfl

lemma q100 (n : ℕ) (x : q77 → q0) (i : q72 n) : q89 n x i = x (q79 n i) := rfl

lemma q101 {x : q77 → q0} (h1 : ∀ m i, x (q79 m i) = 0)
    (h2 : (Function.support x).Countable) : x ∈ q81 := by
  rw [q99]
  intro m
  have hip : q89 m x = 0 := funext fun i => h1 m i
  refine ⟨by rw [hip]; exact (q73 m).zero_mem, ?_⟩
  apply (h2.preimage (q97 m)).mono
  intro j hj
  rw [mem_support, q98, hip, map_zero, sub_zero] at hj
  exact hj

lemma q102 (t : ℕ × q76 → q0) : (Sum.elim 0 t : q77 → q0) ∈ q81 := by
  intro m
  have : q78 m (Sum.elim 0 t : q77 → q0) = 0 := rfl
  rw [this]
  exact (q73 (m+1)).zero_mem

open scoped Classical in
def q103 (p : Σ n, q64 (q72 n)) : q27 q81 :=
  Multiplicative.ofAdd ⟨Pi.single (q80 p.1 p.2) 1, by
    classical
    apply q101
    · intro m i
      exact Pi.single_eq_of_ne (q95 m p.1 i p.2) _
    · apply (Set.countable_singleton (q80 p.1 p.2)).mono
      intro x hx
      by_contra h
      exact hx (Pi.single_eq_of_ne h _)⟩

open scoped Classical in
lemma q104 (p : Σ n, q64 (q72 n)) : q28 (q103 p) = Pi.single (q80 p.1 p.2) 1 := rfl

def q105 (t : ℕ × q76 → q0) : q27 q81 :=
  Multiplicative.ofAdd ⟨Sum.elim (0 : (Σ n, q72 (n+1)) → q0) t, q102 t⟩

lemma q106 (t : ℕ × q76 → q0) : q28 (q105 t) = Sum.elim (0 : (Σ n, q72 (n+1)) → q0) t := rfl

lemma q107 : Continuous q105 := by
  apply continuous_ofAdd.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro (p | p)
  · exact continuous_const
  · exact continuous_apply p

open scoped Classical in
lemma q108 : Tendsto q103 cofinite (𝓝 1) := by
  have h1 : (1 : q27 q81) = Multiplicative.ofAdd (0 : q81) := rfl
  rw [h1]
  apply (continuous_ofAdd.tendsto _).comp
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_const_nhds.congr'
  -- all but at most one index give value 0 at x
  have : {p : Σ n, q64 (q72 n) | (Pi.single (q80 p.1 p.2) (1 : q0) : q77 → q0) x ≠ 0}.Subsingleton := by
    intro p hp q hq
    simp only [Set.mem_ofPred_eq] at hp hq
    have hp' : q80 p.1 p.2 = x := by
      by_contra h; exact hp (Pi.single_eq_of_ne (Ne.symm h) _)
    have hq' : q80 q.1 q.2 = x := by
      by_contra h; exact hq (Pi.single_eq_of_ne (Ne.symm h) _)
    rw [← hq'] at hp'
    exact q96 hp'
  filter_upwards [this.finite.compl_mem_cofinite] with p hp
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp
  exact hp.symm

/-- the compact set used to kill all non-`I` coordinates -/
def q109 : Set (q27 q81) := insert 1 (range q103) ∪ range q105

lemma q110 : IsCompact q109 :=
  q108.isCompact_insert_range_of_cofinite.union (isCompact_range q107)

def q111 (x : q77) : Prop := ∃ n i, x = q79 n i

open scoped Classical in
lemma q112 (c : q77 →₀ q0) (x : q77) : q13 c (fun z => if z = x then 1 else 0) = c x := by
  unfold q13
  rw [Finsupp.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · intro _; simp

open scoped Classical in
lemma q113 (x : q77) (hx : ¬ q111 x) :
    ∃ k ∈ q109, q28 k = fun z => if z = x then 1 else 0 := by
  rcases x with ⟨n, i | j⟩ | p
  · exact absurd ⟨n, i, rfl⟩ hx
  · refine ⟨q103 ⟨n, j⟩, Or.inl (Or.inr ⟨_, rfl⟩), ?_⟩
    rw [q104]
    funext z
    exact Pi.single_apply _ _ _
  · refine ⟨q105 (fun q => if q = p then 1 else 0), Or.inr ⟨_, rfl⟩, ?_⟩
    rw [q106]
    funext z
    rcases z with z | z
    · simp
    · simp only [Sum.elim_inr]
      by_cases h : z = p
      · subst h; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h]; exact (if_neg (fun h' => h (Sum.inr_injective h'))).symm

open scoped Classical in
lemma q114 {c : q77 →₀ q0} (hc : ∀ k ∈ q109, q13 c (q28 k) = 0) (x : q77) (hx : ¬ q111 x) :
    c x = 0 := by
  obtain ⟨k, hk, hkx⟩ := q113 x hx
  have := hc k hk
  rwa [hkx, q112] at this

/-! ### G4: the hull of `q81` -/

lemma q115 {I : Type*} (e : I → q77) (c : I →₀ q0) (v : q77 → q0) :
    q13 (Finsupp.mapDomain e c) v = q13 c (v ∘ e) := by
  unfold q13
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rfl

lemma q116 {ι : Type*} (t : Finset ι) (c : q77 →₀ q0) (v : ι → q77 → q0) :
    q13 c (∑ i ∈ t, v i) = ∑ i ∈ t, q13 c (v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, q15, ih]

lemma q117 : q46 q81 ≤ q82 := by
  rintro y ⟨K, hK, hKy⟩ n
  show q89 n y ∈ q73 n
  set B := (fun k : q27 q81 => q89 n (q28 k)) '' K with hB_def
  have hB : B.Finite := q94 K hK n
  have hWfin : ((Submodule.span q0 B : Submodule q0 (q72 n → q0)) : Set (q72 n → q0)).Finite :=
    q61 hB
  have hWA : Submodule.span q0 B ≤ q73 n :=
    Submodule.span_le.mpr (by rintro _ ⟨k, _, rfl⟩; exact q91 k n)
  by_contra hy
  have hyW : q89 n y ∉ Submodule.span q0 B := fun h => hy (hWA h)
  obtain ⟨c, hcW, hcy⟩ := q63 hWfin hyW
  have hpair : ∀ v : q77 → q0, q13 (Finsupp.mapDomain (q79 n) c) v = q13 c (q89 n v) :=
    fun v => q115 (q79 n) c v
  have := hKy (Finsupp.mapDomain (q79 n) c) (fun k hk => by
    rw [hpair]; exact hcW _ (Submodule.subset_span ⟨k, hk, rfl⟩))
  rw [hpair, hcy] at this
  exact one_ne_zero this

/-- block index of a coordinate -/
def q118 : q77 → ℕ
  | Sum.inl ⟨m, _⟩ => m
  | Sum.inr _ => 0

lemma q119 : q82 ≤ q46 q81 := by
  classical
  intro y hy
  let kv : ℕ → q77 → q0 := fun n => q86 (fun m => if m = n then q89 m y else 0)
  have hkv : ∀ n, kv n ∈ q81 := fun n => q88 (fun m => by
    by_cases h : m = n
    · rw [if_pos h]; exact hy m
    · rw [if_neg h]; exact (q73 m).zero_mem)
  have hkv_iC : ∀ n m i, kv n (q79 m i) = if m = n then y (q79 m i) else 0 := by
    intro n m i
    show (if m = n then q89 m y else 0) i = if m = n then y (q79 m i) else 0
    split_ifs <;> rfl
  let k : ℕ → q27 q81 := fun n => Multiplicative.ofAdd ⟨kv n, hkv n⟩
  have hk : Tendsto k atTop (𝓝 1) := by
    have h1 : (1 : q27 q81) = Multiplicative.ofAdd (0 : q81) := rfl
    rw [h1]
    apply (continuous_ofAdd.tendsto _).comp
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (q118 x)] with n hn
    rcases x with ⟨m, i | j⟩ | p
    · have hmn : m ≠ n := by simp only [q118] at hn; omega
      show (0 : q77 → q0) (q79 m i) = kv n (q79 m i)
      rw [hkv_iC, if_neg hmn]; rfl
    · have hmn : m ≠ n := by simp only [q118] at hn; omega
      show (0 : q77 → q0) (q80 m j) = j.1 (if m = n then q89 m y else 0)
      rw [if_neg hmn, map_zero]; rfl
    · rfl
  refine ⟨insert 1 (range k) ∪ q109, hk.isCompact_insert_range.union q110, fun c hc => ?_⟩
  have hc0 : ∀ x, ¬ q111 x → c x = 0 := q114 (fun k hk => hc k (Or.inr hk))
  let N : Finset ℕ := c.support.image q118
  have hcy : q13 c y = q13 c (∑ n ∈ N, kv n) := by
    apply q18
    intro x hx
    rcases x with ⟨m, i | j⟩ | p
    · show y (q79 m i) = (∑ n ∈ N, kv n) (q79 m i)
      rw [Finset.sum_apply]
      simp_rw [hkv_iC]
      rw [Finset.sum_ite_eq N m (fun _ => y (q79 m i)), if_pos]
      exact Finset.mem_image.mpr ⟨_, hx, rfl⟩
    · exfalso
      refine (Finsupp.mem_support_iff.mp hx) (hc0 _ ?_)
      rintro ⟨n', i', h⟩
      exact q95 n' m i' j h.symm
    · exfalso
      refine (Finsupp.mem_support_iff.mp hx) (hc0 _ ?_)
      rintro ⟨n', i', h⟩
      simp [q79] at h
  rw [hcy, q116]
  apply Finset.sum_eq_zero
  intro n _
  exact hc (k n) (Or.inl (Or.inr ⟨n, rfl⟩))

lemma q120 : q46 q81 = q82 := le_antisymm q117 q119



/-! ### q129: compact subsets of the dual of `q81` are finite -/

lemma q121 : Injective (q35 q85) := by
  intro χ ψ h
  rw [← q41 q85 χ, ← q41 q85 ψ, h]

lemma q122 (f : (q77 →₀ q0) →ₗ[q0] q0) (c : q77 →₀ q0) :
    q13 c (fun x => f (Finsupp.single x 1)) = f c := by
  unfold q13
  conv_rhs => rw [← Finsupp.sum_single c]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr (fun x _ => ?_)
  rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- the q123 of `χ₀`: characters agreeing with `χ₀` on `q109` -/
def q123 (χ₀ : PontryaginDual (q27 q81)) : Set (PontryaginDual (q27 q81)) :=
  {χ | ∀ k ∈ q109, χ k = χ₀ k}

lemma q124 (χ₀ : PontryaginDual (q27 q81)) : IsOpen (q123 χ₀) :=
  q26 q30 q110 χ₀

lemma q125 (χ₀ : PontryaginDual (q27 q81)) : IsClosed (q123 χ₀) := by
  have : q123 χ₀ = ⋂ k ∈ q109, {χ : PontryaginDual (q27 q81) | χ k = χ₀ k} := by
    ext χ; simp [q123]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_eq (continuous_eval_const k) continuous_const

open scoped Classical in
lemma q126 {χ₀ χ : PontryaginDual (q27 q81)} (hχ : χ ∈ q123 χ₀) (x : q77) (hx : ¬ q111 x) :
    q35 q85 χ x = q35 q85 χ₀ x := by
  obtain ⟨k, hk, hkx⟩ := q113 x hx
  have h := hχ k hk
  rw [q37 q85 χ k, q37 q85 χ₀ k, hkx, q112, q112] at h
  exact q3 h

lemma q127 (n : ℕ) : Injective (q79 n) := by
  intro a b h
  have h1 : (⟨n, Sum.inl a⟩ : Σ k, q72 (k+1)) = ⟨n, Sum.inl b⟩ := Sum.inl_injective h
  have h2 : (Sum.inl a : q72 n ⊕ q64 (q72 n)) = Sum.inl b := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  exact Sum.inl_injective h2

lemma q128 (L : Set (PontryaginDual (q27 q81))) (hL : IsCompact L)
    (χ₀ : PontryaginDual (q27 q81)) : (L ∩ q123 χ₀).Finite := by
  classical
  by_contra hinf
  set d : PontryaginDual (q27 q81) → q77 →₀ q0 := fun χ => q35 q85 χ - q35 q85 χ₀
    with hd_def
  have hdinj : Injective d := by
    intro χ ψ h
    apply q121
    simpa [d] using h
  have himg : (d '' (L ∩ q123 χ₀)).Infinite := (Set.infinite_image_iff hdinj.injOn).mpr hinf
  obtain ⟨a, hli, ha⟩ := q62 himg
  choose χm hχm hχma using ha
  have hLc : IsCompact (L ∩ q123 χ₀) := hL.inter_right (q125 χ₀)
  have : (Filter.map χm cofinite).NeBot := Filter.map_neBot
  obtain ⟨χs, hχs, hcl⟩ := hLc.exists_clusterPt (f := Filter.map χm cofinite)
    (le_principal_iff.mpr (mem_map.mpr (Filter.Eventually.of_forall hχm)))
  obtain ⟨M, f, hf0, hf1⟩ := q60 hli (d χs)
  set p' : q77 → q0 := fun x => f (Finsupp.single x 1) with hp'
  -- vanishing at non-I coordinates
  have hdI : ∀ χ ∈ q123 χ₀, ∀ x, ¬ q111 x → d χ x = 0 := by
    intro χ hχ x hx
    simp only [d, Finsupp.coe_sub, Pi.sub_apply, q126 hχ x hx, sub_self]
  -- the countable set of relevant coordinates
  set S : Set q77 := (⋃ m, ((a m).support : Set q77)) ∪ ((d χs).support : Set q77) with hS_def
  have hS : S.Countable :=
    (countable_iUnion fun m => (a m).support.countable_toSet).union
      (d χs).support.countable_toSet
  choose b hb hbt using fun n => q75 n (q79 n ⁻¹' S) (hS.preimage (q127 n))
    (fun i => p' (q79 n i))
  set gv : q77 → q0 := q86 b with hgv
  have hgvG : gv ∈ q81 := q88 hb
  have hgv_pair : ∀ c : q77 →₀ q0, (c.support : Set q77) ⊆ S → (∀ x, ¬ q111 x → c x = 0) →
      q13 c gv = q13 c p' := by
    intro c hcS hcI
    apply q18
    intro x hx
    by_cases hxI : q111 x
    · obtain ⟨n, i, rfl⟩ := hxI
      exact hbt n i (hcS hx)
    · exact absurd (hcI x hxI) (Finsupp.mem_support_iff.mp hx)
  have ham : ∀ m, a m = d (χm m) := fun m => (hχma m).symm
  have h1 : ∀ m, M ≤ m → q13 (a m) gv = 1 := by
    intro m hm
    rw [hgv_pair (a m) (fun x hx => Or.inl (mem_iUnion.mpr ⟨m, hx⟩)),
      hp', q122, hf1 m hm]
    intro x hx
    rw [ham m]
    exact hdI _ (hχm m).2 x hx
  have h0 : q13 (d χs) gv = 0 := by
    rw [hgv_pair (d χs) (fun x hx => Or.inr hx) (hdI χs hχs.2), hp', q122, hf0]
  set g : q27 q81 := Multiplicative.ofAdd ⟨gv, hgvG⟩ with hg
  have hcoef : ∀ χ, q35 q85 χ = q35 q85 χ₀ + d χ := by
    intro χ; simp [d]
  have hval : q28 g = gv := rfl
  let O : Set (PontryaginDual (q27 q81)) := {χ | ∀ k ∈ ({g} : Set (q27 q81)), χ k = χs k}
  have hO : IsOpen O := q26 q30 isCompact_singleton χs
  have hχsO : χs ∈ O := fun _ _ => rfl
  have hfreq := (mapClusterPt_iff_frequently.mp hcl) O (hO.mem_nhds hχsO)
  rw [Filter.frequently_cofinite_iff_infinite] at hfreq
  apply hfreq
  apply (Set.finite_lt_nat M).subset
  intro m hm
  simp only [Set.mem_ofPred_eq] at hm ⊢
  by_contra hmM
  have hmM' : M ≤ m := not_lt.mp hmM
  have heq : χm m g = χs g := hm g rfl
  rw [q37 q85 (χm m) g, q37 q85 χs g, hcoef (χm m), hcoef χs, hval,
    q14, q14, ← ham m, h1 m hmM', h0, q2, q2, sgn_zero,
    mul_one] at heq
  have : q1 1 = 1 := by
    have := congrArg (fun z => (q1 (q13 (q35 q85 χ₀) gv))⁻¹ * z) heq
    simpa using this
  exact q4 this

lemma q129 (L : Set (PontryaginDual (q27 q81))) (hL : IsCompact L) : L.Finite := by
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun χ₀ : L => q123 χ₀)
    (fun χ₀ => q124 χ₀) (fun χ hχ => mem_iUnion.mpr ⟨⟨χ, hχ⟩, fun _ _ => rfl⟩)
  have : L = ⋃ i ∈ t, (L ∩ q123 i) := by
    apply Subset.antisymm
    · intro χ hχ
      obtain ⟨i, hi, hχi⟩ := mem_iUnion₂.mp (ht hχ)
      exact mem_iUnion₂.mpr ⟨i, hi, hχ, hχi⟩
    · exact iUnion₂_subset fun i _ => inter_subset_left
  rw [this]
  exact t.finite_toSet.biUnion fun i _ => q128 L hL i



/-! ### G6: the shift isomorphism `q82 ≅ q81` -/

def σ : q77 → q77
  | Sum.inl ⟨n, i⟩ => Sum.inl ⟨n+1, Sum.inl i⟩
  | Sum.inr (0, Sum.inl u) => Sum.inl ⟨0, Sum.inl u⟩
  | Sum.inr (0, Sum.inr ⟨n, j⟩) => Sum.inl ⟨n, Sum.inr j⟩
  | Sum.inr (k+1, y) => Sum.inr (k, y)

def τ : q77 → q77
  | Sum.inl ⟨0, Sum.inl u⟩ => Sum.inr (0, Sum.inl u)
  | Sum.inl ⟨n+1, Sum.inl i⟩ => Sum.inl ⟨n, i⟩
  | Sum.inl ⟨n, Sum.inr j⟩ => Sum.inr (0, Sum.inr ⟨n, j⟩)
  | Sum.inr (k, y) => Sum.inr (k+1, y)

lemma στ (x : q77) : σ (τ x) = x := by
  rcases x with ⟨n, i | j⟩ | ⟨k, y⟩
  · cases n <;> rfl
  · cases n <;> rfl
  · rfl

lemma τσ (x : q77) : τ (σ x) = x := by
  rcases x with ⟨n, i⟩ | ⟨k, y | ⟨n, j⟩⟩
  · rfl
  · cases k <;> rfl
  · cases k
    · cases n <;> rfl
    · rfl

lemma q130σ_mem {y : q77 → q0} (hy : y ∈ q82) : y ∘ σ ∈ q81 := fun n => hy (n+1)

lemma q130τ_mem {x : q77 → q0} (hx : x ∈ q81) : x ∘ τ ∈ q82 := by
  intro n
  cases n with
  | zero => exact Submodule.mem_top
  | succ m => exact hx m

lemma q131 (π : q77 → q77) : Continuous (fun y : q77 → q0 => y ∘ π) :=
  continuous_pi fun z => continuous_apply (π z)

def q132 : q27 q82 ≃ₜ* q27 q81 where
  toFun y := Multiplicative.ofAdd ⟨q28 y ∘ σ, q130σ_mem (Multiplicative.toAdd y).2⟩
  invFun x := Multiplicative.ofAdd ⟨q28 x ∘ τ, q130τ_mem (Multiplicative.toAdd x).2⟩
  left_inv y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext z
    show q28 y (σ (τ z)) = q28 y z
    rw [στ]
  right_inv x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext z
    show q28 x (τ (σ z)) = q28 x z
    rw [τσ]
  map_mul' y y' := rfl
  continuous_toFun := continuous_ofAdd.comp
    (((q131 σ).comp q29).subtype_mk _)
  continuous_invFun := continuous_ofAdd.comp
    (((q131 τ).comp q29).subtype_mk _)

def q133 {H₁ H₂ : Submodule q0 (q77 → q0)} (h : H₁ = H₂) : q27 H₁ ≃ₜ* q27 H₂ := by
  subst h; exact ContinuousMulEquiv.refl _

/-- the main isomorphism `q81 ≅ q81^^` -/
def q134 : q27 q81 ≃ₜ* PontryaginDual (PontryaginDual (q27 q81)) :=
  (q132.symm.trans (q133 q120.symm)).trans (q57 q85 q129)

/-! ### G7: the canonical evaluation is not surjective -/

open scoped Classical in
def q135 : q77 → q0 := fun z => if z ∈ range (q80 0) then 1 else 0

lemma q136 : q135 ∈ q82 := by
  classical
  intro n
  have : q78 n q135 ∘ Sum.inl = 0 := by
    funext i
    show q135 (q79 n i) = 0
    simp only [q135]
    rw [if_neg]
    rintro ⟨j, hj⟩
    exact q95 n 0 i j hj.symm
  rw [this]
  exact (q73 n).zero_mem

lemma q137 : q135 ∉ q81 := by
  classical
  intro h
  have h0 := ((q99.mp h) 0).2
  have hall : Function.support (q98 0 q135) = univ := by
    apply eq_univ_of_forall
    intro j
    rw [mem_support, q98]
    have h1 : q135 (q80 0 j) = 1 := by simp only [q135]; rw [if_pos ⟨j, rfl⟩]
    have h2 : q89 0 q135 = 0 := by
      funext i
      show q135 (q79 0 i) = 0
      simp only [q135]
      rw [if_neg]
      rintro ⟨j', hj'⟩
      exact q95 0 0 i j' hj'.symm
    rw [h1, h2, map_zero, sub_zero]
    exact one_ne_zero
  rw [hall] at h0
  apply Cardinal.not_countable_real
  have : ((fun u : ℝ => ((0 : (q72 0 → q0) →ₗ[q0] q0), u) : ℝ → q64 (q72 0)) ⁻¹' univ).Countable :=
    h0.preimage (fun a b hab => (Prod.mk.inj hab).2)
  simpa using this

theorem q138 :
    ∃ (G : Type) (group : CommGroup G) (topology : TopologicalSpace G),
      letI : CommGroup G := group
      letI : TopologicalSpace G := topology
      IsTopologicalGroup G ∧ T2Space G ∧
        Nonempty (ContinuousMulEquiv G (PontryaginDual (PontryaginDual G))) ∧
        ¬ ∃ e : ContinuousMulEquiv G (PontryaginDual (PontryaginDual G)),
          ∀ (x : G) (χ : PontryaginDual G), e x χ = χ x := by
  refine ⟨q27 q81, inferInstance, inferInstance, inferInstance, inferInstanceAs (T2Space q81),
    ⟨q134⟩, ?_⟩
  rintro ⟨e, he⟩
  have hy : q135 ∈ q46 q81 := q120 ▸ q136
  set Ψ := q50 q85 ⟨q135, hy⟩ with hΨ
  obtain ⟨x, hx⟩ := e.surjective Ψ
  apply q137
  have : q28 x = q135 := by
    funext z
    have h1 := he x (q39 (Finsupp.single z 1))
    rw [hx, bidualOf_apply, q40, chr_apply, q17, q17, one_mul,
      one_mul] at h1
    exact (q3 h1).symm
  rw [← this]
  exact q90 x


end MO45714

theorem OMA.solution : type_of% @OMA.S_mo_45714.main := MO45714.q138
