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
Construction (exponent-two groups, F = ZMod 2), adapted from the Elastic Council Round-0 sketch:
* E-part: for a dense subgroup `H` of `F^X`, every continuous character is `x ↦ (-1)^⟨c,x⟩`
  with `c` finitely supported; if all compact subsets of the dual are finite, the bidual is the
  compact-span hull `Hull H` with the subspace topology (`bidualEquiv`).
* A tower `A 0 = F^ℝ`, `A (n+1) = T (A n)` where `T` twists by all linear functionals with
  countably supported defects (replicated over `ℝ`), and `Gs = ∏ A (n+1) × F^(ℕ × Y)`.
* `Hull Gs = Hc` (G2, G4), compact subsets of `Gs^` are finite (G5), `Hc ≅ Gs` by a coordinate
  shift (G6), and an explicit element of `Hull Gs \ Gs` shows the evaluation is not onto (G7).
-/

open Topology Filter Set Function

noncomputable section

namespace MO45714

abbrev F := ZMod 2

/-! ### The sign character `F → Circle` -/

def sgn (a : F) : Circle := ZMod.toCircle a

lemma sgn_add (a b : F) : sgn (a + b) = sgn a * sgn b := AddChar.map_add_eq_mul _ a b

@[simp] lemma sgn_zero : sgn 0 = 1 := AddChar.map_zero_eq_one _

lemma sgn_injective : Injective sgn := ZMod.injective_toCircle

lemma sgn_one_ne : sgn 1 ≠ 1 := by
  intro h
  have := sgn_injective (h.trans sgn_zero.symm)
  exact absurd this (by decide)

lemma sgn_eq_one_iff (a : F) : sgn a = 1 ↔ a = 0 := by
  constructor
  · intro h; exact sgn_injective (h.trans sgn_zero.symm)
  · rintro rfl; exact sgn_zero

lemma F_add_self (a : F) : a + a = 0 := by
  fin_cases a <;> decide

lemma F_cases (a : F) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sgn_one_mul_self : sgn 1 * sgn 1 = 1 := by
  rw [← sgn_add, F_add_self, sgn_zero]

lemma circle_sq_eq_one {z : Circle} (hz : z * z = 1) : z = 1 ∨ z = sgn 1 := by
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
    rcases key (sgn 1) sgn_one_mul_self with h' | h'
    · exact absurd h' sgn_one_ne
    · exact Circle.ext (h.trans h'.symm)

open scoped Classical in
/-- decoding a sign back into `F` -/
def lg (z : Circle) : F := if z = 1 then 0 else 1

open scoped Classical in
lemma sgn_lg {z : Circle} (hz : z = 1 ∨ z = sgn 1) : sgn (lg z) = z := by
  rcases hz with rfl | rfl
  · simp [lg]
  · simp [lg, sgn_one_ne]

open scoped Classical in
@[simp] lemma lg_sgn (a : F) : lg (sgn a) = a := by
  rcases F_cases a with rfl | rfl
  · simp [lg]
  · simp [lg, sgn_one_ne]

lemma continuous_sgn : Continuous sgn := continuous_of_discreteTopology

/-! ### The pairing between finitely supported and arbitrary vectors -/

section pairing
variable {X : Type*}

def pair (c : X →₀ F) (y : X → F) : F := c.sum (fun x a => a * y x)

lemma pair_add_left (c c' : X →₀ F) (y : X → F) : pair (c + c') y = pair c y + pair c' y := by
  unfold pair
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma pair_add_right (c : X →₀ F) (y y' : X → F) : pair c (y + y') = pair c y + pair c y' := by
  unfold pair
  simp only [Pi.add_apply, mul_add]
  exact Finsupp.sum_add

lemma pair_smul_right (c : X →₀ F) (a : F) (y : X → F) : pair c (a • y) = a * pair c y := by
  unfold pair
  simp only [Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr (fun _ _ => by ring)

@[simp] lemma pair_zero_left (y : X → F) : pair 0 y = 0 := by simp [pair]

@[simp] lemma pair_zero_right (c : X →₀ F) : pair c 0 = 0 := by simp [pair]

lemma pair_single (x : X) (a : F) (y : X → F) : pair (Finsupp.single x a) y = a * y x := by
  unfold pair
  exact Finsupp.sum_single_index (by simp)

lemma pair_congr {c : X →₀ F} {y y' : X → F} (h : ∀ x ∈ c.support, y x = y' x) :
    pair c y = pair c y' := by
  unfold pair
  exact Finsupp.sum_congr (fun x hx => by rw [h x hx])

lemma pair_sum_single (S : Finset X) (b : X → F) (y : X → F) :
    pair (∑ s ∈ S, Finsupp.single s (b s)) y = ∑ s ∈ S, b s * y s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, pair_add_left, pair_single, ih]

lemma pair_pi_single [DecidableEq X] (c : X →₀ F) (s : X) : pair c (Pi.single s 1) = c s := by
  unfold pair
  rw [Finsupp.sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · intro _; simp

lemma continuous_pair (c : X →₀ F) : Continuous (fun y : X → F => pair c y) := by
  unfold pair Finsupp.sum
  exact continuous_finsetSum _ (fun x _ =>
    (continuous_of_discreteTopology (f := fun a : F => c x * a)).comp (continuous_apply x))

end pairing

/-! ### Compact-open neighbourhoods in Pontryagin duals -/

section CO
variable {G : Type*} [Monoid G] [TopologicalSpace G]

omit [Monoid G] in
lemma co_exists_compact {Z : Type*} [TopologicalSpace Z] {O : Set C(G, Z)} (hO : IsOpen O) :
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

lemma dual_exists_compact {O : Set (PontryaginDual G)} (hO : IsOpen O) {χ : PontryaginDual G}
    (hχ : χ ∈ O) : ∃ K : Set G, IsCompact K ∧ {ψ : PontryaginDual G | ∀ k ∈ K, ψ k = χ k} ⊆ O := by
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨K, hK, h⟩ := co_exists_compact hO' _ hχ
  exact ⟨K, hK, fun ψ hψ => h hψ⟩

end CO

instance instCECDual {A : Type*} [Monoid A] [TopologicalSpace A] :
    ContinuousEvalConst (PontryaginDual A) A Circle :=
  inferInstanceAs (ContinuousEvalConst (A →ₜ* Circle) A Circle)

/-! ### Exponent-two groups and their characters -/

lemma char_val {G : Type*} [Monoid G] [TopologicalSpace G] (h2 : ∀ g : G, g * g = 1)
    (χ : PontryaginDual G) (g : G) : χ g = 1 ∨ χ g = sgn 1 :=
  circle_sq_eq_one (by rw [← map_mul, h2, map_one])

lemma dual_mul_self {G : Type*} [Monoid G] [TopologicalSpace G] (h2 : ∀ g : G, g * g = 1)
    (χ : PontryaginDual G) : χ * χ = 1 := by
  refine PontryaginDual.ext fun g => ?_
  show χ g * χ g = 1
  rcases char_val h2 χ g with h | h
  · rw [h, mul_one]
  · rw [h, sgn_one_mul_self]

lemma dual_isOpen_eqOn {G : Type*} [Monoid G] [TopologicalSpace G] (h2 : ∀ g : G, g * g = 1)
    {K : Set G} (hK : IsCompact K) (χ : PontryaginDual G) :
    IsOpen {ψ : PontryaginDual G | ∀ k ∈ K, ψ k = χ k} := by
  have hN : IsOpen {ψ : PontryaginDual G | MapsTo ψ K {z | z ≠ sgn 1}} :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_ne)
  have : {ψ : PontryaginDual G | ∀ k ∈ K, ψ k = χ k} =
      (fun ψ => ψ * χ⁻¹) ⁻¹' {ψ : PontryaginDual G | MapsTo ψ K {z | z ≠ sgn 1}} := by
    ext ψ
    simp only [Set.mem_ofPred_eq, mem_preimage, MapsTo]
    constructor
    · intro h k hk
      have : (ψ * χ⁻¹) k = ψ k * (χ k)⁻¹ := rfl
      rw [this, h k hk, mul_inv_cancel]
      exact sgn_one_ne.symm
    · intro h k hk
      have h' := h hk
      have e : (ψ * χ⁻¹) k = ψ k * (χ k)⁻¹ := rfl
      rcases char_val h2 (ψ * χ⁻¹) k with h1 | h1
      · rw [e, mul_inv_eq_one] at h1; exact h1
      · exact absurd h1 h'
  rw [this]
  exact hN.preimage (continuous_mul_const _)

section Grp
variable {X : Type}

abbrev Grp (H : Submodule F (X → F)) := Multiplicative ↥H

variable {H : Submodule F (X → F)}

def val (k : Grp H) : X → F := ((Multiplicative.toAdd k : H) : X → F)

lemma continuous_val : Continuous (val (H := H)) :=
  continuous_subtype_val.comp continuous_toAdd

@[simp] lemma val_mul (k k' : Grp H) : val (k * k') = val k + val k' := rfl
@[simp] lemma val_one : val (1 : Grp H) = 0 := rfl
@[simp] lemma val_ofAdd (h : H) : val (Multiplicative.ofAdd h) = (h : X → F) := rfl

lemma grp_mul_self (k : Grp H) : k * k = 1 := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext x
  show val k x + val k x = 0
  exact F_add_self _

open scoped Classical in
/-- weak density -/
def Dense2 (H : Submodule F (X → F)) : Prop :=
  ∀ (S : Finset X) (s : X), ∃ h ∈ H, ∀ t ∈ S, h t = if t = s then 1 else 0

/-- the linear functional attached to a character -/
def phi (χ : PontryaginDual (Grp H)) : H →ₗ[F] F where
  toFun h := lg (χ (Multiplicative.ofAdd h))
  map_add' h h' := by
    apply sgn_injective
    rw [sgn_add, sgn_lg (char_val grp_mul_self χ _), sgn_lg (char_val grp_mul_self χ _),
      sgn_lg (char_val grp_mul_self χ _), ofAdd_add, map_mul]
  map_smul' a h := by
    rcases F_cases a with rfl | rfl
    · simp only [zero_smul, ofAdd_zero, map_one, RingHom.id_apply]
      apply sgn_injective
      rw [sgn_lg (Or.inl rfl), sgn_zero]
    · simp

lemma sgn_phi (χ : PontryaginDual (Grp H)) (h : H) :
    sgn (phi χ h) = χ (Multiplicative.ofAdd h) := sgn_lg (char_val grp_mul_self χ _)

lemma exists_coef (hd : Dense2 H) (χ : PontryaginDual (Grp H)) :
    ∃ c : X →₀ F, ∀ h : H, phi χ h = pair c (h : X → F) := by
  classical
  have hc : Continuous (fun h : H => χ (Multiplicative.ofAdd h)) :=
    χ.continuous.comp continuous_ofAdd
  have hU : IsOpen ((fun h : H => χ (Multiplicative.ofAdd h)) ⁻¹' {z | z ≠ sgn 1}) :=
    isOpen_ne.preimage hc
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hU
  have h0V : (0 : X → F) ∈ V := by
    have : (0 : H) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]
      simp only [mem_preimage, ofAdd_zero, map_one, Set.mem_ofPred_eq]
      exact sgn_one_ne.symm
    simpa using this
  obtain ⟨S, u, hu, hSV⟩ := isOpen_pi_iff.mp hV 0 h0V
  have key : ∀ h : H, (∀ s ∈ S, (h : X → F) s = 0) → phi χ h = 0 := by
    intro h hh
    have hmem : (h : X → F) ∈ V := hSV (fun s hs => by
      show (h : X → F) s ∈ u s
      rw [hh s hs]; exact (hu s hs).2)
    have hne : χ (Multiplicative.ofAdd h) ≠ sgn 1 := by
      have : h ∈ (fun h : H => χ (Multiplicative.ofAdd h)) ⁻¹' {z | z ≠ sgn 1} := by
        rw [← hVeq]; exact hmem
      exact this
    apply sgn_injective
    rw [sgn_phi, sgn_zero]
    rcases char_val grp_mul_self χ (Multiplicative.ofAdd h) with h1 | h1
    · exact h1
    · exact absurd h1 hne
  choose w hwH hw using fun s => hd S s
  let w' : X → H := fun s => ⟨w s, hwH s⟩
  refine ⟨∑ s ∈ S, Finsupp.single s (phi χ (w' s)), fun h => ?_⟩
  rw [pair_sum_single]
  set r : H := h - ∑ s ∈ S, (h : X → F) s • w' s with hr_def
  have hr : ∀ t ∈ S, (r : X → F) t = 0 := by
    intro t ht
    simp only [r, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w']
    rw [Finset.sum_eq_single t]
    · simp [hw t t ht]
    · intro b _ hbt
      rw [hw b t ht, if_neg (Ne.symm hbt)]
      simp
    · intro h'; exact absurd ht h'
  have hsplit : h = r + ∑ s ∈ S, (h : X → F) s • w' s := by simp [r]
  rw [hsplit, map_add, key r hr, zero_add, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  simp [r, w']

def coef (hd : Dense2 H) (χ : PontryaginDual (Grp H)) : X →₀ F :=
  Classical.choose (exists_coef hd χ)

lemma phi_eq_pair (hd : Dense2 H) (χ : PontryaginDual (Grp H)) (h : H) :
    phi χ h = pair (coef hd χ) (h : X → F) :=
  Classical.choose_spec (exists_coef hd χ) h

lemma char_eq (hd : Dense2 H) (χ : PontryaginDual (Grp H)) (k : Grp H) :
    χ k = sgn (pair (coef hd χ) (val k)) := by
  calc χ k = χ (Multiplicative.ofAdd (Multiplicative.toAdd k)) := rfl
  _ = sgn (phi χ (Multiplicative.toAdd k)) := (sgn_phi χ _).symm
  _ = sgn (pair (coef hd χ) (val k)) := by rw [phi_eq_pair]; rfl

lemma pair_eq_of_dense (hd : Dense2 H) {c c' : X →₀ F}
    (h : ∀ k : H, pair c (k : X → F) = pair c' (k : X → F)) : c = c' := by
  classical
  ext s
  obtain ⟨w, hwH, hw⟩ := hd (c.support ∪ c'.support ∪ {s}) s
  have e1 : pair c w = c s := by
    rw [← pair_pi_single c s]
    apply pair_congr
    intro x hx
    rw [hw x (by simp [hx])]
    by_cases hxs : x = s
    · subst hxs; simp
    · simp [hxs]
  have e2 : pair c' w = c' s := by
    rw [← pair_pi_single c' s]
    apply pair_congr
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
def chr (c : X →₀ F) : PontryaginDual (Grp H) :=
  { toFun := fun k => sgn (pair c (val k))
    map_one' := by simp
    map_mul' := fun k k' => by rw [val_mul, pair_add_right, sgn_add]
    continuous_toFun := continuous_sgn.comp ((continuous_pair c).comp continuous_val) }

@[simp] lemma chr_apply (c : X →₀ F) (k : Grp H) : chr c k = sgn (pair c (val k)) := rfl

lemma coef_chr (hd : Dense2 H) (c : X →₀ F) : coef hd (chr (H := H) c) = c := by
  apply pair_eq_of_dense hd
  intro k
  apply sgn_injective
  rw [← val_ofAdd k, ← char_eq hd, chr_apply]

lemma chr_coef (hd : Dense2 H) (χ : PontryaginDual (Grp H)) : chr (coef hd χ) = χ := by
  refine PontryaginDual.ext fun k => ?_
  rw [chr_apply, char_eq hd]

lemma chr_add (c c' : X →₀ F) : chr (H := H) (c + c') = chr c * chr c' := by
  refine PontryaginDual.ext fun k => ?_
  show sgn (pair (c + c') (val k)) = sgn (pair c (val k)) * sgn (pair c' (val k))
  rw [pair_add_left, sgn_add]

lemma chr_zero : chr (H := H) 0 = 1 := by
  refine PontryaginDual.ext fun k => ?_
  show sgn (pair 0 (val k)) = 1
  simp

lemma coef_mul (hd : Dense2 H) (χ ψ : PontryaginDual (Grp H)) :
    coef hd (χ * ψ) = coef hd χ + coef hd ψ := by
  conv_lhs => rw [← chr_coef hd χ, ← chr_coef hd ψ, ← chr_add, coef_chr]

lemma coef_one (hd : Dense2 H) : coef hd (1 : PontryaginDual (Grp H)) = 0 := by
  rw [← chr_zero, coef_chr]

/-! ### The bidual of a dense exponent-two group -/

/-- compact-span hull -/
def Hull (H : Submodule F (X → F)) : Submodule F (X → F) where
  carrier := {y | ∃ K : Set (Grp H), IsCompact K ∧
    ∀ c : X →₀ F, (∀ k ∈ K, pair c (val k) = 0) → pair c y = 0}
  add_mem' := by
    rintro y y' ⟨K, hK, h⟩ ⟨K', hK', h'⟩
    refine ⟨K ∪ K', hK.union hK', fun c hc => ?_⟩
    rw [pair_add_right, h c (fun k hk => hc k (Or.inl hk)), h' c (fun k hk => hc k (Or.inr hk)),
      add_zero]
  zero_mem' := ⟨∅, isCompact_empty, fun c _ => pair_zero_right c⟩
  smul_mem' := by
    rintro a y ⟨K, hK, h⟩
    exact ⟨K, hK, fun c hc => by rw [pair_smul_right, h c hc, mul_zero]⟩

lemma dual_mul_self' (χ : PontryaginDual (Grp H)) : χ * χ = 1 := dual_mul_self grp_mul_self χ

/-- evaluation of a hull vector as a homomorphism on the dual -/
def bidualHom (hd : Dense2 H) (y : X → F) : PontryaginDual (Grp H) →* Circle where
  toFun χ := sgn (pair (coef hd χ) y)
  map_one' := by rw [coef_one]; simp
  map_mul' χ ψ := by rw [coef_mul, pair_add_left, sgn_add]

lemma continuous_bidualHom (hd : Dense2 H) {y : X → F} (hy : y ∈ Hull H) :
    Continuous (bidualHom hd y) := by
  obtain ⟨K, hK, hKy⟩ := hy
  apply continuous_of_continuousAt_one
  have hN : IsOpen {ψ : PontryaginDual (Grp H) | ∀ k ∈ K, ψ k = (1 : PontryaginDual (Grp H)) k} :=
    dual_isOpen_eqOn grp_mul_self hK 1
  have h1N : (1 : PontryaginDual (Grp H)) ∈
      {ψ : PontryaginDual (Grp H) | ∀ k ∈ K, ψ k = (1 : PontryaginDual (Grp H)) k} :=
    fun _ _ => rfl
  intro W hW
  rw [map_one] at hW
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hN.mem_nhds h1N) (fun χ hχ => ?_)
  have : bidualHom hd y χ = 1 := by
    show sgn (pair (coef hd χ) y) = 1
    rw [hKy (coef hd χ) (fun k hk => ?_), sgn_zero]
    have := hχ k hk
    rw [char_eq hd χ k] at this
    exact (sgn_eq_one_iff _).mp this
  show bidualHom hd y χ ∈ W
  rw [this]
  exact mem_of_mem_nhds hW

def bidualOf (hd : Dense2 H) (y : Hull H) : PontryaginDual (PontryaginDual (Grp H)) :=
  { bidualHom hd (y : X → F) with continuous_toFun := continuous_bidualHom hd y.2 }

@[simp] lemma bidualOf_apply (hd : Dense2 H) (y : Hull H) (χ : PontryaginDual (Grp H)) :
    bidualOf hd y χ = sgn (pair (coef hd χ) (y : X → F)) := rfl

/-- decoding a bidual element -/
def yOf (Ψ : PontryaginDual (PontryaginDual (Grp H))) : X → F :=
  fun x => lg (Ψ (chr (Finsupp.single x 1)))

lemma bidual_chr (Ψ : PontryaginDual (PontryaginDual (Grp H))) (c : X →₀ F) :
    Ψ (chr c) = sgn (pair c (yOf Ψ)) := by
  induction c using Finsupp.induction with
  | zero => rw [chr_zero, map_one, pair_zero_left, sgn_zero]
  | single_add x a c _ _ ih =>
    rw [chr_add, map_mul, ih, pair_add_left, sgn_add]
    congr 1
    rcases F_cases a with rfl | rfl
    · rw [Finsupp.single_zero, chr_zero, map_one, pair_zero_left, sgn_zero]
    · rw [pair_single, one_mul]
      exact (sgn_lg (char_val dual_mul_self' Ψ _)).symm

lemma yOf_mem (_hd : Dense2 H) (Ψ : PontryaginDual (PontryaginDual (Grp H))) :
    yOf Ψ ∈ Hull H := by
  have hO : IsOpen (Ψ ⁻¹' {z | z ≠ sgn 1}) := isOpen_ne.preimage Ψ.continuous
  have h1 : (1 : PontryaginDual (Grp H)) ∈ Ψ ⁻¹' {z | z ≠ sgn 1} := by
    show Ψ 1 ≠ sgn 1
    rw [map_one]; exact sgn_one_ne.symm
  obtain ⟨K, hK, hKO⟩ := dual_exists_compact hO h1
  refine ⟨K, hK, fun c hc => ?_⟩
  have hmem : chr c ∈ {ψ : PontryaginDual (Grp H) | ∀ k ∈ K, ψ k = (1 : PontryaginDual (Grp H)) k} := by
    intro k hk
    rw [chr_apply, hc k hk, sgn_zero]
    rfl
  have hne : Ψ (chr c) ≠ sgn 1 := hKO hmem
  rw [bidual_chr] at hne
  rcases F_cases (pair c (yOf Ψ)) with h | h
  · exact h
  · rw [h] at hne; exact absurd rfl hne

lemma bidualOf_yOf (hd : Dense2 H) (Ψ : PontryaginDual (PontryaginDual (Grp H))) :
    bidualOf hd ⟨yOf Ψ, yOf_mem hd Ψ⟩ = Ψ := by
  refine PontryaginDual.ext fun χ => ?_
  rw [bidualOf_apply, ← bidual_chr, chr_coef]

lemma yOf_bidualOf (hd : Dense2 H) (y : Hull H) : yOf (bidualOf hd y) = y := by
  funext x
  simp only [yOf, bidualOf_apply, coef_chr, pair_single, one_mul, lg_sgn]

lemma continuous_yOf : Continuous (yOf (H := H)) := by
  apply continuous_pi
  intro x
  have hev : Continuous (fun Ψ : PontryaginDual (PontryaginDual (Grp H)) =>
      Ψ (chr (Finsupp.single x 1))) :=
    continuous_eval_const (chr (H := H) (Finsupp.single x 1))
  apply continuous_discrete_rng.mpr
  intro b
  rcases F_cases b with rfl | rfl
  · have : (fun Ψ : PontryaginDual (PontryaginDual (Grp H)) => yOf Ψ x) ⁻¹' {0} =
        (fun Ψ : PontryaginDual (PontryaginDual (Grp H)) => Ψ (chr (Finsupp.single x 1))) ⁻¹'
          {z | z ≠ sgn 1} := by
      ext Ψ
      simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, yOf]
      rcases char_val dual_mul_self' Ψ (chr (Finsupp.single x 1)) with h | h
      · rw [h]; simp [lg, sgn_one_ne.symm]
      · rw [h]; simp [lg, sgn_one_ne]
    rw [this]; exact isOpen_ne.preimage hev
  · have : (fun Ψ : PontryaginDual (PontryaginDual (Grp H)) => yOf Ψ x) ⁻¹' {1} =
        (fun Ψ : PontryaginDual (PontryaginDual (Grp H)) => Ψ (chr (Finsupp.single x 1))) ⁻¹'
          {z | z ≠ 1} := by
      ext Ψ
      simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, yOf]
      rcases char_val dual_mul_self' Ψ (chr (Finsupp.single x 1)) with h | h
      · rw [h]; simp [lg]
      · rw [h]; simp [lg, sgn_one_ne]
    rw [this]; exact isOpen_ne.preimage hev

/-- E3: the bidual of a dense exponent-two group whose dual has only finite compact sets. -/
def bidualEquiv (hd : Dense2 H)
    (hfin : ∀ L : Set (PontryaginDual (Grp H)), IsCompact L → L.Finite) :
    Grp (Hull H) ≃ₜ* PontryaginDual (PontryaginDual (Grp H)) where
  toFun y := bidualOf hd (Multiplicative.toAdd y)
  invFun Ψ := Multiplicative.ofAdd ⟨yOf Ψ, yOf_mem hd Ψ⟩
  left_inv y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact yOf_bidualOf hd _
  right_inv Ψ := bidualOf_yOf hd Ψ
  map_mul' y y' := by
    refine PontryaginDual.ext fun χ => ?_
    show sgn (pair (coef hd χ) (val (y * y'))) =
      sgn (pair (coef hd χ) (val y)) * sgn (pair (coef hd χ) (val y'))
    rw [val_mul, pair_add_right, sgn_add]
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_compactOpen.mpr
    intro L hL U hU
    have hLf := hfin L hL
    show IsOpen {y : Grp (Hull H) | MapsTo (fun χ => bidualOf hd (Multiplicative.toAdd y) χ) L U}
    have : {y : Grp (Hull H) | MapsTo (fun χ => bidualOf hd (Multiplicative.toAdd y) χ) L U} =
        ⋂ χ ∈ L, {y : Grp (Hull H) | sgn (pair (coef hd χ) (val y)) ∈ U} := by
      ext y
      simp only [MapsTo, Set.mem_ofPred_eq, mem_iInter]
      rfl
    rw [this]
    exact hLf.isOpen_biInter (fun χ _ =>
      hU.preimage (continuous_sgn.comp ((continuous_pair _).comp continuous_val)))
  continuous_invFun := by
    apply continuous_ofAdd.comp
    exact Continuous.subtype_mk continuous_yOf _

end Grp



/-! ### Linear algebra over `F` -/

lemma pair_finset_sum {X ι : Type*} (t : Finset ι) (c : ι → X →₀ F) (y : X → F) :
    pair (∑ i ∈ t, c i) y = ∑ i ∈ t, pair (c i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, pair_add_left, ih]

lemma exists_functional {ι V : Type*} [AddCommGroup V] [Module F V] {v : ι → V}
    (hv : LinearIndependent F v) (c : ι → F) : ∃ f : V →ₗ[F] F, ∀ i, f (v i) = c i := by
  let b := Module.Basis.span hv
  let f0 := b.constr F c
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f0
  refine ⟨g, fun i => ?_⟩
  have h1 : (b i : V) = v i := congrArg Subtype.val (Module.Basis.span_apply hv i)
  have : g (b i : V) = f0 (b i) := by
    rw [← hg]; rfl
  rw [← h1, this]
  exact b.constr_basis F c i

lemma exists_functional_tail {V : Type*} [AddCommGroup V] [Module F V] {a : ℕ → V}
    (ha : LinearIndependent F a) (w : V) :
    ∃ M : ℕ, ∃ f : V →ₗ[F] F, f w = 0 ∧ ∀ m, M ≤ m → f (a m) = 1 := by
  classical
  by_cases hw : w ∈ Submodule.span F (Set.range a)
  · obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hw
    obtain ⟨f, hf⟩ := exists_functional ha (fun m => if m ∈ c.support then 0 else 1)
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
  · have hli : LinearIndependent F (fun o : Option ℕ => o.casesOn' w a) :=
      linearIndependent_option'.mpr ⟨ha, hw⟩
    obtain ⟨f, hf⟩ := exists_functional hli (fun o => o.casesOn' 0 (fun _ => 1))
    exact ⟨0, f, hf none, fun m _ => hf (some m)⟩

lemma finite_span_of_finite {V : Type*} [AddCommGroup V] [Module F V] {s : Set V}
    (hs : s.Finite) : (Submodule.span F s : Set V).Finite := by
  have : Finite s := hs.to_subtype
  have : Finite (s →₀ F) :=
    Finite.of_injective (fun f : s →₀ F => (f : s → F)) DFunLike.coe_injective
  have hr : (Submodule.span F s : Set V) =
      Set.range (Finsupp.linearCombination F ((↑) : s → V)) := by
    rw [← LinearMap.coe_range, Finsupp.range_linearCombination, Subtype.range_coe]
  rw [hr]
  exact Set.finite_range _

lemma linearIndependent_seq_of_infinite {V : Type*} [AddCommGroup V] [Module F V] {s : Set V}
    (hs : s.Infinite) : ∃ a : ℕ → V, LinearIndependent F a ∧ ∀ m, a m ∈ s := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent F s
  have hbinf : b.Infinite := by
    intro hbf
    apply hs
    have := finite_span_of_finite hbf
    rw [hspan] at this
    exact this.subset Submodule.subset_span
  let e := hbinf.natEmbedding
  refine ⟨fun m => (e m : V), ?_, fun m => hbs (e m).2⟩
  exact hli.comp e e.injective

/-- separation of a vector from a finite subspace by a finitely supported functional -/
lemma exists_sep {I : Type*} {W : Submodule F (I → F)} (hW : (W : Set (I → F)).Finite)
    {v : I → F} (hv : v ∉ W) :
    ∃ c : I →₀ F, (∀ w ∈ W, pair c w = 0) ∧ pair c v = 1 := by
  classical
  -- coordinates separating v from each element of W
  have hsep : ∀ w : I → F, w ∈ W → ∃ i, w i ≠ v i := by
    intro w hw
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hv (funext h ▸ hw)
  obtain ⟨i0, -⟩ := hsep 0 W.zero_mem
  have : Nonempty I := ⟨i0⟩
  choose! idx hidx using hsep
  let S : Finset I := hW.toFinset.image idx
  let ρ : (I → F) →ₗ[F] (S → F) := LinearMap.funLeft F F (Subtype.val : S → I)
  have hρv : ρ v ∉ W.map ρ := by
    rintro ⟨w, hw, hwv⟩
    have hi : idx w ∈ S := Finset.mem_image.mpr ⟨w, hW.mem_toFinset.mpr hw, rfl⟩
    have := congrFun hwv ⟨idx w, hi⟩
    exact hidx w hw this
  obtain ⟨g, hg, hgW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hρv inferInstance
  have hg1 : g (ρ v) = 1 := by
    rcases F_cases (g (ρ v)) with h | h
    · exact absurd h hg
    · exact h
  have key : ∀ u : I → F, pair (∑ s : S, Finsupp.single (s : I) (g (Pi.single s 1))) u =
      g (ρ u) := by
    intro u
    rw [pair_finset_sum]
    have hρu : ρ u = ∑ s : S, u s • (Pi.single s 1 : S → F) := by
      conv_lhs => rw [← Finset.univ_sum_single (ρ u)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rfl
    rw [hρu, map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [pair_single, map_smul, smul_eq_mul, mul_comm]
  refine ⟨∑ s : S, Finsupp.single (s : I) (g (Pi.single s 1)), fun w hw => ?_, ?_⟩
  · rw [key]
    have : g (ρ w) ∈ Submodule.map g (W.map ρ) := ⟨ρ w, ⟨w, hw, rfl⟩, rfl⟩
    rw [hgW] at this
    exact this
  · rw [key, hg1]


/-! ### The twisting construction -/

abbrev J (I : Type) : Type := ((I → F) →ₗ[F] F) × ℝ

def defectL {I : Type} : (I ⊕ J I → F) →ₗ[F] (J I → F) where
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

lemma defectL_apply {I : Type} (x : I ⊕ J I → F) (j : J I) :
    defectL x j = x (Sum.inr j) - j.1 (x ∘ Sum.inl) := rfl

lemma eq_add_defect {I : Type} (x : I ⊕ J I → F) (j : J I) :
    x (Sum.inr j) = j.1 (x ∘ Sum.inl) + defectL x j := by
  rw [defectL_apply]; ring

def T {I : Type} (B : Submodule F (I → F)) : Submodule F (I ⊕ J I → F) where
  carrier := {x | x ∘ Sum.inl ∈ B ∧ (Function.support (defectL x)).Countable}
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

lemma mem_T {I : Type} {B : Submodule F (I → F)} {x : I ⊕ J I → F} :
    x ∈ T B ↔ x ∘ Sum.inl ∈ B ∧ (Function.support (defectL x)).Countable := Iff.rfl

def CDense {I : Type} (B : Submodule F (I → F)) : Prop :=
  ∀ S : Set I, S.Countable → ∀ t : I → F, ∃ b ∈ B, ∀ i ∈ S, b i = t i

lemma T_cdense {I : Type} {B : Submodule F (I → F)} (hB : CDense B) : CDense (T B) := by
  classical
  intro S hS t
  obtain ⟨b, hb, hbt⟩ := hB (Sum.inl ⁻¹' S) (hS.preimage Sum.inl_injective) (t ∘ Sum.inl)
  let x : I ⊕ J I → F := Sum.elim b
    (fun j => j.1 b + (if Sum.inr j ∈ S then t (Sum.inr j) - j.1 b else 0))
  have hx1 : x ∘ Sum.inl = b := rfl
  refine ⟨x, ⟨by rw [hx1]; exact hb, ?_⟩, ?_⟩
  · apply (hS.preimage Sum.inr_injective).mono
    intro j hj
    rw [mem_support, defectL_apply, hx1] at hj
    by_contra h
    have h' : Sum.inr j ∉ S := h
    apply hj
    simp only [x, Sum.elim_inr, if_neg h', add_zero, sub_self]
  · rintro (i | j) hi
    · exact hbt i hi
    · simp only [x, Sum.elim_inr, if_pos hi]
      ring

def Idx : ℕ → Type
  | 0 => ℝ
  | n+1 => Idx n ⊕ J (Idx n)

def A : (n : ℕ) → Submodule F (Idx n → F)
  | 0 => ⊤
  | n+1 => T (A n)

lemma A_succ (n : ℕ) : A (n+1) = T (A n) := rfl

lemma A_cdense (n : ℕ) : CDense (A n) := by
  induction n with
  | zero => intro S _ t; exact ⟨t, Submodule.mem_top, fun _ _ => rfl⟩
  | succ n ih => exact T_cdense ih

abbrev Y : Type := ℝ ⊕ (Σ n, J (Idx n))
abbrev X : Type := (Σ n, Idx (n+1)) ⊕ (ℕ × Y)

def blk (n : ℕ) (x : X → F) : Idx (n+1) → F := fun i => x (Sum.inl ⟨n, i⟩)

def iC (n : ℕ) (i : Idx n) : X := Sum.inl ⟨n, Sum.inl i⟩
def jC (n : ℕ) (j : J (Idx n)) : X := Sum.inl ⟨n, Sum.inr j⟩

def Gs : Submodule F (X → F) where
  carrier := {x | ∀ n, blk n x ∈ A (n+1)}
  add_mem' hx hy n := (A (n+1)).add_mem (hx n) (hy n)
  zero_mem' n := (A (n+1)).zero_mem
  smul_mem' a _ hx n := (A (n+1)).smul_mem a (hx n)

def Hc : Submodule F (X → F) where
  carrier := {x | ∀ n, blk n x ∘ Sum.inl ∈ A n}
  add_mem' hx hy n := (A n).add_mem (hx n) (hy n)
  zero_mem' n := (A n).zero_mem
  smul_mem' a _ hx n := (A n).smul_mem a (hx n)

lemma Gs_cdense : CDense Gs := by
  classical
  intro S hS t
  have hSn : ∀ n, ({i : Idx (n+1) | Sum.inl ⟨n, i⟩ ∈ S} : Set _).Countable := fun n =>
    hS.preimage (Sum.inl_injective.comp sigma_mk_injective)
  choose b hb hbt using fun n => A_cdense (n+1) _ (hSn n) (fun i => t (Sum.inl ⟨n, i⟩))
  let g : X → F := Sum.elim (fun p => b p.1 p.2) (fun p => t (Sum.inr p))
  refine ⟨g, fun n => hb n, ?_⟩
  rintro (⟨n, i⟩ | p) hx
  · exact hbt n i hx
  · rfl

lemma dense2_of_cdense {H : Submodule F (X → F)} (h : CDense H) : Dense2 H := by
  classical
  intro S s
  obtain ⟨g, hg, hgt⟩ := h (S : Set X) S.countable_toSet (fun t => if t = s then 1 else 0)
  refine ⟨g, hg, fun t ht => ?_⟩
  rw [hgt t ht]
  split_ifs <;> rfl

lemma Gs_dense2 : Dense2 Gs := dense2_of_cdense Gs_cdense

/-- lifting a family of I-part vectors to an element with zero defect -/
def lift (a : ∀ n, Idx n → F) : X → F
  | Sum.inl ⟨n, i⟩ => Sum.elim (a n) (fun j => j.1 (a n)) i
  | Sum.inr _ => 0

lemma blk_lift (a : ∀ n, Idx n → F) (n : ℕ) :
    blk n (lift a) = Sum.elim (a n) (fun j => j.1 (a n)) := rfl

lemma lift_mem {a : ∀ n, Idx n → F} (ha : ∀ n, a n ∈ A n) : lift a ∈ Gs := by
  intro n
  show (Sum.elim (a n) (fun j => j.1 (a n)) : Idx n ⊕ J (Idx n) → F) ∈ T (A n)
  refine ⟨ha n, ?_⟩
  have : defectL (Sum.elim (a n) (fun j => j.1 (a n)) : Idx n ⊕ J (Idx n) → F) = 0 := by
    funext j
    rw [defectL_apply]
    simp
  rw [this, support_zero]
  exact countable_empty

/-! ### G2: compact subsets of `Gs` have finite block projections -/

/-- the I-part of block `n` -/
def ipart (n : ℕ) (x : X → F) : Idx n → F := blk n x ∘ Sum.inl

lemma val_mem_Gs (k : Grp Gs) : val k ∈ Gs := (Multiplicative.toAdd k).2

lemma ipart_mem (k : Grp Gs) (n : ℕ) : ipart n (val k) ∈ A n := (val_mem_Gs k n).1

lemma defect_countable (k : Grp Gs) (n : ℕ) :
    (Function.support (defectL (blk n (val k)))).Countable := (val_mem_Gs k n).2

lemma val_jC (x : X → F) (n : ℕ) (j : J (Idx n)) :
    x (jC n j) = j.1 (ipart n x) + defectL (blk n x) j :=
  eq_add_defect (blk n x) j

lemma G2 (K : Set (Grp Gs)) (hK : IsCompact K) (n : ℕ) :
    ((fun k : Grp Gs => ipart n (val k)) '' K).Finite := by
  classical
  by_contra hinf
  obtain ⟨a, hli, haK⟩ := linearIndependent_seq_of_infinite hinf
  choose k hkK hka using haK
  have : (Filter.map k cofinite).NeBot := Filter.map_neBot
  obtain ⟨ks, hksK, hcl⟩ := hK.exists_clusterPt (f := Filter.map k cofinite)
    (le_principal_iff.mpr (mem_map.mpr (Filter.Eventually.of_forall hkK)))
  obtain ⟨M, f, hf0, hf1⟩ := exists_functional_tail hli (ipart n (val ks))
  let D : Set (J (Idx n)) := (⋃ m, Function.support (defectL (blk n (val (k m))))) ∪
    Function.support (defectL (blk n (val ks)))
  have hD : D.Countable :=
    (countable_iUnion fun m => defect_countable (k m) n).union (defect_countable ks n)
  have hDu : ((Prod.mk f) ⁻¹' D).Countable := hD.preimage (Prod.mk_right_injective f)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u ∉ (Prod.mk f) ⁻¹' D := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply Cardinal.not_countable_real
    exact hDu.mono (fun u _ => h u)
  have hu1 : ∀ m, defectL (blk n (val (k m))) (f, u) = 0 := by
    intro m
    by_contra h
    exact hu (Or.inl (mem_iUnion.mpr ⟨m, h⟩))
  have hu2 : defectL (blk n (val ks)) (f, u) = 0 := by
    by_contra h
    exact hu (Or.inr h)
  let j0 : J (Idx n) := (f, u)
  let O : Set (Grp Gs) := {g | val g (jC n j0) = 0}
  have hO : IsOpen O :=
    (isOpen_discrete ({0} : Set F)).preimage ((continuous_apply _).comp continuous_val)
  have hksO : ks ∈ O := by
    show val ks (jC n j0) = 0
    rw [val_jC (val ks) n j0, hu2]
    show f (ipart n (val ks)) + 0 = 0
    rw [hf0, add_zero]
  have hfreq := (mapClusterPt_iff_frequently.mp hcl) O (hO.mem_nhds hksO)
  rw [Filter.frequently_cofinite_iff_infinite] at hfreq
  apply hfreq
  apply (Set.finite_lt_nat M).subset
  intro m hm
  simp only [Set.mem_ofPred_eq] at hm ⊢
  by_contra hmM
  have hmM' : M ≤ m := not_lt.mp hmM
  have : val (k m) (jC n j0) = 1 := by
    rw [val_jC (val (k m)) n j0, hu1 m]
    show f (ipart n (val (k m))) + 0 = 1
    rw [add_zero]
    have hkm : ipart n (val (k m)) = a m := hka m
    rw [hkm]
    exact hf1 m hmM'
  change val (k m) (jC n j0) = 0 at hm
  rw [this] at hm
  exact absurd hm (by decide)



/-! ### Special compact subsets of `Gs` -/

lemma iC_ne_jC (m n : ℕ) (i : Idx m) (j : J (Idx n)) : iC m i ≠ jC n j := by
  intro h
  have h1 : (⟨m, Sum.inl i⟩ : Σ k, Idx (k+1)) = ⟨n, Sum.inr j⟩ := Sum.inl_injective h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  have h3 : (Sum.inl i : Idx m ⊕ J (Idx m)) = Sum.inr j := eq_of_heq h2
  cases h3

lemma jC_inj' {p q : Σ n, J (Idx n)} (h : jC p.1 p.2 = jC q.1 q.2) : p = q := by
  obtain ⟨n, a⟩ := p
  obtain ⟨m, b⟩ := q
  have h1 : (⟨n, Sum.inr a⟩ : Σ k, Idx (k+1)) = ⟨m, Sum.inr b⟩ := Sum.inl_injective h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  have h3 : (Sum.inr a : Idx n ⊕ J (Idx n)) = Sum.inr b := eq_of_heq h2
  cases h3
  rfl

lemma jC_injective (n : ℕ) : Injective (jC n) := by
  intro a b h
  have := jC_inj' (p := ⟨n, a⟩) (q := ⟨n, b⟩) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp this).2

/-- the defect at block `m`, written without dependent coercions -/
def dft (m : ℕ) (x : X → F) (j : J (Idx m)) : F := x (jC m j) - j.1 (ipart m x)

lemma mem_Gs_iff {x : X → F} :
    x ∈ Gs ↔ ∀ m, ipart m x ∈ A m ∧ (Function.support (dft m x)).Countable := Iff.rfl

lemma ipart_apply (n : ℕ) (x : X → F) (i : Idx n) : ipart n x i = x (iC n i) := rfl

lemma mem_Gs_of_iC_zero {x : X → F} (h1 : ∀ m i, x (iC m i) = 0)
    (h2 : (Function.support x).Countable) : x ∈ Gs := by
  rw [mem_Gs_iff]
  intro m
  have hip : ipart m x = 0 := funext fun i => h1 m i
  refine ⟨by rw [hip]; exact (A m).zero_mem, ?_⟩
  apply (h2.preimage (jC_injective m)).mono
  intro j hj
  rw [mem_support, dft, hip, map_zero, sub_zero] at hj
  exact hj

lemma mem_Gs_of_inr (t : ℕ × Y → F) : (Sum.elim 0 t : X → F) ∈ Gs := by
  intro m
  have : blk m (Sum.elim 0 t : X → F) = 0 := rfl
  rw [this]
  exact (A (m+1)).zero_mem

open scoped Classical in
def fanPt (p : Σ n, J (Idx n)) : Grp Gs :=
  Multiplicative.ofAdd ⟨Pi.single (jC p.1 p.2) 1, by
    classical
    apply mem_Gs_of_iC_zero
    · intro m i
      exact Pi.single_eq_of_ne (iC_ne_jC m p.1 i p.2) _
    · apply (Set.countable_singleton (jC p.1 p.2)).mono
      intro x hx
      by_contra h
      exact hx (Pi.single_eq_of_ne h _)⟩

open scoped Classical in
lemma val_fanPt (p : Σ n, J (Idx n)) : val (fanPt p) = Pi.single (jC p.1 p.2) 1 := rfl

def zPt (t : ℕ × Y → F) : Grp Gs :=
  Multiplicative.ofAdd ⟨Sum.elim (0 : (Σ n, Idx (n+1)) → F) t, mem_Gs_of_inr t⟩

lemma val_zPt (t : ℕ × Y → F) : val (zPt t) = Sum.elim (0 : (Σ n, Idx (n+1)) → F) t := rfl

lemma continuous_zPt : Continuous zPt := by
  apply continuous_ofAdd.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro (p | p)
  · exact continuous_const
  · exact continuous_apply p

open scoped Classical in
lemma tendsto_fanPt : Tendsto fanPt cofinite (𝓝 1) := by
  have h1 : (1 : Grp Gs) = Multiplicative.ofAdd (0 : Gs) := rfl
  rw [h1]
  apply (continuous_ofAdd.tendsto _).comp
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_const_nhds.congr'
  -- all but at most one index give value 0 at x
  have : {p : Σ n, J (Idx n) | (Pi.single (jC p.1 p.2) (1 : F) : X → F) x ≠ 0}.Subsingleton := by
    intro p hp q hq
    simp only [Set.mem_ofPred_eq] at hp hq
    have hp' : jC p.1 p.2 = x := by
      by_contra h; exact hp (Pi.single_eq_of_ne (Ne.symm h) _)
    have hq' : jC q.1 q.2 = x := by
      by_contra h; exact hq (Pi.single_eq_of_ne (Ne.symm h) _)
    rw [← hq'] at hp'
    exact jC_inj' hp'
  filter_upwards [this.finite.compl_mem_cofinite] with p hp
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp
  exact hp.symm

/-- the compact set used to kill all non-`I` coordinates -/
def K0 : Set (Grp Gs) := insert 1 (range fanPt) ∪ range zPt

lemma isCompact_K0 : IsCompact K0 :=
  tendsto_fanPt.isCompact_insert_range_of_cofinite.union (isCompact_range continuous_zPt)

def IsI (x : X) : Prop := ∃ n i, x = iC n i

open scoped Classical in
lemma pair_ite (c : X →₀ F) (x : X) : pair c (fun z => if z = x then 1 else 0) = c x := by
  unfold pair
  rw [Finsupp.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · intro _; simp

open scoped Classical in
lemma exists_K0_single (x : X) (hx : ¬ IsI x) :
    ∃ k ∈ K0, val k = fun z => if z = x then 1 else 0 := by
  rcases x with ⟨n, i | j⟩ | p
  · exact absurd ⟨n, i, rfl⟩ hx
  · refine ⟨fanPt ⟨n, j⟩, Or.inl (Or.inr ⟨_, rfl⟩), ?_⟩
    rw [val_fanPt]
    funext z
    exact Pi.single_apply _ _ _
  · refine ⟨zPt (fun q => if q = p then 1 else 0), Or.inr ⟨_, rfl⟩, ?_⟩
    rw [val_zPt]
    funext z
    rcases z with z | z
    · simp
    · simp only [Sum.elim_inr]
      by_cases h : z = p
      · subst h; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h]; exact (if_neg (fun h' => h (Sum.inr_injective h'))).symm

open scoped Classical in
lemma coef_vanish {c : X →₀ F} (hc : ∀ k ∈ K0, pair c (val k) = 0) (x : X) (hx : ¬ IsI x) :
    c x = 0 := by
  obtain ⟨k, hk, hkx⟩ := exists_K0_single x hx
  have := hc k hk
  rwa [hkx, pair_ite] at this

/-! ### G4: the hull of `Gs` -/

lemma pair_mapDomain {I : Type*} (e : I → X) (c : I →₀ F) (v : X → F) :
    pair (Finsupp.mapDomain e c) v = pair c (v ∘ e) := by
  unfold pair
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rfl

lemma pair_finset_sum_right {ι : Type*} (t : Finset ι) (c : X →₀ F) (v : ι → X → F) :
    pair c (∑ i ∈ t, v i) = ∑ i ∈ t, pair c (v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, pair_add_right, ih]

lemma Hull_le_Hc : Hull Gs ≤ Hc := by
  rintro y ⟨K, hK, hKy⟩ n
  show ipart n y ∈ A n
  set B := (fun k : Grp Gs => ipart n (val k)) '' K with hB_def
  have hB : B.Finite := G2 K hK n
  have hWfin : ((Submodule.span F B : Submodule F (Idx n → F)) : Set (Idx n → F)).Finite :=
    finite_span_of_finite hB
  have hWA : Submodule.span F B ≤ A n :=
    Submodule.span_le.mpr (by rintro _ ⟨k, _, rfl⟩; exact ipart_mem k n)
  by_contra hy
  have hyW : ipart n y ∉ Submodule.span F B := fun h => hy (hWA h)
  obtain ⟨c, hcW, hcy⟩ := exists_sep hWfin hyW
  have hpair : ∀ v : X → F, pair (Finsupp.mapDomain (iC n) c) v = pair c (ipart n v) :=
    fun v => pair_mapDomain (iC n) c v
  have := hKy (Finsupp.mapDomain (iC n) c) (fun k hk => by
    rw [hpair]; exact hcW _ (Submodule.subset_span ⟨k, hk, rfl⟩))
  rw [hpair, hcy] at this
  exact one_ne_zero this

/-- block index of a coordinate -/
def bidx : X → ℕ
  | Sum.inl ⟨m, _⟩ => m
  | Sum.inr _ => 0

lemma Hc_le_Hull : Hc ≤ Hull Gs := by
  classical
  intro y hy
  let kv : ℕ → X → F := fun n => lift (fun m => if m = n then ipart m y else 0)
  have hkv : ∀ n, kv n ∈ Gs := fun n => lift_mem (fun m => by
    by_cases h : m = n
    · rw [if_pos h]; exact hy m
    · rw [if_neg h]; exact (A m).zero_mem)
  have hkv_iC : ∀ n m i, kv n (iC m i) = if m = n then y (iC m i) else 0 := by
    intro n m i
    show (if m = n then ipart m y else 0) i = if m = n then y (iC m i) else 0
    split_ifs <;> rfl
  let k : ℕ → Grp Gs := fun n => Multiplicative.ofAdd ⟨kv n, hkv n⟩
  have hk : Tendsto k atTop (𝓝 1) := by
    have h1 : (1 : Grp Gs) = Multiplicative.ofAdd (0 : Gs) := rfl
    rw [h1]
    apply (continuous_ofAdd.tendsto _).comp
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (bidx x)] with n hn
    rcases x with ⟨m, i | j⟩ | p
    · have hmn : m ≠ n := by simp only [bidx] at hn; omega
      show (0 : X → F) (iC m i) = kv n (iC m i)
      rw [hkv_iC, if_neg hmn]; rfl
    · have hmn : m ≠ n := by simp only [bidx] at hn; omega
      show (0 : X → F) (jC m j) = j.1 (if m = n then ipart m y else 0)
      rw [if_neg hmn, map_zero]; rfl
    · rfl
  refine ⟨insert 1 (range k) ∪ K0, hk.isCompact_insert_range.union isCompact_K0, fun c hc => ?_⟩
  have hc0 : ∀ x, ¬ IsI x → c x = 0 := coef_vanish (fun k hk => hc k (Or.inr hk))
  let N : Finset ℕ := c.support.image bidx
  have hcy : pair c y = pair c (∑ n ∈ N, kv n) := by
    apply pair_congr
    intro x hx
    rcases x with ⟨m, i | j⟩ | p
    · show y (iC m i) = (∑ n ∈ N, kv n) (iC m i)
      rw [Finset.sum_apply]
      simp_rw [hkv_iC]
      rw [Finset.sum_ite_eq N m (fun _ => y (iC m i)), if_pos]
      exact Finset.mem_image.mpr ⟨_, hx, rfl⟩
    · exfalso
      refine (Finsupp.mem_support_iff.mp hx) (hc0 _ ?_)
      rintro ⟨n', i', h⟩
      exact iC_ne_jC n' m i' j h.symm
    · exfalso
      refine (Finsupp.mem_support_iff.mp hx) (hc0 _ ?_)
      rintro ⟨n', i', h⟩
      simp [iC] at h
  rw [hcy, pair_finset_sum_right]
  apply Finset.sum_eq_zero
  intro n _
  exact hc (k n) (Or.inl (Or.inr ⟨n, rfl⟩))

lemma Hull_eq : Hull Gs = Hc := le_antisymm Hull_le_Hc Hc_le_Hull



/-! ### G5: compact subsets of the dual of `Gs` are finite -/

lemma coef_injective : Injective (coef Gs_dense2) := by
  intro χ ψ h
  rw [← chr_coef Gs_dense2 χ, ← chr_coef Gs_dense2 ψ, h]

lemma pair_functional (f : (X →₀ F) →ₗ[F] F) (c : X →₀ F) :
    pair c (fun x => f (Finsupp.single x 1)) = f c := by
  unfold pair
  conv_rhs => rw [← Finsupp.sum_single c]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr (fun x _ => ?_)
  rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- the cell of `χ₀`: characters agreeing with `χ₀` on `K0` -/
def cell (χ₀ : PontryaginDual (Grp Gs)) : Set (PontryaginDual (Grp Gs)) :=
  {χ | ∀ k ∈ K0, χ k = χ₀ k}

lemma isOpen_cell (χ₀ : PontryaginDual (Grp Gs)) : IsOpen (cell χ₀) :=
  dual_isOpen_eqOn grp_mul_self isCompact_K0 χ₀

lemma isClosed_cell (χ₀ : PontryaginDual (Grp Gs)) : IsClosed (cell χ₀) := by
  have : cell χ₀ = ⋂ k ∈ K0, {χ : PontryaginDual (Grp Gs) | χ k = χ₀ k} := by
    ext χ; simp [cell]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_eq (continuous_eval_const k) continuous_const

open scoped Classical in
lemma coef_cell {χ₀ χ : PontryaginDual (Grp Gs)} (hχ : χ ∈ cell χ₀) (x : X) (hx : ¬ IsI x) :
    coef Gs_dense2 χ x = coef Gs_dense2 χ₀ x := by
  obtain ⟨k, hk, hkx⟩ := exists_K0_single x hx
  have h := hχ k hk
  rw [char_eq Gs_dense2 χ k, char_eq Gs_dense2 χ₀ k, hkx, pair_ite, pair_ite] at h
  exact sgn_injective h

lemma iC_injective (n : ℕ) : Injective (iC n) := by
  intro a b h
  have h1 : (⟨n, Sum.inl a⟩ : Σ k, Idx (k+1)) = ⟨n, Sum.inl b⟩ := Sum.inl_injective h
  have h2 : (Sum.inl a : Idx n ⊕ J (Idx n)) = Sum.inl b := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  exact Sum.inl_injective h2

lemma cell_finite (L : Set (PontryaginDual (Grp Gs))) (hL : IsCompact L)
    (χ₀ : PontryaginDual (Grp Gs)) : (L ∩ cell χ₀).Finite := by
  classical
  by_contra hinf
  set d : PontryaginDual (Grp Gs) → X →₀ F := fun χ => coef Gs_dense2 χ - coef Gs_dense2 χ₀
    with hd_def
  have hdinj : Injective d := by
    intro χ ψ h
    apply coef_injective
    simpa [d] using h
  have himg : (d '' (L ∩ cell χ₀)).Infinite := (Set.infinite_image_iff hdinj.injOn).mpr hinf
  obtain ⟨a, hli, ha⟩ := linearIndependent_seq_of_infinite himg
  choose χm hχm hχma using ha
  have hLc : IsCompact (L ∩ cell χ₀) := hL.inter_right (isClosed_cell χ₀)
  have : (Filter.map χm cofinite).NeBot := Filter.map_neBot
  obtain ⟨χs, hχs, hcl⟩ := hLc.exists_clusterPt (f := Filter.map χm cofinite)
    (le_principal_iff.mpr (mem_map.mpr (Filter.Eventually.of_forall hχm)))
  obtain ⟨M, f, hf0, hf1⟩ := exists_functional_tail hli (d χs)
  set p' : X → F := fun x => f (Finsupp.single x 1) with hp'
  -- vanishing at non-I coordinates
  have hdI : ∀ χ ∈ cell χ₀, ∀ x, ¬ IsI x → d χ x = 0 := by
    intro χ hχ x hx
    simp only [d, Finsupp.coe_sub, Pi.sub_apply, coef_cell hχ x hx, sub_self]
  -- the countable set of relevant coordinates
  set S : Set X := (⋃ m, ((a m).support : Set X)) ∪ ((d χs).support : Set X) with hS_def
  have hS : S.Countable :=
    (countable_iUnion fun m => (a m).support.countable_toSet).union
      (d χs).support.countable_toSet
  choose b hb hbt using fun n => A_cdense n (iC n ⁻¹' S) (hS.preimage (iC_injective n))
    (fun i => p' (iC n i))
  set gv : X → F := lift b with hgv
  have hgvG : gv ∈ Gs := lift_mem hb
  have hgv_pair : ∀ c : X →₀ F, (c.support : Set X) ⊆ S → (∀ x, ¬ IsI x → c x = 0) →
      pair c gv = pair c p' := by
    intro c hcS hcI
    apply pair_congr
    intro x hx
    by_cases hxI : IsI x
    · obtain ⟨n, i, rfl⟩ := hxI
      exact hbt n i (hcS hx)
    · exact absurd (hcI x hxI) (Finsupp.mem_support_iff.mp hx)
  have ham : ∀ m, a m = d (χm m) := fun m => (hχma m).symm
  have h1 : ∀ m, M ≤ m → pair (a m) gv = 1 := by
    intro m hm
    rw [hgv_pair (a m) (fun x hx => Or.inl (mem_iUnion.mpr ⟨m, hx⟩)),
      hp', pair_functional, hf1 m hm]
    intro x hx
    rw [ham m]
    exact hdI _ (hχm m).2 x hx
  have h0 : pair (d χs) gv = 0 := by
    rw [hgv_pair (d χs) (fun x hx => Or.inr hx) (hdI χs hχs.2), hp', pair_functional, hf0]
  set g : Grp Gs := Multiplicative.ofAdd ⟨gv, hgvG⟩ with hg
  have hcoef : ∀ χ, coef Gs_dense2 χ = coef Gs_dense2 χ₀ + d χ := by
    intro χ; simp [d]
  have hval : val g = gv := rfl
  let O : Set (PontryaginDual (Grp Gs)) := {χ | ∀ k ∈ ({g} : Set (Grp Gs)), χ k = χs k}
  have hO : IsOpen O := dual_isOpen_eqOn grp_mul_self isCompact_singleton χs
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
  rw [char_eq Gs_dense2 (χm m) g, char_eq Gs_dense2 χs g, hcoef (χm m), hcoef χs, hval,
    pair_add_left, pair_add_left, ← ham m, h1 m hmM', h0, sgn_add, sgn_add, sgn_zero,
    mul_one] at heq
  have : sgn 1 = 1 := by
    have := congrArg (fun z => (sgn (pair (coef Gs_dense2 χ₀) gv))⁻¹ * z) heq
    simpa using this
  exact sgn_one_ne this

lemma G5 (L : Set (PontryaginDual (Grp Gs))) (hL : IsCompact L) : L.Finite := by
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun χ₀ : L => cell χ₀)
    (fun χ₀ => isOpen_cell χ₀) (fun χ hχ => mem_iUnion.mpr ⟨⟨χ, hχ⟩, fun _ _ => rfl⟩)
  have : L = ⋃ i ∈ t, (L ∩ cell i) := by
    apply Subset.antisymm
    · intro χ hχ
      obtain ⟨i, hi, hχi⟩ := mem_iUnion₂.mp (ht hχ)
      exact mem_iUnion₂.mpr ⟨i, hi, hχ, hχi⟩
    · exact iUnion₂_subset fun i _ => inter_subset_left
  rw [this]
  exact t.finite_toSet.biUnion fun i _ => cell_finite L hL i



/-! ### G6: the shift isomorphism `Hc ≅ Gs` -/

def σ : X → X
  | Sum.inl ⟨n, i⟩ => Sum.inl ⟨n+1, Sum.inl i⟩
  | Sum.inr (0, Sum.inl u) => Sum.inl ⟨0, Sum.inl u⟩
  | Sum.inr (0, Sum.inr ⟨n, j⟩) => Sum.inl ⟨n, Sum.inr j⟩
  | Sum.inr (k+1, y) => Sum.inr (k, y)

def τ : X → X
  | Sum.inl ⟨0, Sum.inl u⟩ => Sum.inr (0, Sum.inl u)
  | Sum.inl ⟨n+1, Sum.inl i⟩ => Sum.inl ⟨n, i⟩
  | Sum.inl ⟨n, Sum.inr j⟩ => Sum.inr (0, Sum.inr ⟨n, j⟩)
  | Sum.inr (k, y) => Sum.inr (k+1, y)

lemma στ (x : X) : σ (τ x) = x := by
  rcases x with ⟨n, i | j⟩ | ⟨k, y⟩
  · cases n <;> rfl
  · cases n <;> rfl
  · rfl

lemma τσ (x : X) : τ (σ x) = x := by
  rcases x with ⟨n, i⟩ | ⟨k, y | ⟨n, j⟩⟩
  · rfl
  · cases k <;> rfl
  · cases k
    · cases n <;> rfl
    · rfl

lemma comp_σ_mem {y : X → F} (hy : y ∈ Hc) : y ∘ σ ∈ Gs := fun n => hy (n+1)

lemma comp_τ_mem {x : X → F} (hx : x ∈ Gs) : x ∘ τ ∈ Hc := by
  intro n
  cases n with
  | zero => exact Submodule.mem_top
  | succ m => exact hx m

lemma continuous_comp_perm (π : X → X) : Continuous (fun y : X → F => y ∘ π) :=
  continuous_pi fun z => continuous_apply (π z)

def shiftEquiv : Grp Hc ≃ₜ* Grp Gs where
  toFun y := Multiplicative.ofAdd ⟨val y ∘ σ, comp_σ_mem (Multiplicative.toAdd y).2⟩
  invFun x := Multiplicative.ofAdd ⟨val x ∘ τ, comp_τ_mem (Multiplicative.toAdd x).2⟩
  left_inv y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext z
    show val y (σ (τ z)) = val y z
    rw [στ]
  right_inv x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext z
    show val x (τ (σ z)) = val x z
    rw [τσ]
  map_mul' y y' := rfl
  continuous_toFun := continuous_ofAdd.comp
    (((continuous_comp_perm σ).comp continuous_val).subtype_mk _)
  continuous_invFun := continuous_ofAdd.comp
    (((continuous_comp_perm τ).comp continuous_val).subtype_mk _)

def grpCongr {H₁ H₂ : Submodule F (X → F)} (h : H₁ = H₂) : Grp H₁ ≃ₜ* Grp H₂ := by
  subst h; exact ContinuousMulEquiv.refl _

/-- the main isomorphism `Gs ≅ Gs^^` -/
def mainEquiv : Grp Gs ≃ₜ* PontryaginDual (PontryaginDual (Grp Gs)) :=
  (shiftEquiv.symm.trans (grpCongr Hull_eq.symm)).trans (bidualEquiv Gs_dense2 G5)

/-! ### G7: the canonical evaluation is not surjective -/

open scoped Classical in
def ystar : X → F := fun z => if z ∈ range (jC 0) then 1 else 0

lemma ystar_mem_Hc : ystar ∈ Hc := by
  classical
  intro n
  have : blk n ystar ∘ Sum.inl = 0 := by
    funext i
    show ystar (iC n i) = 0
    simp only [ystar]
    rw [if_neg]
    rintro ⟨j, hj⟩
    exact iC_ne_jC n 0 i j hj.symm
  rw [this]
  exact (A n).zero_mem

lemma ystar_not_mem_Gs : ystar ∉ Gs := by
  classical
  intro h
  have h0 := ((mem_Gs_iff.mp h) 0).2
  have hall : Function.support (dft 0 ystar) = univ := by
    apply eq_univ_of_forall
    intro j
    rw [mem_support, dft]
    have h1 : ystar (jC 0 j) = 1 := by simp only [ystar]; rw [if_pos ⟨j, rfl⟩]
    have h2 : ipart 0 ystar = 0 := by
      funext i
      show ystar (iC 0 i) = 0
      simp only [ystar]
      rw [if_neg]
      rintro ⟨j', hj'⟩
      exact iC_ne_jC 0 0 i j' hj'.symm
    rw [h1, h2, map_zero, sub_zero]
    exact one_ne_zero
  rw [hall] at h0
  apply Cardinal.not_countable_real
  have : ((fun u : ℝ => ((0 : (Idx 0 → F) →ₗ[F] F), u) : ℝ → J (Idx 0)) ⁻¹' univ).Countable :=
    h0.preimage (fun a b hab => (Prod.mk.inj hab).2)
  simpa using this

theorem main_statement :
    ∃ (G : Type) (group : CommGroup G) (topology : TopologicalSpace G),
      letI : CommGroup G := group
      letI : TopologicalSpace G := topology
      IsTopologicalGroup G ∧ T2Space G ∧
        Nonempty (ContinuousMulEquiv G (PontryaginDual (PontryaginDual G))) ∧
        ¬ ∃ e : ContinuousMulEquiv G (PontryaginDual (PontryaginDual G)),
          ∀ (x : G) (χ : PontryaginDual G), e x χ = χ x := by
  refine ⟨Grp Gs, inferInstance, inferInstance, inferInstance, inferInstanceAs (T2Space Gs),
    ⟨mainEquiv⟩, ?_⟩
  rintro ⟨e, he⟩
  have hy : ystar ∈ Hull Gs := Hull_eq ▸ ystar_mem_Hc
  set Ψ := bidualOf Gs_dense2 ⟨ystar, hy⟩ with hΨ
  obtain ⟨x, hx⟩ := e.surjective Ψ
  apply ystar_not_mem_Gs
  have : val x = ystar := by
    funext z
    have h1 := he x (chr (Finsupp.single z 1))
    rw [hx, bidualOf_apply, coef_chr, chr_apply, pair_single, pair_single, one_mul,
      one_mul] at h1
    exact (sgn_injective h1).symm
  rw [← this]
  exact val_mem_Gs x


end MO45714

theorem OMA.solution : type_of% @OMA.S_mo_45714.main := MO45714.main_statement
