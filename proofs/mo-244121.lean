import OMAStatements.S_mo_244121

/-!
# Disproof of MO 244121 (Banach spaces complemented in their ultrapowers)

We refute `OMA.S_mo_244121.main` in arbitrary universes `u, v` using the real Banach space
`X = ℓ_∞^c(Γ)` of countably supported bounded real-valued functions on an uncountable set
`Γ = ULift.{u} ℝ`.

1. **Complemented in a countably incomplete ultrapower**: Taking `I = ULift.{v} ℕ` and any
   non-principal ultrafilter `U` extending `Filter.atTop` (countably incomplete via
   `s n = {i | n ≤ i.down}`), the coordinatewise ultralimit `(P f)(γ) = lim_{i → U} (f i)(γ)`
   maps `ℓ_∞(I, X)` boundedly into `X` (its support lies in the countable union
   `⋃ i, supp(f i)`), fixes constant families, and vanishes on families with `‖f i‖ →_U 0`.
2. **Embedding `ℓ_∞(Γ)` into `X**` extending `J : X ↪ X**`**: Via Jordan decomposition
   `μ = μ⁺ - μ⁻` on `X*` and the countable-support supremum
   `Φ(g, ν) = sSup {ν(g · 1_A) | A.Countable}`, we obtain a bounded linear map
   `T : ℓ_∞(Γ) → X**` with `T(x) = J(x)` for all `x ∈ X`. Thus any bounded projection
   `Q : X** → X` induces a bounded linear projection `S = Q ∘ T : ℓ_∞(Γ) → ℓ_∞^c(Γ)`.
3. **Pełczyński–Sudakov (1962) non-complementation**: By finite induction on `k : ℕ`, for every
   uncountable `V ⊆ Γ` there is an uncountable `T_k ⊆ V` whose points `γ` each admit `k`
   pairwise disjoint subsets `E_j ⊆ V` with `(S(1_{E_j}))(γ) = 1`. At `k = ⌊‖S‖⌋₊ + 1`, the
   indicator `g = ∑_j 1_{E_j}` satisfies `‖g‖ ≤ 1` yet `(S g)(γ) = k > ‖S‖`, contradiction.
-/

namespace MO244121

open scoped Topology ENNReal
open Filter Set

universe u v

/-! ### Section 1: `ℓ_∞(Γ)` and its closed subspace `ℓ_∞^c(Γ)` -/

/-- Bounded real-valued functions on `Γ` as `lp (fun _ : Γ => ℝ) ⊤`. -/
abbrev LInf (Γ : Type u) := lp (fun _ : Γ => ℝ) ⊤

lemma abs_apply_le_norm {Γ : Type u} (f : LInf Γ) (γ : Γ) : |f γ| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) f γ

/-- Construct an element of `LInf Γ` from a bounded function. -/
noncomputable def mkLInf {Γ : Type u} (f : Γ → ℝ) (C : ℝ) (hf : ∀ γ, |f γ| ≤ C) : LInf Γ :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨γ, rfl⟩; simpa [Real.norm_eq_abs] using hf γ⟩⟩

@[simp] lemma mkLInf_apply {Γ : Type u} (f : Γ → ℝ) (C : ℝ) (hf : ∀ γ, |f γ| ≤ C) (γ : Γ) :
    mkLInf f C hf γ = f γ := rfl

lemma norm_mkLInf_le {Γ : Type u} (f : Γ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ γ, |f γ| ≤ C) :
    ‖mkLInf f C hf‖ ≤ C :=
  lp.norm_le_of_forall_le hC fun γ => by simpa [Real.norm_eq_abs] using hf γ

lemma lInf_sum_apply {Γ : Type u} {ι : Type*} (s : Finset ι) (f : ι → LInf Γ) (γ : Γ) :
    (∑ i ∈ s, f i) γ = ∑ i ∈ s, f i γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

/-- Indicator function of a subset `A ⊆ Γ` inside `LInf Γ`. -/
noncomputable def indLInf {Γ : Type u} (A : Set Γ) : LInf Γ :=
  mkLInf (A.indicator (fun _ => (1 : ℝ))) 1 fun γ => by
    by_cases h : γ ∈ A <;> simp [Set.indicator, h]

@[simp] lemma indLInf_apply {Γ : Type u} (A : Set Γ) (γ : Γ) :
    indLInf A γ = A.indicator (fun _ => (1 : ℝ)) γ := rfl

/-- Pointwise nonnegativity in `LInf Γ`. -/
def IsNonneg {Γ : Type u} (f : LInf Γ) : Prop := ∀ γ, 0 ≤ f γ

lemma isNonneg_zero {Γ : Type u} : IsNonneg (0 : LInf Γ) := fun _ => by simp

lemma isNonneg_add {Γ : Type u} {f g : LInf Γ} (hf : IsNonneg f) (hg : IsNonneg g) :
    IsNonneg (f + g) := fun γ => by
  simpa [lp.coeFn_add] using add_nonneg (hf γ) (hg γ)

lemma isNonneg_smul {Γ : Type u} {c : ℝ} {f : LInf Γ} (hc : 0 ≤ c) (hf : IsNonneg f) :
    IsNonneg (c • f) := fun γ => by
  simpa [lp.coeFn_smul] using mul_nonneg hc (hf γ)

/-- Positive part `max (f γ) 0` in `LInf Γ`. -/
noncomputable def posPart {Γ : Type u} (f : LInf Γ) : LInf Γ :=
  mkLInf (fun γ => max (f γ) 0) ‖f‖ fun γ => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (le_abs_self _) (abs_apply_le_norm f γ)) (norm_nonneg f)

/-- Negative part `max (-f γ) 0` in `LInf Γ`. -/
noncomputable def negPart {Γ : Type u} (f : LInf Γ) : LInf Γ :=
  mkLInf (fun γ => max (-f γ) 0) ‖f‖ fun γ => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (neg_le_abs _) (abs_apply_le_norm f γ)) (norm_nonneg f)

lemma posPart_isNonneg {Γ : Type u} (f : LInf Γ) : IsNonneg (posPart f) :=
  fun _ => le_max_right _ _

lemma negPart_isNonneg {Γ : Type u} (f : LInf Γ) : IsNonneg (negPart f) :=
  fun _ => le_max_right _ _

lemma norm_posPart_le {Γ : Type u} (f : LInf Γ) : ‖posPart f‖ ≤ ‖f‖ :=
  norm_mkLInf_le _ ‖f‖ (norm_nonneg f) _

lemma norm_negPart_le {Γ : Type u} (f : LInf Γ) : ‖negPart f‖ ≤ ‖f‖ :=
  norm_mkLInf_le _ ‖f‖ (norm_nonneg f) _

lemma eq_posPart_sub_negPart {Γ : Type u} (f : LInf Γ) : f = posPart f - negPart f := by
  ext γ
  simp only [lp.coeFn_sub, Pi.sub_apply, posPart, negPart, mkLInf_apply]
  rcases le_total (f γ) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

lemma support_posPart_subset {Γ : Type u} (f : LInf Γ) :
    Function.support (posPart f : Γ → ℝ) ⊆ Function.support (f : Γ → ℝ) := by
  intro γ hγ hf0
  apply hγ
  simp [posPart, hf0]

lemma support_negPart_subset {Γ : Type u} (f : LInf Γ) :
    Function.support (negPart f : Γ → ℝ) ⊆ Function.support (f : Γ → ℝ) := by
  intro γ hγ hf0
  apply hγ
  simp [negPart, hf0]

/-- The `ℝ`-submodule `ℓ_∞^c(Γ)` of countably supported bounded functions on `Γ`. -/
def lInfCSubmodule (Γ : Type u) : Submodule ℝ (LInf Γ) where
  carrier := { f : LInf Γ | (Function.support (f : Γ → ℝ)).Countable }
  add_mem' {f g} hf hg := by
    refine (hf.union hg).mono ?_
    intro γ hγ
    simp only [Set.mem_union, Function.mem_support]
    by_contra h
    push Not at h
    apply hγ
    simp [h.1, h.2]
  zero_mem' := by
    have : Function.support ((0 : LInf Γ) : Γ → ℝ) = ∅ := by
      rw [lp.coeFn_zero]
      exact Function.support_zero
    rw [Set.mem_ofPred_eq, this]
    exact Set.countable_empty
  smul_mem' c {f} hf := by
    refine hf.mono ?_
    intro γ hγ hf0
    apply hγ
    simp [lp.coeFn_smul, hf0]

lemma isClosed_lInfC (Γ : Type u) : IsClosed (lInfCSubmodule Γ : Set (LInf Γ)) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  rw [Metric.mem_closure_iff] at hf
  choose g hg_mem hg_dist using fun n : ℕ =>
    hf (1 / ((n : ℝ) + 1)) (by positivity)
  have hsupp : Function.support (f : Γ → ℝ) ⊆
      ⋃ n : ℕ, Function.support ((g n : LInf Γ) : Γ → ℝ) := by
    intro γ hγ
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
    apply hγ
    have hle : ∀ n : ℕ, |f γ| ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have h1 : |f γ - g n γ| ≤ ‖f - g n‖ := by
        simpa [lp.coeFn_sub] using abs_apply_le_norm (f - g n) γ
      rw [hnot n, sub_zero] at h1
      exact h1.trans (le_of_lt (by simpa [dist_eq_norm] using hg_dist n))
    have h0 : |f γ| ≤ 0 := by
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |f γ|)
      have hlt : 1 / ((n : ℝ) + 1) < |f γ| := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < |f γ| * (n : ℝ) := by
          have := (div_lt_iff₀ hpos).mp hn
          linarith
        nlinarith
      linarith [hle n]
    exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
  exact (Set.countable_iUnion fun n => hg_mem n).mono hsupp

/-- Opaque Banach-space wrapper `ℓ_∞^c(Γ)` preventing nested subtype unfolding during
typeclass synthesis. -/
def LInfC (Γ : Type u) : Type u := ↥(lInfCSubmodule Γ)

noncomputable instance instNormedAddCommGroupLInfC (Γ : Type u) : NormedAddCommGroup (LInfC Γ) :=
  inferInstanceAs (NormedAddCommGroup ↥(lInfCSubmodule Γ))

noncomputable instance instNormedSpaceLInfC (Γ : Type u) : NormedSpace ℝ (LInfC Γ) :=
  inferInstanceAs (NormedSpace ℝ ↥(lInfCSubmodule Γ))

instance instCompleteSpaceLInfC (Γ : Type u) : CompleteSpace (LInfC Γ) :=
  (isClosed_lInfC Γ).completeSpace_coe

/-- Underlying element in `LInf Γ`. -/
def LInfC.toLInf {Γ : Type u} (x : LInfC Γ) : LInf Γ := Subtype.val x

/-- Countable-support property of `x : LInfC Γ`. -/
lemma LInfC.countable_support {Γ : Type u} (x : LInfC Γ) :
    (Function.support (x.toLInf : Γ → ℝ)).Countable := x.2

/-- Constructor for `LInfC Γ`. -/
def LInfC.mk {Γ : Type u} (f : LInf Γ) (hf : (Function.support (f : Γ → ℝ)).Countable) :
    LInfC Γ := ⟨f, hf⟩

@[simp] lemma LInfC.toLInf_mk {Γ : Type u} (f : LInf Γ)
    (hf : (Function.support (f : Γ → ℝ)).Countable) : (LInfC.mk f hf).toLInf = f := rfl

lemma LInfC.ext {Γ : Type u} {x y : LInfC Γ} (h : ∀ γ, x.toLInf γ = y.toLInf γ) : x = y :=
  Subtype.ext (lp.ext (funext h))

@[simp] lemma LInfC.toLInf_zero {Γ : Type u} : (0 : LInfC Γ).toLInf = 0 := rfl

@[simp] lemma LInfC.toLInf_add {Γ : Type u} (x y : LInfC Γ) :
    (x + y).toLInf = x.toLInf + y.toLInf := rfl

@[simp] lemma LInfC.toLInf_sub {Γ : Type u} (x y : LInfC Γ) :
    (x - y).toLInf = x.toLInf - y.toLInf := rfl

@[simp] lemma LInfC.toLInf_neg {Γ : Type u} (x : LInfC Γ) :
    (-x).toLInf = -x.toLInf := rfl

@[simp] lemma LInfC.toLInf_smul {Γ : Type u} (c : ℝ) (x : LInfC Γ) :
    (c • x).toLInf = c • x.toLInf := rfl

lemma LInfC.toLInf_sum {Γ : Type u} {ι : Type*} (s : Finset ι) (f : ι → LInfC Γ) :
    (∑ i ∈ s, f i).toLInf = ∑ i ∈ s, (f i).toLInf := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LInfC.toLInf_add, ih]

@[simp] lemma LInfC.norm_toLInf {Γ : Type u} (x : LInfC Γ) : ‖x.toLInf‖ = ‖x‖ := rfl

/-- Pointwise nonnegativity in `LInfC Γ`. -/
def IsNonnegC {Γ : Type u} (x : LInfC Γ) : Prop := IsNonneg x.toLInf

lemma isNonnegC_zero {Γ : Type u} : IsNonnegC (0 : LInfC Γ) := isNonneg_zero

lemma isNonnegC_add {Γ : Type u} {x y : LInfC Γ} (hx : IsNonnegC x) (hy : IsNonnegC y) :
    IsNonnegC (x + y) := isNonneg_add hx hy

lemma isNonnegC_smul {Γ : Type u} {c : ℝ} {x : LInfC Γ} (hc : 0 ≤ c) (hx : IsNonnegC x) :
    IsNonnegC (c • x) := isNonneg_smul hc hx

/-- Positive part inside `LInfC Γ`. -/
noncomputable def posPartC {Γ : Type u} (x : LInfC Γ) : LInfC Γ :=
  LInfC.mk (posPart x.toLInf) (x.countable_support.mono (support_posPart_subset x.toLInf))

/-- Negative part inside `LInfC Γ`. -/
noncomputable def negPartC {Γ : Type u} (x : LInfC Γ) : LInfC Γ :=
  LInfC.mk (negPart x.toLInf) (x.countable_support.mono (support_negPart_subset x.toLInf))

lemma posPartC_isNonneg {Γ : Type u} (x : LInfC Γ) : IsNonnegC (posPartC x) :=
  posPart_isNonneg x.toLInf

lemma negPartC_isNonneg {Γ : Type u} (x : LInfC Γ) : IsNonnegC (negPartC x) :=
  negPart_isNonneg x.toLInf

lemma eq_posPartC_sub_negPartC {Γ : Type u} (x : LInfC Γ) : x = posPartC x - negPartC x :=
  Subtype.ext (eq_posPart_sub_negPart x.toLInf)

lemma norm_posPartC_le {Γ : Type u} (x : LInfC Γ) : ‖posPartC x‖ ≤ ‖x‖ :=
  norm_posPart_le x.toLInf

lemma norm_negPartC_le {Γ : Type u} (x : LInfC Γ) : ‖negPartC x‖ ≤ ‖x‖ :=
  norm_negPart_le x.toLInf

/-- Pointwise minimum of `y` and nonnegative `x` inside `LInfC Γ`. -/
noncomputable def minPartC {Γ : Type u} (y x : LInfC Γ) (hx : IsNonnegC x) : LInfC Γ :=
  LInfC.mk
    (mkLInf (fun γ => min (y.toLInf γ) (x.toLInf γ)) (max ‖y‖ ‖x‖) fun γ => by
      have h1 : |y.toLInf γ| ≤ max ‖y‖ ‖x‖ :=
        (abs_apply_le_norm y.toLInf γ).trans (le_max_left _ _)
      have h2 : |x.toLInf γ| ≤ max ‖y‖ ‖x‖ :=
        (abs_apply_le_norm x.toLInf γ).trans (le_max_right _ _)
      rcases le_total (y.toLInf γ) (x.toLInf γ) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h])
    (y.countable_support.mono fun γ hγ => by
      by_contra hy0
      simp only [Function.mem_support, not_not] at hy0
      apply hγ
      simp only [mkLInf_apply, hy0]
      exact min_eq_left (hx γ))

/-- Restriction of `g : LInf Γ` to a countable set `A ⊆ Γ`, landing in `LInfC Γ`. -/
noncomputable def restrictC {Γ : Type u} (g : LInf Γ) (A : Set Γ) (hA : A.Countable) : LInfC Γ :=
  LInfC.mk
    (mkLInf (A.indicator (g : Γ → ℝ)) ‖g‖ fun γ => by
      by_cases h : γ ∈ A
      · simp [Set.indicator, h, abs_apply_le_norm g γ]
      · simp [Set.indicator, h, norm_nonneg g])
    (hA.mono fun γ hγ => by
      by_contra hnot
      apply hγ
      simp [Set.indicator, hnot])

@[simp] lemma restrictC_apply {Γ : Type u} (g : LInf Γ) (A : Set Γ) (hA : A.Countable) (γ : Γ) :
    (restrictC g A hA).toLInf γ = A.indicator (g : Γ → ℝ) γ := rfl

lemma norm_restrictC_le {Γ : Type u} (g : LInf Γ) (A : Set Γ) (hA : A.Countable) :
    ‖restrictC g A hA‖ ≤ ‖g‖ := by
  rw [← LInfC.norm_toLInf]
  refine lp.norm_le_of_forall_le (norm_nonneg g) fun γ => ?_
  rw [Real.norm_eq_abs, restrictC_apply]
  by_cases h : γ ∈ A
  · simp [Set.indicator, h, abs_apply_le_norm g γ]
  · simp [Set.indicator, h, norm_nonneg g]

lemma restrictC_isNonneg {Γ : Type u} {g : LInf Γ} (hg : IsNonneg g) (A : Set Γ)
    (hA : A.Countable) : IsNonnegC (restrictC g A hA) := fun γ => by
  by_cases h : γ ∈ A <;> simp [restrictC_apply, Set.indicator, h, hg γ]

/-- Indicator of a singleton `{γ₀}` in `LInfC Γ`. -/
noncomputable def singleC {Γ : Type u} (γ₀ : Γ) : LInfC Γ :=
  LInfC.mk (indLInf {γ₀}) ((Set.countable_singleton γ₀).mono fun γ hγ => by
    by_contra hnot
    apply hγ
    simp [indLInf_apply, Set.indicator, hnot])

/-! ### Section 2: Countably incomplete ultrafilter and ultrapower projection -/

/-- A countably incomplete ultrafilter on `ULift.{v} ℕ`. -/
noncomputable def countablyIncompleteUF : Ultrafilter (ULift.{v} ℕ) :=
  (Ultrafilter.of (Filter.atTop : Filter ℕ)).map ULift.up

lemma countablyIncompleteUF_witness :
    ∃ s : ℕ → Set (ULift.{v} ℕ),
      (∀ n, s n ∈ countablyIncompleteUF.{v}) ∧ ⋂ n, s n = ∅ := by
  refine ⟨fun n => { i : ULift.{v} ℕ | n ≤ i.down }, ?_, ?_⟩
  · intro n
    change ULift.up ⁻¹' { i : ULift.{v} ℕ | n ≤ i.down } ∈
      Ultrafilter.of (Filter.atTop : Filter ℕ)
    exact Ultrafilter.of_le Filter.atTop (Filter.mem_atTop n)
  · ext i
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨i.down + 1, by omega⟩

/-- Coordinatewise ultralimit of a bounded `ULift.{v} ℕ`-family in `LInfC Γ`. -/
noncomputable def ultralimCoord {Γ : Type u} (f : lp (fun _ : ULift.{v} ℕ => LInfC Γ) ⊤)
    (γ : Γ) : ℝ :=
  limUnder (countablyIncompleteUF.{v} : Filter (ULift.{v} ℕ))
    (fun i => (f i).toLInf γ)

lemma tendsto_ultralimCoord {Γ : Type u} (f : lp (fun _ : ULift.{v} ℕ => LInfC Γ) ⊤) (γ : Γ) :
    Tendsto (fun i => (f i).toLInf γ)
      (countablyIncompleteUF.{v} : Filter (ULift.{v} ℕ)) (𝓝 (ultralimCoord f γ)) ∧
      |ultralimCoord f γ| ≤ ‖f‖ := by
  set g : ULift.{v} ℕ → ℝ := fun i => (f i).toLInf γ
  have hmem : ∀ i, g i ∈ Set.Icc (-‖f‖) ‖f‖ := by
    intro i
    have h1 : |g i| ≤ ‖f i‖ := abs_apply_le_norm (f i).toLInf γ
    have h2 : ‖f i‖ ≤ ‖f‖ := lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) f i
    exact abs_le.mp (h1.trans h2)
  have hle : ((countablyIncompleteUF.{v}.map g : Ultrafilter ℝ) : Filter ℝ) ≤
      𝓟 (Set.Icc (-‖f‖) ‖f‖) := by
    rw [le_principal_iff]
    change { i : ULift.{v} ℕ | g i ∈ Set.Icc (-‖f‖) ‖f‖ } ∈
      (countablyIncompleteUF.{v} : Filter (ULift.{v} ℕ))
    exact Filter.Eventually.of_forall hmem
  obtain ⟨y, hyIcc, hy_le⟩ :=
    isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (countablyIncompleteUF.{v}.map g) hle
  have ht : Tendsto g (countablyIncompleteUF.{v} : Filter (ULift.{v} ℕ)) (𝓝 y) := hy_le
  have heq : ultralimCoord f γ = y := ht.limUnder_eq
  rw [heq]
  exact ⟨ht, abs_le.mpr hyIcc⟩

/-- Bounded linear projection `lp (ULift.{v} ℕ → LInfC Γ) ⊤ →L[ℝ] LInfC Γ` via ultralimits. -/
noncomputable def ultralimProj {Γ : Type u} :
    lp (fun _ : ULift.{v} ℕ => LInfC Γ) ⊤ →L[ℝ] LInfC Γ := by
  refine LinearMap.mkContinuous
    { toFun := fun f =>
        LInfC.mk (mkLInf (ultralimCoord f) ‖f‖ fun γ => (tendsto_ultralimCoord f γ).2) (by
          refine (Set.countable_iUnion fun i : ULift.{v} ℕ => (f i).countable_support).mono ?_
          intro γ hγ
          by_contra hnot
          simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
          apply hγ
          simp only [mkLInf_apply, ultralimCoord]
          have hconst : (fun i => (f i).toLInf γ) = fun _ => (0 : ℝ) := funext hnot
          rw [hconst]
          exact tendsto_const_nhds.limUnder_eq)
      map_add' := fun f g => by
        apply LInfC.ext
        intro γ
        simp only [LInfC.toLInf_mk, LInfC.toLInf_add, lp.coeFn_add, Pi.add_apply, mkLInf_apply]
        have hf := (tendsto_ultralimCoord f γ).1
        have hg := (tendsto_ultralimCoord g γ).1
        have hadd : Tendsto (fun i => ((f + g) i).toLInf γ)
            (countablyIncompleteUF.{v} : Filter (ULift.{v} ℕ))
            (𝓝 (ultralimCoord f γ + ultralimCoord g γ)) := by
          simpa [lp.coeFn_add, LInfC.toLInf_add] using hf.add hg
        exact hadd.limUnder_eq
      map_smul' := fun c f => by
        apply LInfC.ext
        intro γ
        simp only [LInfC.toLInf_mk, LInfC.toLInf_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mkLInf_apply]
        have hf := (tendsto_ultralimCoord f γ).1
        have hsmul : Tendsto (fun i => ((c • f) i).toLInf γ)
            (countablyIncompleteUF.{v} : Filter (ULift.{v} ℕ))
            (𝓝 (c * ultralimCoord f γ)) := by
          simpa [lp.coeFn_smul, LInfC.toLInf_smul] using hf.const_smul c
        exact hsmul.limUnder_eq }
    1 fun f => by
      rw [one_mul]
      change ‖mkLInf (ultralimCoord f) ‖f‖ fun γ => (tendsto_ultralimCoord f γ).2‖ ≤ ‖f‖
      exact norm_mkLInf_le _ ‖f‖ (norm_nonneg f) fun γ => (tendsto_ultralimCoord f γ).2

lemma ultralimProj_const {Γ : Type u} (f : lp (fun _ : ULift.{v} ℕ => LInfC Γ) ⊤)
    (x : LInfC Γ) (hf : ∀ i, f i = x) : ultralimProj f = x := by
  apply LInfC.ext
  intro γ
  change ultralimCoord f γ = x.toLInf γ
  simp only [ultralimCoord, hf]
  exact tendsto_const_nhds.limUnder_eq

lemma ultralimProj_null {Γ : Type u} (f : lp (fun _ : ULift.{v} ℕ => LInfC Γ) ⊤)
    (hf : Tendsto (fun i => ‖f i‖) (countablyIncompleteUF.{v} : Filter (ULift.{v} ℕ)) (𝓝 0)) :
    ultralimProj f = 0 := by
  apply LInfC.ext
  intro γ
  change ultralimCoord f γ = 0
  have ht : Tendsto (fun i => (f i).toLInf γ)
      (countablyIncompleteUF.{v} : Filter (ULift.{v} ℕ)) (𝓝 0) :=
    squeeze_zero_norm (fun i => by simpa [Real.norm_eq_abs] using abs_apply_le_norm (f i).toLInf γ)
      hf
  exact ht.limUnder_eq

/-! ### Section 3: Jordan decomposition on `(LInfC Γ)*` and extension `T : LInf Γ → (LInfC Γ)**` -/

/-- Positivity of a continuous linear functional on `LInfC Γ`. -/
def IsPosDual {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) : Prop :=
  ∀ x : LInfC Γ, IsNonnegC x → 0 ≤ μ x

lemma isPosDual_mono {Γ : Type u} {μ : LInfC Γ →L[ℝ] ℝ} (hμ : IsPosDual μ)
    {x y : LInfC Γ} (hxy : ∀ γ, x.toLInf γ ≤ y.toLInf γ) : μ x ≤ μ y := by
  have hsub : IsNonnegC (y - x) := fun γ => by
    change 0 ≤ y.toLInf γ - x.toLInf γ
    linarith [hxy γ]
  have h0 : 0 ≤ μ (y - x) := hμ (y - x) hsub
  rw [map_sub] at h0
  linarith

/-- Positive-part value on nonnegative elements of `LInfC Γ`: `μ⁺(x) = sup_{0 ≤ y ≤ x} μ(y)`. -/
noncomputable def posPartVal {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) (x : LInfC Γ) : ℝ :=
  sSup { r : ℝ | ∃ y : LInfC Γ, IsNonnegC y ∧ (∀ γ, y.toLInf γ ≤ x.toLInf γ) ∧ r = μ y }

lemma norm_le_of_nonneg_le {Γ : Type u} {y x : LInfC Γ} (hy0 : IsNonnegC y)
    (hyx : ∀ γ, y.toLInf γ ≤ x.toLInf γ) : ‖y‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_le (norm_nonneg x) fun γ => by
    change |y.toLInf γ| ≤ ‖x‖
    rw [abs_of_nonneg (hy0 γ)]
    exact (hyx γ).trans ((le_abs_self _).trans (abs_apply_le_norm x.toLInf γ))

lemma posPartVal_bddAbove {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) (x : LInfC Γ) :
    BddAbove { r : ℝ | ∃ y : LInfC Γ,
      IsNonnegC y ∧ (∀ γ, y.toLInf γ ≤ x.toLInf γ) ∧ r = μ y } := by
  refine ⟨‖μ‖ * ‖x‖, ?_⟩
  rintro _ ⟨y, hy0, hyx, rfl⟩
  exact (le_abs_self _).trans ((μ.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left (norm_le_of_nonneg_le hy0 hyx) (norm_nonneg μ)))

lemma posPartVal_nonempty {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) {x : LInfC Γ} (hx : IsNonnegC x) :
    { r : ℝ | ∃ y : LInfC Γ,
      IsNonnegC y ∧ (∀ γ, y.toLInf γ ≤ x.toLInf γ) ∧ r = μ y }.Nonempty :=
  ⟨0, 0, isNonnegC_zero, fun γ => by simpa using hx γ, by simp⟩

lemma posPartVal_nonneg {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) {x : LInfC Γ} (hx : IsNonnegC x) :
    0 ≤ posPartVal μ x :=
  le_csSup (posPartVal_bddAbove μ x)
    ⟨0, isNonnegC_zero, fun γ => by simpa using hx γ, by simp⟩

lemma le_posPartVal {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) {x : LInfC Γ} (hx : IsNonnegC x) :
    μ x ≤ posPartVal μ x :=
  le_csSup (posPartVal_bddAbove μ x) ⟨x, hx, fun _ => le_rfl, rfl⟩

lemma posPartVal_le_norm {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) {x : LInfC Γ} (hx : IsNonnegC x) :
    posPartVal μ x ≤ ‖μ‖ * ‖x‖ := by
  refine csSup_le (posPartVal_nonempty μ hx) ?_
  rintro _ ⟨y, hy0, hyx, rfl⟩
  exact (le_abs_self _).trans ((μ.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left (norm_le_of_nonneg_le hy0 hyx) (norm_nonneg μ)))

lemma posPartVal_add {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) {x₁ x₂ : LInfC Γ}
    (hx₁ : IsNonnegC x₁) (hx₂ : IsNonnegC x₂) :
    posPartVal μ (x₁ + x₂) = posPartVal μ x₁ + posPartVal μ x₂ := by
  apply le_antisymm
  · refine csSup_le (posPartVal_nonempty μ (isNonnegC_add hx₁ hx₂)) ?_
    rintro _ ⟨y, hy0, hyx, rfl⟩
    let y₁ : LInfC Γ := minPartC y x₁ hx₁
    let y₂ : LInfC Γ := y - y₁
    have hy₁0 : IsNonnegC y₁ := fun γ => le_min (hy0 γ) (hx₁ γ)
    have hy₁le : ∀ γ, y₁.toLInf γ ≤ x₁.toLInf γ := fun γ => min_le_right _ _
    have hy₂0 : IsNonnegC y₂ := fun γ => by
      change 0 ≤ y.toLInf γ - min (y.toLInf γ) (x₁.toLInf γ)
      linarith [min_le_left (y.toLInf γ) (x₁.toLInf γ)]
    have hy₂le : ∀ γ, y₂.toLInf γ ≤ x₂.toLInf γ := fun γ => by
      change y.toLInf γ - min (y.toLInf γ) (x₁.toLInf γ) ≤ x₂.toLInf γ
      have hsum : y.toLInf γ ≤ x₁.toLInf γ + x₂.toLInf γ := by
        simpa [LInfC.toLInf_add, lp.coeFn_add] using hyx γ
      rcases le_total (y.toLInf γ) (x₁.toLInf γ) with h | h
      · rw [min_eq_left h]; linarith [hx₂ γ]
      · rw [min_eq_right h]; linarith
    have hy_eq : y = y₁ + y₂ := by simp [y₂]
    rw [hy_eq, map_add]
    exact add_le_add
      (le_csSup (posPartVal_bddAbove μ x₁) ⟨y₁, hy₁0, hy₁le, rfl⟩)
      (le_csSup (posPartVal_bddAbove μ x₂) ⟨y₂, hy₂0, hy₂le, rfl⟩)
  · have hstep : ∀ r₁ ∈ { r | ∃ y : LInfC Γ, IsNonnegC y ∧
        (∀ γ, y.toLInf γ ≤ x₁.toLInf γ) ∧ r = μ y },
        r₁ + posPartVal μ x₂ ≤ posPartVal μ (x₁ + x₂) := by
      rintro _ ⟨y₁, hy₁0, hy₁le, rfl⟩
      rw [← le_sub_iff_add_le']
      refine csSup_le (posPartVal_nonempty μ hx₂) ?_
      rintro _ ⟨y₂, hy₂0, hy₂le, rfl⟩
      rw [le_sub_iff_add_le', ← map_add]
      refine le_csSup (posPartVal_bddAbove μ (x₁ + x₂))
        ⟨y₁ + y₂, isNonnegC_add hy₁0 hy₂0, fun γ => ?_, rfl⟩
      simpa [LInfC.toLInf_add, lp.coeFn_add] using add_le_add (hy₁le γ) (hy₂le γ)
    rw [← le_sub_iff_add_le]
    refine csSup_le (posPartVal_nonempty μ hx₁) ?_
    intro r₁ hr₁
    rw [le_sub_iff_add_le]
    exact hstep r₁ hr₁

lemma posPartVal_smul {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    {x : LInfC Γ} (hx : IsNonnegC x) :
    posPartVal μ (c • x) = c * posPartVal μ x := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · simpa using posPartVal_le_norm μ isNonnegC_zero
    · exact posPartVal_nonneg μ isNonnegC_zero
  · apply le_antisymm
    · refine csSup_le (posPartVal_nonempty μ (isNonnegC_smul hc hx)) ?_
      rintro _ ⟨y, hy0, hyx, rfl⟩
      have hmem : μ (c⁻¹ • y) ≤ posPartVal μ x := by
        refine le_csSup (posPartVal_bddAbove μ x)
          ⟨c⁻¹ • y, isNonnegC_smul (inv_nonneg.mpr hc) hy0, fun γ => ?_, rfl⟩
        have h1 : y.toLInf γ ≤ c * x.toLInf γ := by
          simpa [LInfC.toLInf_smul, lp.coeFn_smul] using hyx γ
        change c⁻¹ * y.toLInf γ ≤ x.toLInf γ
        rw [inv_mul_le_iff₀ hpos]
        exact h1
      rw [map_smul, smul_eq_mul] at hmem
      have := mul_le_mul_of_nonneg_left hmem hc
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at this
    · rw [← le_div_iff₀' hpos]
      refine csSup_le (posPartVal_nonempty μ hx) ?_
      rintro _ ⟨y, hy0, hyx, rfl⟩
      rw [le_div_iff₀' hpos]
      have hmem : μ (c • y) ≤ posPartVal μ (c • x) := by
        refine le_csSup (posPartVal_bddAbove μ (c • x))
          ⟨c • y, isNonnegC_smul hc hy0, fun γ => ?_, rfl⟩
        simpa [LInfC.toLInf_smul, lp.coeFn_smul] using
          mul_le_mul_of_nonneg_left (hyx γ) hc
      simpa [map_smul, smul_eq_mul] using hmem

/-- Algebraic rearrangement helper for `a - b = c • (p - q)` (`c ≥ 0`). -/
lemma balance_smul_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b p q x : E} {c : ℝ} (h0 : c • x = a - b) (h1 : x = p - q) :
    a + c • q = b + c • p := by
  have hcomb : a - b = c • p - c • q := by
    rw [← h0, ← smul_sub, ← h1]
  have h2 : a - b + (b + c • q) = c • p - c • q + (b + c • q) :=
    congrArg (· + (b + c • q)) hcomb
  calc a + c • q = a - b + (b + c • q) := by abel
    _ = c • p - c • q + (b + c • q) := h2
    _ = b + c • p := by abel

/-- Algebraic rearrangement helper for `a - b = (-d) • (p - q)` (`d = -c ≥ 0`). -/
lemma balance_smul_nonpos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b p q x : E} {c : ℝ} (h0 : c • x = a - b) (h1 : x = p - q) :
    a + (-c) • p = b + (-c) • q := by
  have hcomb : a - b = (-c) • q - (-c) • p := by
    rw [← h0, h1, neg_smul, neg_smul, smul_sub]
    abel
  have h2 : a - b + (b + (-c) • p) = (-c) • q - (-c) • p + (b + (-c) • p) :=
    congrArg (· + (b + (-c) • p)) hcomb
  calc a + (-c) • p = a - b + (b + (-c) • p) := by abel
    _ = (-c) • q - (-c) • p + (b + (-c) • p) := h2
    _ = b + (-c) • q := by abel

/-- Positive part `μ⁺ : LInfC Γ →L[ℝ] ℝ` of a continuous linear functional `μ`. -/
noncomputable def posDual {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) : LInfC Γ →L[ℝ] ℝ := by
  refine LinearMap.mkContinuous
    { toFun := fun x => posPartVal μ (posPartC x) - posPartVal μ (negPartC x)
      map_add' := fun x₁ x₂ => by
        have hbal : posPartC (x₁ + x₂) + negPartC x₁ + negPartC x₂ =
            negPartC (x₁ + x₂) + posPartC x₁ + posPartC x₂ := by
          have h0 := eq_posPartC_sub_negPartC (x₁ + x₂)
          have h1 := eq_posPartC_sub_negPartC x₁
          have h2 := eq_posPartC_sub_negPartC x₂
          have hcomb : posPartC (x₁ + x₂) - negPartC (x₁ + x₂) =
              (posPartC x₁ - negPartC x₁) + (posPartC x₂ - negPartC x₂) := by
            rw [← h0, ← h1, ← h2]
          have := congrArg (· + (negPartC (x₁ + x₂) + negPartC x₁ + negPartC x₂)) hcomb
          abel_nf at this ⊢
          exact this
        have hv := congrArg (posPartVal μ) hbal
        rw [posPartVal_add μ (isNonnegC_add (posPartC_isNonneg _) (negPartC_isNonneg _))
              (negPartC_isNonneg _),
            posPartVal_add μ (posPartC_isNonneg _) (negPartC_isNonneg _),
            posPartVal_add μ (isNonnegC_add (negPartC_isNonneg _) (posPartC_isNonneg _))
              (posPartC_isNonneg _),
            posPartVal_add μ (negPartC_isNonneg _) (posPartC_isNonneg _)] at hv
        linarith
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · have hbal := balance_smul_nonneg
            (eq_posPartC_sub_negPartC (c • x)) (eq_posPartC_sub_negPartC x)
          have hv := congrArg (posPartVal μ) hbal
          rw [posPartVal_add μ (posPartC_isNonneg _) (isNonnegC_smul hc (negPartC_isNonneg _)),
              posPartVal_add μ (negPartC_isNonneg _) (isNonnegC_smul hc (posPartC_isNonneg _)),
              posPartVal_smul μ hc (negPartC_isNonneg _),
              posPartVal_smul μ hc (posPartC_isNonneg _)] at hv
          linarith
        · have hd : 0 ≤ -c := neg_nonneg.mpr hc
          have hbal := balance_smul_nonpos
            (eq_posPartC_sub_negPartC (c • x)) (eq_posPartC_sub_negPartC x)
          have hv := congrArg (posPartVal μ) hbal
          rw [posPartVal_add μ (posPartC_isNonneg _) (isNonnegC_smul hd (posPartC_isNonneg _)),
              posPartVal_add μ (negPartC_isNonneg _) (isNonnegC_smul hd (negPartC_isNonneg _)),
              posPartVal_smul μ hd (posPartC_isNonneg _),
              posPartVal_smul μ hd (negPartC_isNonneg _)] at hv
          linarith }
    ‖μ‖ fun x => by
      have hp0 := posPartVal_nonneg μ (posPartC_isNonneg x)
      have hn0 := posPartVal_nonneg μ (negPartC_isNonneg x)
      have hple : posPartVal μ (posPartC x) ≤ ‖μ‖ * ‖x‖ :=
        (posPartVal_le_norm μ (posPartC_isNonneg x)).trans
          (mul_le_mul_of_nonneg_left (norm_posPartC_le x) (norm_nonneg μ))
      have hnle : posPartVal μ (negPartC x) ≤ ‖μ‖ * ‖x‖ :=
        (posPartVal_le_norm μ (negPartC_isNonneg x)).trans
          (mul_le_mul_of_nonneg_left (norm_negPartC_le x) (norm_nonneg μ))
      change |posPartVal μ (posPartC x) - posPartVal μ (negPartC x)| ≤ ‖μ‖ * ‖x‖
      rw [abs_le]
      constructor <;> linarith

lemma posDual_apply_nonneg {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) {x : LInfC Γ} (hx : IsNonnegC x) :
    posDual μ x = posPartVal μ x := by
  have hp : posPartC x = x := by
    apply LInfC.ext; intro γ
    change max (x.toLInf γ) 0 = x.toLInf γ
    exact max_eq_left (hx γ)
  have hn : negPartC x = 0 := by
    apply LInfC.ext; intro γ
    change max (-x.toLInf γ) 0 = 0
    exact max_eq_right (neg_nonpos.mpr (hx γ))
  change posPartVal μ (posPartC x) - posPartVal μ (negPartC x) = posPartVal μ x
  rw [hp, hn]
  have h0 : posPartVal μ 0 = 0 := by
    apply le_antisymm
    · simpa using posPartVal_le_norm μ isNonnegC_zero
    · exact posPartVal_nonneg μ isNonnegC_zero
  linarith

lemma posDual_isPos {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) : IsPosDual (posDual μ) := by
  intro x hx
  rw [posDual_apply_nonneg μ hx]
  exact posPartVal_nonneg μ hx

lemma norm_posDual_le {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) : ‖posDual μ‖ ≤ ‖μ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg μ) _

/-- Negative part `μ⁻ = μ⁺ - μ : LInfC Γ →L[ℝ] ℝ`. -/
noncomputable def negDual {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) : LInfC Γ →L[ℝ] ℝ :=
  posDual μ - μ

lemma negDual_isPos {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) : IsPosDual (negDual μ) := by
  intro x hx
  change posDual μ x - μ x ≥ 0
  rw [posDual_apply_nonneg μ hx]
  linarith [le_posPartVal μ hx]

lemma norm_negDual_le {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) : ‖negDual μ‖ ≤ 2 * ‖μ‖ := by
  calc ‖posDual μ - μ‖ ≤ ‖posDual μ‖ + ‖μ‖ := norm_sub_le _ _
    _ ≤ ‖μ‖ + ‖μ‖ := add_le_add (norm_posDual_le μ) le_rfl
    _ = 2 * ‖μ‖ := by ring

lemma eq_posDual_sub_negDual {Γ : Type u} (μ : LInfC Γ →L[ℝ] ℝ) :
    μ = posDual μ - negDual μ := by
  simp [negDual]

/-- Countable-support supremum `Φ(g, ν) = sSup {ν(g · 1_A) | A.Countable}` for `g ≥ 0, ν ≥ 0`. -/
noncomputable def extPosVal {Γ : Type u} (g : LInf Γ) (ν : LInfC Γ →L[ℝ] ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (A : Set Γ) (hA : A.Countable), r = ν (restrictC g A hA) }

lemma extPosVal_bddAbove {Γ : Type u} (g : LInf Γ) (ν : LInfC Γ →L[ℝ] ℝ) :
    BddAbove { r : ℝ | ∃ (A : Set Γ) (hA : A.Countable), r = ν (restrictC g A hA) } := by
  refine ⟨‖ν‖ * ‖g‖, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact (le_abs_self _).trans ((ν.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_restrictC_le g A hA) (norm_nonneg ν)))

lemma extPosVal_nonempty {Γ : Type u} (g : LInf Γ) (ν : LInfC Γ →L[ℝ] ℝ) :
    { r : ℝ | ∃ (A : Set Γ) (hA : A.Countable), r = ν (restrictC g A hA) }.Nonempty :=
  ⟨ν (restrictC g ∅ Set.countable_empty), ∅, Set.countable_empty, rfl⟩

lemma extPosVal_nonneg {Γ : Type u} {g : LInf Γ} (hg : IsNonneg g)
    {ν : LInfC Γ →L[ℝ] ℝ} (hν : IsPosDual ν) : 0 ≤ extPosVal g ν :=
  le_trans (hν _ (restrictC_isNonneg hg ∅ Set.countable_empty))
    (le_csSup (extPosVal_bddAbove g ν) ⟨∅, Set.countable_empty, rfl⟩)

lemma extPosVal_le {Γ : Type u} (g : LInf Γ) (ν : LInfC Γ →L[ℝ] ℝ) :
    extPosVal g ν ≤ ‖ν‖ * ‖g‖ := by
  refine csSup_le (extPosVal_nonempty g ν) ?_
  rintro _ ⟨A, hA, rfl⟩
  exact (le_abs_self _).trans ((ν.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_restrictC_le g A hA) (norm_nonneg ν)))

lemma restrictC_mono {Γ : Type u} {g : LInf Γ} (hg : IsNonneg g)
    {A B : Set Γ} (hA : A.Countable) (hB : B.Countable) (hAB : A ⊆ B) :
    ∀ γ, (restrictC g A hA).toLInf γ ≤ (restrictC g B hB).toLInf γ := by
  intro γ
  by_cases h : γ ∈ A
  · simp [restrictC_apply, Set.indicator, h, hAB h]
  · by_cases hb : γ ∈ B <;> simp [restrictC_apply, Set.indicator, h, hb, hg γ]

lemma restrictC_add {Γ : Type u} (g₁ g₂ : LInf Γ) (A : Set Γ) (hA : A.Countable) :
    restrictC (g₁ + g₂) A hA = restrictC g₁ A hA + restrictC g₂ A hA := by
  apply LInfC.ext; intro γ
  by_cases h : γ ∈ A <;> simp [restrictC_apply, Set.indicator, h]

lemma restrictC_smul {Γ : Type u} (c : ℝ) (g : LInf Γ) (A : Set Γ) (hA : A.Countable) :
    restrictC (c • g) A hA = c • restrictC g A hA := by
  apply LInfC.ext; intro γ
  by_cases h : γ ∈ A <;> simp [restrictC_apply, lp.coeFn_smul, Set.indicator, h]

lemma extPosVal_add_right {Γ : Type u} {g : LInf Γ} (hg : IsNonneg g)
    {ν₁ ν₂ : LInfC Γ →L[ℝ] ℝ} (hν₁ : IsPosDual ν₁) (hν₂ : IsPosDual ν₂) :
    extPosVal g (ν₁ + ν₂) = extPosVal g ν₁ + extPosVal g ν₂ := by
  apply le_antisymm
  · refine csSup_le (extPosVal_nonempty g (ν₁ + ν₂)) ?_
    rintro _ ⟨A, hA, rfl⟩
    change ν₁ (restrictC g A hA) + ν₂ (restrictC g A hA) ≤ _
    exact add_le_add
      (le_csSup (extPosVal_bddAbove g ν₁) ⟨A, hA, rfl⟩)
      (le_csSup (extPosVal_bddAbove g ν₂) ⟨A, hA, rfl⟩)
  · rw [← le_sub_iff_add_le]
    refine csSup_le (extPosVal_nonempty g ν₁) ?_
    rintro _ ⟨A₁, hA₁, rfl⟩
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine csSup_le (extPosVal_nonempty g ν₂) ?_
    rintro _ ⟨A₂, hA₂, rfl⟩
    rw [le_sub_iff_add_le']
    have hU : (A₁ ∪ A₂).Countable := hA₁.union hA₂
    have h1 : ν₁ (restrictC g A₁ hA₁) ≤ ν₁ (restrictC g (A₁ ∪ A₂) hU) :=
      isPosDual_mono hν₁ (restrictC_mono hg hA₁ hU Set.subset_union_left)
    have h2 : ν₂ (restrictC g A₂ hA₂) ≤ ν₂ (restrictC g (A₁ ∪ A₂) hU) :=
      isPosDual_mono hν₂ (restrictC_mono hg hA₂ hU Set.subset_union_right)
    calc ν₁ (restrictC g A₁ hA₁) + ν₂ (restrictC g A₂ hA₂)
        ≤ (ν₁ + ν₂) (restrictC g (A₁ ∪ A₂) hU) := add_le_add h1 h2
      _ ≤ extPosVal g (ν₁ + ν₂) := le_csSup (extPosVal_bddAbove g (ν₁ + ν₂)) ⟨A₁ ∪ A₂, hU, rfl⟩

lemma extPosVal_smul_right {Γ : Type u} {g : LInf Γ} (hg : IsNonneg g)
    {c : ℝ} (hc : 0 ≤ c) (ν : LInfC Γ →L[ℝ] ℝ) :
    extPosVal g (c • ν) = c * extPosVal g ν := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · have h := extPosVal_le g 0
      simpa only [norm_zero, zero_mul] using h
    · exact extPosVal_nonneg hg (fun _ _ => le_rfl)
  · apply le_antisymm
    · refine csSup_le (extPosVal_nonempty g (c • ν)) ?_
      rintro _ ⟨A, hA, rfl⟩
      change c * ν (restrictC g A hA) ≤ _
      exact mul_le_mul_of_nonneg_left (le_csSup (extPosVal_bddAbove g ν) ⟨A, hA, rfl⟩) hc
    · rw [← le_div_iff₀' hpos]
      refine csSup_le (extPosVal_nonempty g ν) ?_
      rintro _ ⟨A, hA, rfl⟩
      rw [le_div_iff₀' hpos]
      exact le_csSup (extPosVal_bddAbove g (c • ν)) ⟨A, hA, rfl⟩

lemma extPosVal_add_left {Γ : Type u} {g₁ g₂ : LInf Γ} (hg₁ : IsNonneg g₁) (hg₂ : IsNonneg g₂)
    {ν : LInfC Γ →L[ℝ] ℝ} (hν : IsPosDual ν) :
    extPosVal (g₁ + g₂) ν = extPosVal g₁ ν + extPosVal g₂ ν := by
  apply le_antisymm
  · refine csSup_le (extPosVal_nonempty (g₁ + g₂) ν) ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [restrictC_add, map_add]
    exact add_le_add
      (le_csSup (extPosVal_bddAbove g₁ ν) ⟨A, hA, rfl⟩)
      (le_csSup (extPosVal_bddAbove g₂ ν) ⟨A, hA, rfl⟩)
  · rw [← le_sub_iff_add_le]
    refine csSup_le (extPosVal_nonempty g₁ ν) ?_
    rintro _ ⟨A₁, hA₁, rfl⟩
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine csSup_le (extPosVal_nonempty g₂ ν) ?_
    rintro _ ⟨A₂, hA₂, rfl⟩
    rw [le_sub_iff_add_le']
    have hU : (A₁ ∪ A₂).Countable := hA₁.union hA₂
    have h1 := isPosDual_mono hν (restrictC_mono hg₁ hA₁ hU Set.subset_union_left)
    have h2 := isPosDual_mono hν (restrictC_mono hg₂ hA₂ hU Set.subset_union_right)
    calc ν (restrictC g₁ A₁ hA₁) + ν (restrictC g₂ A₂ hA₂)
        ≤ ν (restrictC (g₁ + g₂) (A₁ ∪ A₂) hU) := by
          rw [restrictC_add, map_add]; exact add_le_add h1 h2
      _ ≤ extPosVal (g₁ + g₂) ν :=
          le_csSup (extPosVal_bddAbove (g₁ + g₂) ν) ⟨A₁ ∪ A₂, hU, rfl⟩

lemma extPosVal_smul_left {Γ : Type u} {c : ℝ} (hc : 0 ≤ c) (g : LInf Γ)
    {ν : LInfC Γ →L[ℝ] ℝ} (hν : IsPosDual ν) :
    extPosVal (c • g) ν = c * extPosVal g ν := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · have h := extPosVal_le 0 ν
      simpa only [norm_zero, mul_zero] using h
    · exact extPosVal_nonneg isNonneg_zero hν
  · apply le_antisymm
    · refine csSup_le (extPosVal_nonempty (c • g) ν) ?_
      rintro _ ⟨A, hA, rfl⟩
      rw [restrictC_smul, map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup (extPosVal_bddAbove g ν) ⟨A, hA, rfl⟩) hc
    · rw [← le_div_iff₀' hpos]
      refine csSup_le (extPosVal_nonempty g ν) ?_
      rintro _ ⟨A, hA, rfl⟩
      rw [le_div_iff₀' hpos]
      have h1 : ν (restrictC (c • g) A hA) ≤ extPosVal (c • g) ν :=
        le_csSup (extPosVal_bddAbove (c • g) ν) ⟨A, hA, rfl⟩
      rwa [restrictC_smul, map_smul, smul_eq_mul] at h1

lemma extPosVal_of_mem {Γ : Type u} {x : LInfC Γ} (hx : IsNonnegC x)
    {ν : LInfC Γ →L[ℝ] ℝ} (hν : IsPosDual ν) :
    extPosVal x.toLInf ν = ν x := by
  apply le_antisymm
  · refine csSup_le (extPosVal_nonempty x.toLInf ν) ?_
    rintro _ ⟨A, hA, rfl⟩
    refine isPosDual_mono hν fun γ => ?_
    by_cases h : γ ∈ A <;> simp [restrictC_apply, Set.indicator, h, hx γ]
  · have hxeq : restrictC x.toLInf (Function.support (x.toLInf : Γ → ℝ)) x.countable_support = x := by
      apply LInfC.ext; intro γ
      rw [restrictC_apply]
      by_cases h : x.toLInf γ = 0
      · simp [Set.indicator, Function.mem_support, h]
      · simp [Set.indicator, Function.mem_support, h]
    calc ν x = ν (restrictC x.toLInf (Function.support (x.toLInf : Γ → ℝ)) x.countable_support) := by
            rw [hxeq]
      _ ≤ extPosVal x.toLInf ν :=
            le_csSup (extPosVal_bddAbove x.toLInf ν)
              ⟨Function.support (x.toLInf : Γ → ℝ), x.countable_support, rfl⟩

/-- Bidual element `T₊(g) ∈ (LInfC Γ)**` for nonnegative `g ∈ LInf Γ`. -/
noncomputable def extOfNonneg {Γ : Type u} (g : LInf Γ) (hg : IsNonneg g) :
    (LInfC Γ →L[ℝ] ℝ) →L[ℝ] ℝ := by
  refine LinearMap.mkContinuous
    { toFun := fun μ => extPosVal g (posDual μ) - extPosVal g (negDual μ)
      map_add' := fun μ₁ μ₂ => by
        have hbal : posDual (μ₁ + μ₂) + negDual μ₁ + negDual μ₂ =
            negDual (μ₁ + μ₂) + posDual μ₁ + posDual μ₂ := by
          have h0 := eq_posDual_sub_negDual (μ₁ + μ₂)
          have h1 := eq_posDual_sub_negDual μ₁
          have h2 := eq_posDual_sub_negDual μ₂
          have hcomb : posDual (μ₁ + μ₂) - negDual (μ₁ + μ₂) =
              (posDual μ₁ - negDual μ₁) + (posDual μ₂ - negDual μ₂) := by
            rw [← h0, ← h1, ← h2]
          have := congrArg (· + (negDual (μ₁ + μ₂) + negDual μ₁ + negDual μ₂)) hcomb
          abel_nf at this ⊢
          exact this
        have hv := congrArg (extPosVal g) hbal
        have hp_add : ∀ {a b : LInfC Γ →L[ℝ] ℝ}, IsPosDual a → IsPosDual b → IsPosDual (a + b) :=
          fun ha hb x hx => add_nonneg (ha x hx) (hb x hx)
        rw [extPosVal_add_right hg (hp_add (posDual_isPos _) (negDual_isPos _)) (negDual_isPos _),
            extPosVal_add_right hg (posDual_isPos _) (negDual_isPos _),
            extPosVal_add_right hg (hp_add (negDual_isPos _) (posDual_isPos _)) (posDual_isPos _),
            extPosVal_add_right hg (negDual_isPos _) (posDual_isPos _)] at hv
        linarith
      map_smul' := fun c μ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hp_smul : ∀ {r : ℝ} {a : LInfC Γ →L[ℝ] ℝ}, 0 ≤ r → IsPosDual a → IsPosDual (r • a) :=
          fun hr ha x hx => mul_nonneg hr (ha x hx)
        rcases le_total 0 c with hc | hc
        · have hbal := balance_smul_nonneg
            (eq_posDual_sub_negDual (c • μ)) (eq_posDual_sub_negDual μ)
          have hv := congrArg (extPosVal g) hbal
          rw [extPosVal_add_right hg (posDual_isPos _) (hp_smul hc (negDual_isPos _)),
              extPosVal_add_right hg (negDual_isPos _) (hp_smul hc (posDual_isPos _)),
              extPosVal_smul_right hg hc (negDual μ),
              extPosVal_smul_right hg hc (posDual μ)] at hv
          linarith
        · have hd : 0 ≤ -c := neg_nonneg.mpr hc
          have hbal := balance_smul_nonpos
            (eq_posDual_sub_negDual (c • μ)) (eq_posDual_sub_negDual μ)
          have hv := congrArg (extPosVal g) hbal
          rw [extPosVal_add_right hg (posDual_isPos _) (hp_smul hd (posDual_isPos _)),
              extPosVal_add_right hg (negDual_isPos _) (hp_smul hd (negDual_isPos _)),
              extPosVal_smul_right hg hd (posDual μ),
              extPosVal_smul_right hg hd (negDual μ)] at hv
          linarith }
    (3 * ‖g‖) fun μ => by
      have hp0 := extPosVal_nonneg hg (posDual_isPos μ)
      have hn0 := extPosVal_nonneg hg (negDual_isPos μ)
      have hple : extPosVal g (posDual μ) ≤ ‖μ‖ * ‖g‖ :=
        (extPosVal_le g (posDual μ)).trans
          (mul_le_mul_of_nonneg_right (norm_posDual_le μ) (norm_nonneg g))
      have hnle : extPosVal g (negDual μ) ≤ 2 * ‖μ‖ * ‖g‖ :=
        (extPosVal_le g (negDual μ)).trans
          (mul_le_mul_of_nonneg_right (norm_negDual_le μ) (norm_nonneg g))
      change |extPosVal g (posDual μ) - extPosVal g (negDual μ)| ≤ 3 * ‖g‖ * ‖μ‖
      rw [abs_le]
      constructor <;> nlinarith [norm_nonneg μ, norm_nonneg g]

lemma norm_extOfNonneg_le {Γ : Type u} (g : LInf Γ) (hg : IsNonneg g) :
    ‖extOfNonneg g hg‖ ≤ 3 * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

lemma extOfNonneg_add {Γ : Type u} {g₁ g₂ : LInf Γ} (hg₁ : IsNonneg g₁) (hg₂ : IsNonneg g₂) :
    extOfNonneg (g₁ + g₂) (isNonneg_add hg₁ hg₂) = extOfNonneg g₁ hg₁ + extOfNonneg g₂ hg₂ := by
  ext μ
  change extPosVal (g₁ + g₂) (posDual μ) - extPosVal (g₁ + g₂) (negDual μ) =
    (extPosVal g₁ (posDual μ) - extPosVal g₁ (negDual μ)) +
    (extPosVal g₂ (posDual μ) - extPosVal g₂ (negDual μ))
  rw [extPosVal_add_left hg₁ hg₂ (posDual_isPos μ), extPosVal_add_left hg₁ hg₂ (negDual_isPos μ)]
  ring

lemma extOfNonneg_smul {Γ : Type u} {c : ℝ} (hc : 0 ≤ c) {g : LInf Γ} (hg : IsNonneg g) :
    extOfNonneg (c • g) (isNonneg_smul hc hg) = c • extOfNonneg g hg := by
  ext μ
  change extPosVal (c • g) (posDual μ) - extPosVal (c • g) (negDual μ) =
    c * (extPosVal g (posDual μ) - extPosVal g (negDual μ))
  rw [extPosVal_smul_left hc g (posDual_isPos μ), extPosVal_smul_left hc g (negDual_isPos μ)]
  ring

lemma extOfNonneg_eq_of_eq {Γ : Type u} {g₁ g₂ : LInf Γ} (hg₁ : IsNonneg g₁) (hg₂ : IsNonneg g₂)
    (h : g₁ = g₂) : extOfNonneg g₁ hg₁ = extOfNonneg g₂ hg₂ := by
  subst h; rfl

/-- Bounded linear extension `T : LInf Γ →L[ℝ] (LInfC Γ)**` extending `inclusionInDoubleDual`. -/
noncomputable def extBidual {Γ : Type u} :
    LInf Γ →L[ℝ] ((LInfC Γ →L[ℝ] ℝ) →L[ℝ] ℝ) := by
  refine LinearMap.mkContinuous
    { toFun := fun g =>
        extOfNonneg (posPart g) (posPart_isNonneg g) -
        extOfNonneg (negPart g) (negPart_isNonneg g)
      map_add' := fun g₁ g₂ => by
        have hbal : posPart (g₁ + g₂) + negPart g₁ + negPart g₂ =
            negPart (g₁ + g₂) + posPart g₁ + posPart g₂ := by
          have h0 := eq_posPart_sub_negPart (g₁ + g₂)
          have h1 := eq_posPart_sub_negPart g₁
          have h2 := eq_posPart_sub_negPart g₂
          have hcomb : posPart (g₁ + g₂) - negPart (g₁ + g₂) =
              (posPart g₁ - negPart g₁) + (posPart g₂ - negPart g₂) := by
            rw [← h0, ← h1, ← h2]
          have := congrArg (· + (negPart (g₁ + g₂) + negPart g₁ + negPart g₂)) hcomb
          abel_nf at this ⊢
          exact this
        have heq := extOfNonneg_eq_of_eq
          (isNonneg_add (isNonneg_add (posPart_isNonneg _) (negPart_isNonneg _))
            (negPart_isNonneg _))
          (isNonneg_add (isNonneg_add (negPart_isNonneg _) (posPart_isNonneg _))
            (posPart_isNonneg _)) hbal
        rw [extOfNonneg_add (isNonneg_add (posPart_isNonneg _) (negPart_isNonneg _))
              (negPart_isNonneg _),
            extOfNonneg_add (posPart_isNonneg _) (negPart_isNonneg _),
            extOfNonneg_add (isNonneg_add (negPart_isNonneg _) (posPart_isNonneg _))
              (posPart_isNonneg _),
            extOfNonneg_add (negPart_isNonneg _) (posPart_isNonneg _)] at heq
        ext μ
        have hμ := congrArg (fun F => F μ) heq
        change extOfNonneg (posPart (g₁ + g₂)) (posPart_isNonneg _) μ -
            extOfNonneg (negPart (g₁ + g₂)) (negPart_isNonneg _) μ =
          (extOfNonneg (posPart g₁) (posPart_isNonneg _) μ -
            extOfNonneg (negPart g₁) (negPart_isNonneg _) μ) +
          (extOfNonneg (posPart g₂) (posPart_isNonneg _) μ -
            extOfNonneg (negPart g₂) (negPart_isNonneg _) μ)
        have hμ' : extOfNonneg (posPart (g₁ + g₂)) (posPart_isNonneg _) μ +
            extOfNonneg (negPart g₁) (negPart_isNonneg _) μ +
            extOfNonneg (negPart g₂) (negPart_isNonneg _) μ =
            extOfNonneg (negPart (g₁ + g₂)) (negPart_isNonneg _) μ +
            extOfNonneg (posPart g₁) (posPart_isNonneg _) μ +
            extOfNonneg (posPart g₂) (posPart_isNonneg _) μ := hμ
        linarith
      map_smul' := fun c g => by
        simp only [RingHom.id_apply]
        rcases le_total 0 c with hc | hc
        · have hbal := balance_smul_nonneg
            (eq_posPart_sub_negPart (c • g)) (eq_posPart_sub_negPart g)
          have heq := extOfNonneg_eq_of_eq
            (isNonneg_add (posPart_isNonneg _) (isNonneg_smul hc (negPart_isNonneg _)))
            (isNonneg_add (negPart_isNonneg _) (isNonneg_smul hc (posPart_isNonneg _))) hbal
          rw [extOfNonneg_add (posPart_isNonneg _) (isNonneg_smul hc (negPart_isNonneg _)),
              extOfNonneg_add (negPart_isNonneg _) (isNonneg_smul hc (posPart_isNonneg _)),
              extOfNonneg_smul hc (negPart_isNonneg _),
              extOfNonneg_smul hc (posPart_isNonneg _)] at heq
          ext μ
          have hμ := congrArg (fun F => F μ) heq
          change extOfNonneg (posPart (c • g)) (posPart_isNonneg _) μ -
              extOfNonneg (negPart (c • g)) (negPart_isNonneg _) μ =
            c * (extOfNonneg (posPart g) (posPart_isNonneg _) μ -
              extOfNonneg (negPart g) (negPart_isNonneg _) μ)
          have hμ' : extOfNonneg (posPart (c • g)) (posPart_isNonneg _) μ +
              c * extOfNonneg (negPart g) (negPart_isNonneg _) μ =
              extOfNonneg (negPart (c • g)) (negPart_isNonneg _) μ +
              c * extOfNonneg (posPart g) (posPart_isNonneg _) μ := hμ
          linarith
        · have hd : 0 ≤ -c := neg_nonneg.mpr hc
          have hbal := balance_smul_nonpos
            (eq_posPart_sub_negPart (c • g)) (eq_posPart_sub_negPart g)
          have heq := extOfNonneg_eq_of_eq
            (isNonneg_add (posPart_isNonneg _) (isNonneg_smul hd (posPart_isNonneg _)))
            (isNonneg_add (negPart_isNonneg _) (isNonneg_smul hd (negPart_isNonneg _))) hbal
          rw [extOfNonneg_add (posPart_isNonneg _) (isNonneg_smul hd (posPart_isNonneg _)),
              extOfNonneg_add (negPart_isNonneg _) (isNonneg_smul hd (negPart_isNonneg _)),
              extOfNonneg_smul hd (posPart_isNonneg _),
              extOfNonneg_smul hd (negPart_isNonneg _)] at heq
          ext μ
          have hμ := congrArg (fun F => F μ) heq
          change extOfNonneg (posPart (c • g)) (posPart_isNonneg _) μ -
              extOfNonneg (negPart (c • g)) (negPart_isNonneg _) μ =
            c * (extOfNonneg (posPart g) (posPart_isNonneg _) μ -
              extOfNonneg (negPart g) (negPart_isNonneg _) μ)
          have hμ' : extOfNonneg (posPart (c • g)) (posPart_isNonneg _) μ +
              (-c) * extOfNonneg (posPart g) (posPart_isNonneg _) μ =
              extOfNonneg (negPart (c • g)) (negPart_isNonneg _) μ +
              (-c) * extOfNonneg (negPart g) (negPart_isNonneg _) μ := hμ
          linarith }
    6 fun g => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun μ => ?_
      change |extOfNonneg (posPart g) (posPart_isNonneg g) μ -
          extOfNonneg (negPart g) (negPart_isNonneg g) μ| ≤ 6 * ‖g‖ * ‖μ‖
      have h1 : |extOfNonneg (posPart g) (posPart_isNonneg g) μ| ≤ 3 * ‖g‖ * ‖μ‖ := by
        have ha := (extOfNonneg (posPart g) (posPart_isNonneg g)).le_opNorm μ
        have hb := norm_extOfNonneg_le (posPart g) (posPart_isNonneg g)
        have hc := norm_posPart_le g
        rw [Real.norm_eq_abs] at ha
        nlinarith [norm_nonneg μ]
      have h2 : |extOfNonneg (negPart g) (negPart_isNonneg g) μ| ≤ 3 * ‖g‖ * ‖μ‖ := by
        have ha := (extOfNonneg (negPart g) (negPart_isNonneg g)).le_opNorm μ
        have hb := norm_extOfNonneg_le (negPart g) (negPart_isNonneg g)
        have hc := norm_negPart_le g
        rw [Real.norm_eq_abs] at ha
        nlinarith [norm_nonneg μ]
      calc |extOfNonneg (posPart g) (posPart_isNonneg g) μ -
              extOfNonneg (negPart g) (negPart_isNonneg g) μ|
          ≤ |extOfNonneg (posPart g) (posPart_isNonneg g) μ| +
            |extOfNonneg (negPart g) (negPart_isNonneg g) μ| := abs_sub _ _
        _ ≤ 3 * ‖g‖ * ‖μ‖ + 3 * ‖g‖ * ‖μ‖ := add_le_add h1 h2
        _ = 6 * ‖g‖ * ‖μ‖ := by ring

lemma extBidual_coe {Γ : Type u} (x : LInfC Γ) :
    extBidual x.toLInf = NormedSpace.inclusionInDoubleDual ℝ (LInfC Γ) x := by
  ext μ
  change (extPosVal (posPartC x).toLInf (posDual μ) -
          extPosVal (posPartC x).toLInf (negDual μ)) -
         (extPosVal (negPartC x).toLInf (posDual μ) -
          extPosVal (negPartC x).toLInf (negDual μ)) = μ x
  rw [extPosVal_of_mem (posPartC_isNonneg x) (posDual_isPos μ),
      extPosVal_of_mem (posPartC_isNonneg x) (negDual_isPos μ),
      extPosVal_of_mem (negPartC_isNonneg x) (posDual_isPos μ),
      extPosVal_of_mem (negPartC_isNonneg x) (negDual_isPos μ)]
  have h1 : posDual μ (posPartC x) - negDual μ (posPartC x) = μ (posPartC x) := by
    have := congrArg (fun f => f (posPartC x)) (eq_posDual_sub_negDual μ)
    exact this.symm
  have h2 : posDual μ (negPartC x) - negDual μ (negPartC x) = μ (negPartC x) := by
    have := congrArg (fun f => f (negPartC x)) (eq_posDual_sub_negDual μ)
    exact this.symm
  rw [h1, h2, ← map_sub, ← eq_posPartC_sub_negPartC x]

/-! ### Section 4: Pełczyński–Sudakov (1962) non-complementation of `ℓ_∞^c(Γ)` in `ℓ_∞(Γ)` -/

/-- Any uncountable subset `V ⊆ Γ` partitions into uncountably many pairwise disjoint
uncountable subsets `P α ⊆ V`. -/
lemma exists_uncountable_partition {Γ : Type u} {V : Set Γ} (hV : ¬ V.Countable) :
    ∃ (I : Type u) (_ : ¬ Countable I) (P : I → Set Γ),
      (∀ α, P α ⊆ V) ∧ (∀ α, ¬ (P α).Countable) ∧
      Pairwise (Function.onFun Disjoint P) ∧ (⋃ α, P α) = V := by
  have hInf : Infinite V := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hV (Set.toFinite V).countable
  have hAleph : Cardinal.aleph0 ≤ Cardinal.mk V := Cardinal.aleph0_le_mk V
  have hMul : Cardinal.mk (V × V) = Cardinal.mk V := by
    simp [Cardinal.mk_prod, Cardinal.mul_eq_self hAleph]
  obtain ⟨e⟩ := Cardinal.eq.mp hMul
  have hnotC : ¬ Countable V := by
    intro hc
    exact hV (Set.countable_coe_iff.mp hc)
  refine ⟨V, hnotC, fun α => (Subtype.val : V → Γ) '' { p : V | (e.symm p).1 = α }, ?_, ?_, ?_, ?_⟩
  · intro α x hx
    rcases hx with ⟨p, _, rfl⟩
    exact p.2
  · intro α hC
    apply hnotC
    have hvalInj : Function.Injective (Subtype.val : V → Γ) := Subtype.val_injective
    have hpre : ({ p : V | (e.symm p).1 = α }).Countable := by
      have h1 := hC.preimage_of_injOn hvalInj.injOn
      rwa [Set.preimage_image_eq _ hvalInj] at h1
    have hsub : Countable { p : V | (e.symm p).1 = α } := hpre.to_subtype
    have heq : V ≃ { p : V | (e.symm p).1 = α } :=
      { toFun := fun β => ⟨e (α, β), by simp⟩
        invFun := fun q => (e.symm q.1).2
        left_inv := fun β => by simp
        right_inv := fun ⟨p, hp⟩ => by
          apply Subtype.ext
          dsimp only
          have hpair : (α, (e.symm p).2) = e.symm p := Prod.ext hp.symm rfl
          rw [hpair, Equiv.apply_symm_apply] }
    exact heq.countable_iff.mpr hsub
  · intro α β hab
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have hEq : p = q := Subtype.val_injective hpq.symm
    subst hEq
    exact hab (hp.symm.trans hq)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, p, _, rfl⟩; exact p.2
    · intro hx
      exact ⟨(e.symm ⟨x, hx⟩).1, ⟨x, hx⟩, rfl, rfl⟩

/-- Finite Pełczyński–Sudakov induction: for every `k : ℕ` and every uncountable `V ⊆ Γ`,
there is an uncountable `T ⊆ V` such that every `γ ∈ T` admits `k` pairwise disjoint subsets
`E j ⊆ V` with `(S (indLInf (E j))) γ = 1`. -/
lemma pelczynski_sudakov_ind {Γ : Type u} (S : LInf Γ →L[ℝ] LInfC Γ)
    (hS : ∀ x : LInfC Γ, S x.toLInf = x) :
    ∀ (k : ℕ) (V : Set Γ), ¬ V.Countable →
      ∃ T : Set Γ, T ⊆ V ∧ ¬ T.Countable ∧
        ∀ γ ∈ T, ∃ E : Fin k → Set Γ,
          (∀ j, E j ⊆ V) ∧ Pairwise (Function.onFun Disjoint E) ∧
            ∀ j, (S (indLInf (E j))).toLInf γ = 1 := by
  intro k
  induction k with
  | zero =>
    intro V hV
    exact ⟨V, Subset.rfl, hV, fun _ _ => ⟨Fin.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩⟩
  | succ k ih =>
    intro V hV
    obtain ⟨I, hI, P, hPsub, hPunc, hPdisj, _⟩ := exists_uncountable_partition hV
    have hIH : ∀ α : I, ∃ T : Set Γ, T ⊆ P α ∧ ¬ T.Countable ∧
        ∀ γ ∈ T, ∃ E : Fin k → Set Γ,
          (∀ j, E j ⊆ P α) ∧ Pairwise (Function.onFun Disjoint E) ∧
            ∀ j, (S (indLInf (E j))).toLInf γ = 1 :=
      fun α => ih (P α) (hPunc α)
    choose T hTsub hTunc hTE using hIH
    have hpick : ∀ α : I, ∃ γ ∈ T α, (S (indLInf (P α))).toLInf γ = 0 := by
      intro α
      by_contra hall
      push Not at hall
      exact hTunc α ((S (indLInf (P α))).countable_support.mono fun γ hγ => hall γ hγ)
    choose γ hγT hγP using hpick
    have hγInj : Function.Injective γ := by
      intro α β hab
      by_contra hne
      have h1 : γ α ∈ P α := hTsub α (hγT α)
      have h2 : γ α ∈ P β := hab ▸ hTsub β (hγT β)
      exact Set.disjoint_left.mp (hPdisj hne) h1 h2
    set W : Set Γ := V \ Set.range γ
    set I' : Set I := { α : I | (S (indLInf W)).toLInf (γ α) = 0 }
    have hI'unc : ¬ I'.Countable := by
      intro hI'c
      have hbadC : (I'ᶜ : Set I).Countable := by
        have hsub : γ '' I'ᶜ ⊆ Function.support ((S (indLInf W)).toLInf : Γ → ℝ) := by
          rintro _ ⟨α, hα, rfl⟩
          exact hα
        have himgC : (γ '' I'ᶜ).Countable := (S (indLInf W)).countable_support.mono hsub
        have hpre := himgC.preimage_of_injOn hγInj.injOn
        rwa [Set.preimage_image_eq _ hγInj] at hpre
      have huniv : (Set.univ : Set I).Countable := by
        rw [← Set.union_compl_self I']
        exact hI'c.union hbadC
      exact hI (Set.countable_univ_iff.mp huniv)
    refine ⟨γ '' I', ?_, ?_, ?_⟩
    · rintro _ ⟨α, _, rfl⟩
      exact hPsub α (hTsub α (hγT α))
    · intro hC
      have hpre := hC.preimage_of_injOn hγInj.injOn
      rw [Set.preimage_image_eq _ hγInj] at hpre
      exact hI'unc hpre
    · rintro _ ⟨α, hαI', rfl⟩
      obtain ⟨E, hEsub, hEdisj, hEval⟩ := hTE α (γ α) (hγT α)
      let E' : Fin (k + 1) → Set Γ := Fin.snoc E (W \ P α)
      refine ⟨E', ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [E', Fin.snoc_last]
          exact Set.sdiff_subset.trans Set.sdiff_subset
        · intro i
          simp only [E', Fin.snoc_castSucc]
          exact (hEsub i).trans (hPsub α)
      · intro j₁ j₂
        revert j₁ j₂
        intro j₁
        refine Fin.lastCases ?_ ?_ j₁
        · intro j₂
          refine Fin.lastCases ?_ ?_ j₂
          · intro hne; exact absurd rfl hne
          · intro i _
            change Disjoint (E' (Fin.last k)) (E' i.castSucc)
            simp only [E', Fin.snoc_last, Fin.snoc_castSucc]
            exact Set.disjoint_left.mpr fun x hxW hxE => hxW.2 (hEsub i hxE)
        · intro i₁ j₂
          refine Fin.lastCases ?_ ?_ j₂
          · intro _
            change Disjoint (E' i₁.castSucc) (E' (Fin.last k))
            simp only [E', Fin.snoc_castSucc, Fin.snoc_last]
            exact Set.disjoint_left.mpr fun x hxE hxW => hxW.2 (hEsub i₁ hxE)
          · intro i₂ hne
            change Disjoint (E' i₁.castSucc) (E' i₂.castSucc)
            simp only [E', Fin.snoc_castSucc]
            exact hEdisj fun h => hne (congrArg Fin.castSucc h)
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [E', Fin.snoc_last]
          have hpart : indLInf W = indLInf (P α) - indLInf {γ α} + indLInf (W \ P α) := by
            ext x
            simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, indLInf_apply]
            by_cases hxP : x ∈ P α
            · by_cases hxeq : x = γ α
              · subst hxeq
                have hxW : γ α ∉ W := fun h => h.2 ⟨α, rfl⟩
                simp [Set.indicator, hxP, hxW]
              · have hxW : x ∈ W := by
                  refine ⟨hPsub α hxP, ?_⟩
                  rintro ⟨β, hβ⟩
                  have hαβ : α = β := by
                    by_contra hne
                    exact Set.disjoint_left.mp (hPdisj hne) hxP (hβ ▸ hTsub β (hγT β))
                  subst hαβ
                  exact hxeq hβ.symm
                simp [Set.indicator, hxP, hxW, hxeq]
            · by_cases hxW : x ∈ W
              · have hxeq : x ≠ γ α := fun h => hxP (h ▸ hTsub α (hγT α))
                simp [Set.indicator, hxP, hxW, hxeq]
              · have hxeq : x ≠ γ α := fun h => hxP (h ▸ hTsub α (hγT α))
                simp [Set.indicator, hxP, hxW, hxeq]
          have hSpart : (S (indLInf W)).toLInf (γ α) =
              (S (indLInf (P α))).toLInf (γ α) - (S (indLInf {γ α})).toLInf (γ α) +
              (S (indLInf (W \ P α))).toLInf (γ α) := by
            rw [hpart, map_add, map_sub, LInfC.toLInf_add, LInfC.toLInf_sub,
              lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
          have hsingle : (S (indLInf {γ α})).toLInf (γ α) = 1 := by
            have := hS (singleC (γ α))
            change (S (singleC (γ α)).toLInf).toLInf (γ α) = 1
            rw [this]
            simp [singleC, indLInf_apply, Set.indicator]
          have hW0 : (S (indLInf W)).toLInf (γ α) = 0 := hαI'
          have hP0 : (S (indLInf (P α))).toLInf (γ α) = 0 := hγP α
          linarith
        · intro i
          simp only [E', Fin.snoc_castSucc]
          exact hEval i

/-- Pełczyński–Sudakov (1962): `ℓ_∞^c(Γ)` is never complemented in `ℓ_∞(Γ)` for uncountable `Γ`. -/
theorem no_proj_lInf_to_lInfC {Γ : Type u} [Uncountable Γ]
    (S : LInf Γ →L[ℝ] LInfC Γ) (hS : ∀ x : LInfC Γ, S x.toLInf = x) : False := by
  have huniv : ¬ (Set.univ : Set Γ).Countable := by
    rw [Set.countable_univ_iff]
    exact not_countable
  let k : ℕ := Nat.floor ‖S‖ + 1
  obtain ⟨T, _, hTunc, hTE⟩ := pelczynski_sudakov_ind S hS k Set.univ huniv
  have hTne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hTunc (h ▸ Set.countable_empty)
  obtain ⟨γ, hγT⟩ := hTne
  obtain ⟨E, _, hEdisj, hEval⟩ := hTE γ hγT
  let g : LInf Γ := ∑ j : Fin k, indLInf (E j)
  have hgnorm : ‖g‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun x => ?_
    rw [Real.norm_eq_abs]
    have hgsum : g x = ∑ j : Fin k, (E j).indicator (fun _ => (1 : ℝ)) x := by
      simpa [g, indLInf_apply] using lInf_sum_apply Finset.univ (fun j : Fin k => indLInf (E j)) x
    rw [hgsum]
    by_cases hex : ∃ j : Fin k, x ∈ E j
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsum : ∑ j : Fin k, (E j).indicator (fun _ => (1 : ℝ)) x = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator, hj₀]
        · intro j _ hne
          have hnot : x ∉ E j := fun hj => Set.disjoint_left.mp (hEdisj hne) hj hj₀
          simp [Set.indicator, hnot]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hsum, abs_one]
    · push Not at hex
      have hsum : ∑ j : Fin k, (E j).indicator (fun _ => (1 : ℝ)) x = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Set.indicator, hex j]
      rw [hsum, abs_zero]
      exact zero_le_one
  have hSg : (S g).toLInf γ = (k : ℝ) := by
    have hmap : S g = ∑ j : Fin k, S (indLInf (E j)) := map_sum S _ _
    rw [hmap, LInfC.toLInf_sum, lInf_sum_apply]
    simp [hEval]
  have hbound : (k : ℝ) ≤ ‖S‖ := by
    calc (k : ℝ) = |(S g).toLInf γ| := by
            rw [hSg, abs_of_nonneg (Nat.cast_nonneg k)]
      _ ≤ ‖S g‖ := abs_apply_le_norm (S g).toLInf γ
      _ ≤ ‖S‖ * ‖g‖ := S.le_opNorm g
      _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg S)
      _ = ‖S‖ := mul_one _
  have hlt : ‖S‖ < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one ‖S‖
  linarith

end MO244121

/-- Disproof of `OMA.S_mo_244121.main`: `ℓ_∞^c(ULift.{u} ℝ)` is complemented in its countably
incomplete ultrapower over `ULift.{v} ℕ`, yet is not complemented in its bidual. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244121.main) := by
  intro hmain
  have hQ := hmain (MO244121.LInfC (ULift.{_} ℝ))
    ⟨ULift.{_} ℕ, MO244121.countablyIncompleteUF, MO244121.countablyIncompleteUF_witness,
      MO244121.ultralimProj, MO244121.ultralimProj_const, MO244121.ultralimProj_null⟩
  obtain ⟨Q, hQ_proj⟩ := hQ
  refine MO244121.no_proj_lInf_to_lInfC (Q.comp MO244121.extBidual) fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, MO244121.extBidual_coe, hQ_proj]
