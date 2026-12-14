import OMAStatements.S_mo_362556
import Mathlib

namespace OMA.Mo362556

open scoped Matrix ComplexOrder

private abbrev MulTable (k : ℕ) := Fin k → Fin k → Fin k

private def IsLeftBijective {k : ℕ} (μ : MulTable k) : Prop :=
  ∀ a : Fin k, Function.Bijective (μ a)

private def HomTable (G : Type*) [Group G] {k : ℕ} (μ : MulTable k) : Set (Fin k → G) :=
  {f | ∀ a b : Fin k, f (μ a b) = f a * f b}

/-! ### Step 1: Reduction from bounded finite subgroups to finite multiplication tables -/

private lemma finite_conjugacyClasses_of_homTable_finite_cover
    (G : Type*) [Group G] (m : ℕ)
    (hcov : ∀ (k : ℕ) (μ : MulTable k), 0 < k → IsLeftBijective μ →
      ∃ S : Finset (Fin k → G), ∀ f ∈ HomTable G μ,
        ∃ f₀ ∈ S, ∃ g : G, ∀ i : Fin k, g * f₀ i * g⁻¹ = f i) :
    Finite (Quotient (OMA.S_mo_362556.conjugateSubgroupSetoid G m)) := by
  let Idx := Σ k : Fin (m + 1), {μ : MulTable k.1 // 0 < k.1 ∧ IsLeftBijective μ}
  have : Finite Idx := inferInstance
  let S : (p : Idx) → Finset (Fin p.1.1 → G) :=
    fun p => Classical.choose (hcov p.1.1 p.2.1 p.2.2.1 p.2.2.2)
  have hS : ∀ (p : Idx) (f : Fin p.1.1 → G), f ∈ HomTable G p.2.1 →
      ∃ f₀ ∈ S p, ∃ g : G, ∀ i : Fin p.1.1, g * f₀ i * g⁻¹ = f i :=
    fun p => Classical.choose_spec (hcov p.1.1 p.2.1 p.2.2.1 p.2.2.2)
  let Target := Σ p : Idx, {f₀ : Fin p.1.1 → G // f₀ ∈ S p}
  have : Finite Target := inferInstance
  have hrep : ∀ H : OMA.S_mo_362556.FiniteSubgroupBounded G m,
      ∃ t : Target, ∃ g : G,
        (H.1 : Set G) = Set.range (fun i : Fin t.1.1.1 => g * t.2.1 i * g⁻¹) := by
    intro H
    have : Finite H.1 := H.2.1
    let k : ℕ := Nat.card H.1
    have hk_pos : 0 < k := Nat.card_pos
    have hk_lt : k < m + 1 := Nat.lt_succ_of_le H.2.2
    let e : Fin k ≃ H.1 := (Finite.equivFinOfCardEq rfl).symm
    let μ : MulTable k := fun a b => e.symm (e a * e b)
    have hμ : IsLeftBijective μ := by
      intro a
      change Function.Bijective (fun b => e.symm (e a * e b))
      exact e.symm.bijective.comp ((Equiv.mulLeft (e a)).bijective.comp e.bijective)
    let p : Idx := ⟨⟨k, hk_lt⟩, ⟨μ, hk_pos, hμ⟩⟩
    let f : Fin k → G := fun i => (e i : G)
    have hf : f ∈ HomTable G p.2.1 := by
      intro a b
      show (e (e.symm (e a * e b)) : G) = (e a : G) * (e b : G)
      simp
    obtain ⟨f₀, hf₀, g, hg⟩ := hS p f hf
    refine ⟨⟨p, ⟨f₀, hf₀⟩⟩, g, ?_⟩
    ext x
    constructor
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      simpa [f] using hg (e.symm ⟨x, hx⟩)
    · rintro ⟨i, rfl⟩
      show g * f₀ i * g⁻¹ ∈ H.1
      rw [hg i]
      exact (e i).2
  let Φ : Quotient (OMA.S_mo_362556.conjugateSubgroupSetoid G m) → Target :=
    fun q => Classical.choose (hrep q.out)
  have hΦ_spec : ∀ q, ∃ g : G,
      (q.out.1 : Set G) = Set.range (fun i : Fin (Φ q).1.1.1 => g * (Φ q).2.1 i * g⁻¹) :=
    fun q => Classical.choose_spec (hrep q.out)
  refine Finite.of_injective Φ ?_
  intro q₁ q₂ hEq
  obtain ⟨g₁, hg₁⟩ := hΦ_spec q₁
  obtain ⟨g₂, hg₂⟩ := hΦ_spec q₂
  rw [← hEq] at hg₂
  have hconj : (OMA.S_mo_362556.conjugateSubgroupSetoid G m).r q₁.out q₂.out := by
    refine ⟨g₂ * g₁⁻¹, ?_⟩
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ (q₁.out.1 : Set G) := hy
      rw [hg₁] at hy'
      obtain ⟨i, rfl⟩ := hy'
      have hx' : g₂ * (Φ q₁).2.1 i * g₂⁻¹ ∈ q₂.out.1 := by
        show g₂ * (Φ q₁).2.1 i * g₂⁻¹ ∈ (q₂.out.1 : Set G)
        rw [hg₂]
        exact ⟨i, rfl⟩
      have hgp : (g₂ * g₁⁻¹) * (g₁ * (Φ q₁).2.1 i * g₁⁻¹) * (g₂ * g₁⁻¹)⁻¹ =
          g₂ * (Φ q₁).2.1 i * g₂⁻¹ := by
        group
      simpa only [hgp] using hx'
    · intro hx
      have hx' : x ∈ (q₂.out.1 : Set G) := hx
      rw [hg₂] at hx'
      obtain ⟨i, rfl⟩ := hx'
      refine ⟨g₁ * (Φ q₁).2.1 i * g₁⁻¹, ?_, ?_⟩
      · show g₁ * (Φ q₁).2.1 i * g₁⁻¹ ∈ (q₁.out.1 : Set G)
        rw [hg₁]
        exact ⟨i, rfl⟩
      · group
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound hconj

/-! ### Step 2: Compactness of `HomTable` and finite open subcover reduction -/

private lemma homTable_finite_cover_of_open_rigidity
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [ContinuousMul G]
    {k : ℕ} {μ : MulTable k}
    (hopen : ∀ f₁ ∈ HomTable G μ,
      ∃ U : Set (Fin k → G), IsOpen U ∧ f₁ ∈ U ∧
        ∀ f₂ ∈ HomTable G μ, f₂ ∈ U → ∃ g : G, ∀ i : Fin k, g * f₁ i * g⁻¹ = f₂ i) :
    ∃ S : Finset (Fin k → G), ∀ f ∈ HomTable G μ,
      ∃ f₀ ∈ S, ∃ g : G, ∀ i : Fin k, g * f₀ i * g⁻¹ = f i := by
  have hclosed : IsClosed (HomTable G μ) := by
    have hEq : HomTable G μ = ⋂ a : Fin k, ⋂ b : Fin k, {f : Fin k → G | f (μ a b) = f a * f b} := by
      ext f
      simp [HomTable]
    rw [hEq]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (continuous_apply (μ a b))
      ((continuous_apply a).mul (continuous_apply b))
  have hcompact : IsCompact (HomTable G μ) := hclosed.isCompact
  let U : HomTable G μ → Set (Fin k → G) :=
    fun f₁ => Classical.choose (hopen f₁.1 f₁.2)
  have hU_open : ∀ f₁ : HomTable G μ, IsOpen (U f₁) :=
    fun f₁ => (Classical.choose_spec (hopen f₁.1 f₁.2)).1
  have hU_mem : ∀ f₁ : HomTable G μ, f₁.1 ∈ U f₁ :=
    fun f₁ => (Classical.choose_spec (hopen f₁.1 f₁.2)).2.1
  have hU_conj : ∀ (f₁ : HomTable G μ) (f₂ : Fin k → G),
      f₂ ∈ HomTable G μ → f₂ ∈ U f₁ → ∃ g : G, ∀ i : Fin k, g * f₁.1 i * g⁻¹ = f₂ i :=
    fun f₁ => (Classical.choose_spec (hopen f₁.1 f₁.2)).2.2
  have hcover : HomTable G μ ⊆ ⋃ f₁ : HomTable G μ, U f₁ := by
    intro f hf
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hU_mem ⟨f, hf⟩⟩
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover U hU_open hcover
  classical
  refine ⟨t.image Subtype.val, fun f hf => ?_⟩
  have hf' := ht hf
  simp only [Set.mem_iUnion, exists_prop] at hf'
  obtain ⟨f₁, hf₁t, hfu⟩ := hf'
  obtain ⟨g, hg⟩ := hU_conj f₁ f hf hfu
  exact ⟨f₁.1, Finset.mem_image_of_mem Subtype.val hf₁t, g, hg⟩

/-! ### Step 3: Continuity and compactness of classical matrix groups -/

private lemma continuous_matrix_mul {ι 𝕜 : Type*} [Fintype ι] [TopologicalSpace 𝕜]
    [Semiring 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜] :
    Continuous (fun p : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum Finset.univ fun k _ => ?_
  have h1 : Continuous (fun p : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 => p.1 i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous (fun p : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 => p.2 k j) :=
    (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)
  exact h1.mul h2

private lemma continuous_matrix_conjTranspose {ι 𝕜 : Type*} [TopologicalSpace 𝕜]
    [Star 𝕜] [ContinuousStar 𝕜] :
    Continuous (fun A : Matrix ι ι 𝕜 => Aᴴ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private lemma continuous_matrix_transpose {ι 𝕜 : Type*} [TopologicalSpace 𝕜] :
    Continuous (fun A : Matrix ι ι 𝕜 => Aᵀ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply i).comp (continuous_apply j)

private lemma continuous_matrix_det {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace 𝕜] [CommRing 𝕜] [IsTopologicalRing 𝕜] :
    Continuous (Matrix.det : Matrix ι ι 𝕜 → 𝕜) := by
  have hdet : (Matrix.det : Matrix ι ι 𝕜 → 𝕜) =
      fun A => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i := by
    ext A
    exact Matrix.det_apply A
  rw [hdet]
  refine continuous_finsetSum Finset.univ fun σ _ => ?_
  refine continuous_const_smul _ |>.comp ?_
  refine continuous_finsetProd Finset.univ fun i _ => ?_
  have hEntry : Continuous (fun A : Matrix ι ι 𝕜 => A (σ i) i) :=
    (continuous_apply i).comp (continuous_apply (σ i))
  exact hEntry

private lemma isCompact_unitaryGroup {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] :
    IsCompact (Matrix.unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) := by
  have hsub : (Matrix.unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) ⊆
      Set.univ.pi (fun _ : ι => Set.univ.pi (fun _ : ι => Metric.closedBall (0 : 𝕜) 1)) := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : Aᴴ * A = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp hA
      simpa [Matrix.star_eq_conjTranspose] using h
    have hjj : (Aᴴ * A) j j = (1 : 𝕜) := by
      simpa using congr_fun (congr_fun hmul j) j
    have hre : ∑ k : ι, ‖A k j‖ ^ 2 = (1 : ℝ) := by
      have h := congr_arg RCLike.re hjj
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, RCLike.one_re] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hle : ‖A i j‖ ^ 2 ≤ 1 := by
      rw [← hre]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖A k j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j)]
  have hclosed : IsClosed (Matrix.unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) := by
    have hEq : (Matrix.unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) =
        {A : Matrix ι ι 𝕜 | Aᴴ * A = 1} := by
      ext A
      simp [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    rw [hEq]
    exact isClosed_eq
      (continuous_matrix_mul.comp (continuous_matrix_conjTranspose.prodMk continuous_id))
      continuous_const
  have hbox : IsCompact
      (Set.univ.pi (fun _ : ι => Set.univ.pi (fun _ : ι => Metric.closedBall (0 : 𝕜) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : 𝕜) 1
  exact hbox.of_isClosed_subset hclosed hsub

private lemma compactSpace_specialUnitaryGroup {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] :
    CompactSpace (Matrix.specialUnitaryGroup ι 𝕜) := by
  rw [← isCompact_univ_iff]
  have hsub : (Matrix.specialUnitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) ⊆
      (Matrix.unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) := fun _ h => h.1
  have hclosed : IsClosed (Matrix.specialUnitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) := by
    have hEq : (Matrix.specialUnitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) =
        (Matrix.unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) ∩ {A : Matrix ι ι 𝕜 | A.det = 1} := by
      ext A
      exact Matrix.mem_specialUnitaryGroup_iff
    rw [hEq]
    exact isCompact_unitaryGroup.isClosed.inter (isClosed_eq continuous_matrix_det continuous_const)
  have hcomp : IsCompact (Matrix.specialUnitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)) :=
    isCompact_unitaryGroup.of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp |>.isCompact_univ

private lemma continuousMul_specialUnitaryGroup {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] : ContinuousMul (Matrix.specialUnitaryGroup ι 𝕜) := by
  constructor
  refine continuous_induced_rng.mpr ?_
  exact continuous_matrix_mul.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

private lemma compactSpace_unitaryGroup {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] :
    CompactSpace (Matrix.unitaryGroup ι 𝕜) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

private lemma continuousMul_unitaryGroup {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] :
    ContinuousMul (Matrix.unitaryGroup ι 𝕜) := by
  constructor
  refine continuous_induced_rng.mpr ?_
  exact continuous_matrix_mul.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

private lemma compactSpace_compactSymplecticGroup (n : ℕ) :
    CompactSpace (OMA.S_mo_362556.compactSymplecticGroup n) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) := compactSpace_unitaryGroup
  have hclosed : IsClosed
      (OMA.S_mo_362556.compactSymplecticGroup n : Set (Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ)) := by
    have hEq :
        (OMA.S_mo_362556.compactSymplecticGroup n : Set (Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ)) =
          {A : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ |
            (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Matrix.J (Fin n) ℂ *
              (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᵀ = Matrix.J (Fin n) ℂ} := by
      ext A
      rfl
    rw [hEq]
    have h1 : Continuous (fun A : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ =>
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Matrix.J (Fin n) ℂ) :=
      continuous_matrix_mul.comp (continuous_subtype_val.prodMk continuous_const)
    have h2 : Continuous (fun A : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ =>
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᵀ) :=
      continuous_matrix_transpose.comp continuous_subtype_val
    exact isClosed_eq (continuous_matrix_mul.comp (h1.prodMk h2)) continuous_const
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private lemma continuousMul_compactSymplecticGroup (n : ℕ) :
    ContinuousMul (OMA.S_mo_362556.compactSymplecticGroup n) := by
  have : ContinuousMul (Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) := continuousMul_unitaryGroup
  constructor
  refine continuous_induced_rng.mpr ?_
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

/-! ### Step 4: Polar decomposition via real polynomial functional calculus -/

private lemma aeval_mem_subalgebra {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) {x : A} (hx : x ∈ S) (p : Polynomial R) :
    Polynomial.aeval x p ∈ S := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro r
    rw [Polynomial.aeval_C]
    exact S.algebraMap_mem r
  · intro p q hp hq
    rw [map_add]
    exact S.add_mem hp hq
  · intro k r hk
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact S.mul_mem hk hx

private lemma aeval_conj_diagonal {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (U : Matrix.unitaryGroup ι 𝕜) (d : ι → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval ((U : Matrix ι ι 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ d) * star (U : Matrix ι ι 𝕜)) p =
      (U : Matrix ι ι 𝕜) * Matrix.diagonal (fun i => RCLike.ofReal (p.eval (d i))) * star (U : Matrix ι ι 𝕜) := by
  have hU1 : star (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜) = 1 := U.2.1
  have hU2 : (U : Matrix ι ι 𝕜) * star (U : Matrix ι ι 𝕜) = 1 := U.2.2
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro r
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [Polynomial.eval_C]
    have hdiag : Matrix.diagonal (fun _ : ι => (RCLike.ofReal r : 𝕜)) = r • (1 : Matrix ι ι 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [RCLike.real_smul_eq_coe_mul]
      · simp [Matrix.diagonal_apply_ne, hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
  · intro p q hp hq
    rw [map_add, hp, hq]
    have hdiag : Matrix.diagonal (fun i => RCLike.ofReal ((p + q).eval (d i)) : ι → 𝕜) =
        Matrix.diagonal (fun i => RCLike.ofReal (p.eval (d i))) +
          Matrix.diagonal (fun i => RCLike.ofReal (q.eval (d i))) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Polynomial.eval_add]
      · simp [Matrix.diagonal_apply_ne, hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  · intro k r hk
    rw [pow_succ, ← mul_assoc, map_mul, hk, Polynomial.aeval_X]
    have hprod :
        ((U : Matrix ι ι 𝕜) * Matrix.diagonal (fun i => RCLike.ofReal ((Polynomial.C r * Polynomial.X ^ k).eval (d i))) *
            star (U : Matrix ι ι 𝕜)) *
          ((U : Matrix ι ι 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ d) * star (U : Matrix ι ι 𝕜)) =
        (U : Matrix ι ι 𝕜) *
          (Matrix.diagonal (fun i => RCLike.ofReal ((Polynomial.C r * Polynomial.X ^ k).eval (d i))) *
            Matrix.diagonal (RCLike.ofReal ∘ d)) * star (U : Matrix ι ι 𝕜) := by
      calc
        _ = (U : Matrix ι ι 𝕜) * Matrix.diagonal (fun i => RCLike.ofReal ((Polynomial.C r * Polynomial.X ^ k).eval (d i))) *
              ((star (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)) *
                (Matrix.diagonal (RCLike.ofReal ∘ d) * star (U : Matrix ι ι 𝕜))) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hU1, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.diagonal_mul_diagonal]
    congr 2
    ext i
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]

private lemma commute_aeval_real {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {B M : Matrix ι ι 𝕜} (hBM : B * M = M * B) (p : Polynomial ℝ) :
    B * Polynomial.aeval M p = Polynomial.aeval M p * B := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro r
    simp [Algebra.algebraMap_eq_smul_one]
  · intro p q hp hq
    rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  · intro k r hk
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    calc
      B * (Polynomial.aeval M (Polynomial.C r * Polynomial.X ^ k) * M)
          = (B * Polynomial.aeval M (Polynomial.C r * Polynomial.X ^ k)) * M := by rw [Matrix.mul_assoc]
      _ = (Polynomial.aeval M (Polynomial.C r * Polynomial.X ^ k) * B) * M := by rw [hk]
      _ = Polynomial.aeval M (Polynomial.C r * Polynomial.X ^ k) * (B * M) := by rw [Matrix.mul_assoc]
      _ = Polynomial.aeval M (Polynomial.C r * Polynomial.X ^ k) * (M * B) := by rw [hBM]
      _ = (Polynomial.aeval M (Polynomial.C r * Polynomial.X ^ k) * M) * B := by rw [Matrix.mul_assoc]

private lemma polar_factor_exists {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) (hA : IsUnit A.det) :
    ∃ p : Polynomial ℝ,
      let Q : Matrix ι ι 𝕜 := Polynomial.aeval (Aᴴ * A) p
      (A * Q) ∈ Matrix.unitaryGroup ι 𝕜 ∧
      (∀ B C : Matrix ι ι 𝕜, C * A = A * B →
        B ∈ Matrix.unitaryGroup ι 𝕜 → C ∈ Matrix.unitaryGroup ι 𝕜 →
        C * (A * Q) = (A * Q) * B) ∧
      (Q = (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => RCLike.ofReal (Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i))⁻¹) *
        star (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary.1) ∧
      (∀ i : ι, 0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i) := by
  let M : Matrix ι ι 𝕜 := Aᴴ * A
  let hM : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hM_pos : M.PosDef :=
    Matrix.PosDef.conjTranspose_mul_self A
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hA))
  have heig_pos : ∀ i : ι, 0 < hM.eigenvalues i := fun i => hM_pos.eigenvalues_pos i
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ,
      ∀ i : ι, p.eval (hM.eigenvalues i) = (Real.sqrt (hM.eigenvalues i))⁻¹ := by
    exact (Polynomial.exists_eval_eq_iff hM.eigenvalues
      (fun i => (Real.sqrt (hM.eigenvalues i))⁻¹)).mpr (fun _ _ h => by rw [h])
  refine ⟨p, ?_⟩
  let Q : Matrix ι ι 𝕜 := Polynomial.aeval M p
  let U := hM.eigenvectorUnitary
  have hM_spec : M = (U : Matrix ι ι 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star (U : Matrix ι ι 𝕜) := by
    simpa [Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hQ_eq : Q = (U : Matrix ι ι 𝕜) *
      Matrix.diagonal (fun i => RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹) *
      star (U : Matrix ι ι 𝕜) := by
    show Polynomial.aeval M p = _
    conv_lhs => rw [hM_spec]
    rw [aeval_conj_diagonal]
    have hfun : (fun i => (RCLike.ofReal (p.eval (hM.eigenvalues i)) : 𝕜)) =
        (fun i => RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹) := by
      ext i
      rw [hp i]
    rw [hfun]
  have hQ_herm : Qᴴ = Q := by
    rw [hQ_eq]
    simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    have hst : star (fun i : ι => (RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹ : 𝕜)) =
        fun i : ι => (RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹ : 𝕜) := by
      ext i
      simp [Pi.star_apply]
    rw [hst]
  have hQMQ : Q * M * Q = 1 := by
    have hU1 : star (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜) = 1 := U.2.1
    have hU2 : (U : Matrix ι ι 𝕜) * star (U : Matrix ι ι 𝕜) = 1 := U.2.2
    rw [hQ_eq]
    conv_lhs =>
      arg 1
      arg 2
      rw [hM_spec]
    have h1 :
        ((U : Matrix ι ι 𝕜) * Matrix.diagonal (fun i => RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹) *
            star (U : Matrix ι ι 𝕜)) *
          ((U : Matrix ι ι 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star (U : Matrix ι ι 𝕜)) *
          ((U : Matrix ι ι 𝕜) * Matrix.diagonal (fun i => RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹) *
            star (U : Matrix ι ι 𝕜)) =
        (U : Matrix ι ι 𝕜) *
          (Matrix.diagonal (fun i => RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹) *
            Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
            Matrix.diagonal (fun i => RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹)) *
          star (U : Matrix ι ι 𝕜) := by
      calc
        _ = (U : Matrix ι ι 𝕜) * Matrix.diagonal (fun i => RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹) *
              (star (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)) *
              Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
              (star (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)) *
              Matrix.diagonal (fun i => RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹) *
              star (U : Matrix ι ι 𝕜) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hU1]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag1 :
        Matrix.diagonal (fun i =>
          (RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹ : 𝕜) *
            (RCLike.ofReal ∘ hM.eigenvalues) i *
            (RCLike.ofReal (Real.sqrt (hM.eigenvalues i))⁻¹ : 𝕜)) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1
      ext i
      simp only [Function.comp_apply, ← map_mul]
      have hpos : 0 < hM.eigenvalues i := heig_pos i
      have hsq : Real.sqrt (hM.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hr : (Real.sqrt (hM.eigenvalues i))⁻¹ * hM.eigenvalues i * (Real.sqrt (hM.eigenvalues i))⁻¹ = 1 := by
        field_simp [hsq]
        exact (Real.sq_sqrt hpos.le).symm
      rw [hr, map_one]
    rw [hdiag1, Matrix.mul_one, hU2]
  refine ⟨?_, ?_, hQ_eq, heig_pos⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hQ_herm]
    simpa [M, Matrix.mul_assoc] using hQMQ
  · intro B C hCAB hB hC
    have hB2 : B * Bᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hB.2
    have hC1 : Cᴴ * C = 1 := by simpa [Matrix.star_eq_conjTranspose] using hC.1
    have hA_conj : Aᴴ * C = B * Aᴴ := by
      have h1 : Aᴴ * Cᴴ = Bᴴ * Aᴴ := by
        have := congr_arg Matrix.conjTranspose hCAB
        simpa [Matrix.conjTranspose_mul] using this
      calc
        Aᴴ * C = B * (Bᴴ * Aᴴ) * C := by rw [← Matrix.mul_assoc, hB2, Matrix.one_mul]
        _ = B * (Aᴴ * Cᴴ) * C := by rw [h1]
        _ = B * Aᴴ * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
        _ = B * Aᴴ := by rw [hC1, Matrix.mul_one]
    have hBM : B * M = M * B := by
      calc
        B * (Aᴴ * A) = (B * Aᴴ) * A := by rw [Matrix.mul_assoc]
        _ = (Aᴴ * C) * A := by rw [← hA_conj]
        _ = Aᴴ * (C * A) := by rw [Matrix.mul_assoc]
        _ = Aᴴ * (A * B) := by rw [hCAB]
        _ = (Aᴴ * A) * B := by rw [Matrix.mul_assoc]
    have hBQ : B * Q = Q * B := commute_aeval_real hBM p
    calc
      C * (A * Q) = (C * A) * Q := by rw [Matrix.mul_assoc]
      _ = (A * B) * Q := by rw [hCAB]
      _ = A * (B * Q) := by rw [Matrix.mul_assoc]
      _ = A * (Q * B) := by rw [hBQ]
      _ = (A * Q) * B := by rw [Matrix.mul_assoc]

/-! ### Step 5: Averaging operator for finite multiplication tables -/

private noncomputable def avgMat {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {k : ℕ}
    (f₁ f₂ : Fin k → Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  ((k : ℝ)⁻¹ : ℝ) • ∑ i : Fin k, f₂ i * (f₁ i)ᴴ

private lemma avgMat_self {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {k : ℕ} (hk : 0 < k) (f : Fin k → Matrix ι ι 𝕜)
    (hf : ∀ i, f i ∈ Matrix.unitaryGroup ι 𝕜) :
    avgMat f f = 1 := by
  unfold avgMat
  have hsum : ∑ i : Fin k, f i * (f i)ᴴ = (k : ℝ) • (1 : Matrix ι ι 𝕜) := by
    have hterm : ∀ i : Fin k, f i * (f i)ᴴ = 1 := fun i => by
      simpa [Matrix.star_eq_conjTranspose] using (hf i).2
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)), one_smul]

private lemma avgMat_intertwine {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {k : ℕ} {μ : MulTable k} (hμ : IsLeftBijective μ)
    (f₁ f₂ : Fin k → Matrix ι ι 𝕜)
    (hu₁ : ∀ i, f₁ i ∈ Matrix.unitaryGroup ι 𝕜)
    (hm₁ : ∀ a b, f₁ (μ a b) = f₁ a * f₁ b)
    (hm₂ : ∀ a b, f₂ (μ a b) = f₂ a * f₂ b) :
    ∀ j : Fin k, f₂ j * avgMat f₁ f₂ = avgMat f₁ f₂ * f₁ j := by
  intro j
  have hstep : f₂ j * avgMat f₁ f₂ * (f₁ j)ᴴ = avgMat f₁ f₂ := by
    unfold avgMat
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    have hre : ∀ i : Fin k, f₂ j * (f₂ i * (f₁ i)ᴴ) * (f₁ j)ᴴ = f₂ (μ j i) * (f₁ (μ j i))ᴴ := by
      intro i
      rw [hm₂ j i, hm₁ j i, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hre]
    exact Fintype.sum_bijective (μ j) (hμ j) _ _ (fun _ => rfl)
  have hu : (f₁ j)ᴴ * f₁ j = 1 := by simpa [Matrix.star_eq_conjTranspose] using (hu₁ j).1
  calc
    f₂ j * avgMat f₁ f₂ = f₂ j * avgMat f₁ f₂ * ((f₁ j)ᴴ * f₁ j) := by rw [hu, Matrix.mul_one]
    _ = (f₂ j * avgMat f₁ f₂ * (f₁ j)ᴴ) * f₁ j := by simp only [Matrix.mul_assoc]
    _ = avgMat f₁ f₂ * f₁ j := by rw [hstep]

private lemma continuous_avgMat {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {k : ℕ}
    {G : Type*} [TopologicalSpace G] (coeM : G → Matrix ι ι 𝕜) (hcoe : Continuous coeM)
    (f₁ : Fin k → G) :
    Continuous (fun f₂ : Fin k → G => avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₂ i))) := by
  unfold avgMat
  refine continuous_const_smul ((k : ℝ)⁻¹) |>.comp ?_
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact continuous_matrix_mul.comp ((hcoe.comp (continuous_apply i)).prodMk continuous_const)

/-! ### Step 6: Real star-subalgebra for compact symplectic matrices `Sp(n)` -/

private lemma matrix_map_conj_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma matrix_map_conj_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private def sympRealSubalgebra (n : ℕ) :
    Subalgebra ℝ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) where
  carrier := {A | A * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * A.map (starRingEnd ℂ)}
  mul_mem' {A B} hA hB := by
    change A * B * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * (A * B).map (starRingEnd ℂ)
    rw [matrix_map_conj_mul, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  one_mem' := by
    change 1 * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).map (starRingEnd ℂ)
    rw [matrix_map_conj_one, Matrix.one_mul, Matrix.mul_one]
  add_mem' {A B} hA hB := by
    change (A + B) * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * (A + B).map (starRingEnd ℂ)
    have hadd : (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
      ext i j; simp
    rw [Matrix.add_mul, hA, hB, hadd, Matrix.mul_add]
  zero_mem' := by
    change 0 * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).map (starRingEnd ℂ)
    simp
  algebraMap_mem' r := by
    change algebraMap ℝ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) r * Matrix.J (Fin n) ℂ =
      Matrix.J (Fin n) ℂ * (algebraMap ℝ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) r).map (starRingEnd ℂ)
    have hmap : (algebraMap ℝ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) r).map (starRingEnd ℂ) =
        algebraMap ℝ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) r := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]
      · simp [Algebra.algebraMap_eq_smul_one, hij]
    rw [hmap, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma conjTranspose_mem_sympRealSubalgebra {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA : A ∈ sympRealSubalgebra n) :
    Aᴴ ∈ sympRealSubalgebra n := by
  change Aᴴ * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * Aᴴ.map (starRingEnd ℂ)
  have hJ_conj : (Matrix.J (Fin n) ℂ)ᴴ = -Matrix.J (Fin n) ℂ := by
    have h1 : (Matrix.J (Fin n) ℂ)ᴴ = ((Matrix.J (Fin n) ℂ).map (starRingEnd ℂ))ᵀ := by
      ext i j; rfl
    rw [h1, Matrix.map_J, Matrix.J_transpose]
  have hmap_conj : (A.map (starRingEnd ℂ))ᴴ = Aᴴ.map (starRingEnd ℂ) := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have h1 : (Matrix.J (Fin n) ℂ)ᴴ * Aᴴ = (A.map (starRingEnd ℂ))ᴴ * (Matrix.J (Fin n) ℂ)ᴴ := by
    have := congr_arg Matrix.conjTranspose hA
    simpa [Matrix.conjTranspose_mul] using this
  rw [hJ_conj, hmap_conj, Matrix.neg_mul, Matrix.mul_neg] at h1
  have h2 : Matrix.J (Fin n) ℂ * Aᴴ = Aᴴ.map (starRingEnd ℂ) * Matrix.J (Fin n) ℂ := neg_inj.mp h1
  have hJ2 : Matrix.J (Fin n) ℂ * Matrix.J (Fin n) ℂ = -1 := Matrix.J_squared (Fin n) ℂ
  calc
    Aᴴ * Matrix.J (Fin n) ℂ = -((-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Aᴴ * Matrix.J (Fin n) ℂ) := by
      simp
    _ = -(Matrix.J (Fin n) ℂ * (Matrix.J (Fin n) ℂ * Aᴴ) * Matrix.J (Fin n) ℂ) := by
      rw [← hJ2]
      simp only [Matrix.mul_assoc]
    _ = -(Matrix.J (Fin n) ℂ * (Aᴴ.map (starRingEnd ℂ) * Matrix.J (Fin n) ℂ) * Matrix.J (Fin n) ℂ) := by
      rw [h2]
    _ = -(Matrix.J (Fin n) ℂ * Aᴴ.map (starRingEnd ℂ) * (Matrix.J (Fin n) ℂ * Matrix.J (Fin n) ℂ)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.J (Fin n) ℂ * Aᴴ.map (starRingEnd ℂ) := by
      rw [hJ2]
      simp

private lemma mem_symplecticGroup_iff_mem_sympRealSubalgebra {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hU : A ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) :
    A ∈ Matrix.symplecticGroup (Fin n) ℂ ↔ A ∈ sympRealSubalgebra n := by
  have h1 : Aᵀ * A.map (starRingEnd ℂ) = 1 := by
    have h := congr_arg (Matrix.map · (starRingEnd ℂ)) (show Aᴴ * A = 1 by simpa [Matrix.star_eq_conjTranspose] using hU.1)
    rw [matrix_map_conj_mul, matrix_map_conj_one] at h
    have hA : Aᴴ.map (starRingEnd ℂ) = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rwa [hA] at h
  have h2 : A.map (starRingEnd ℂ) * Aᵀ = 1 := by
    have h := congr_arg (Matrix.map · (starRingEnd ℂ)) (show A * Aᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using hU.2)
    rw [matrix_map_conj_mul, matrix_map_conj_one] at h
    have hA : Aᴴ.map (starRingEnd ℂ) = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rwa [hA] at h
  rw [SymplecticGroup.mem_iff]
  change A * Matrix.J (Fin n) ℂ * Aᵀ = Matrix.J (Fin n) ℂ ↔
    A * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * A.map (starRingEnd ℂ)
  constructor
  · intro h
    calc
      A * Matrix.J (Fin n) ℂ = A * Matrix.J (Fin n) ℂ * (Aᵀ * A.map (starRingEnd ℂ)) := by
        rw [h1, Matrix.mul_one]
      _ = (A * Matrix.J (Fin n) ℂ * Aᵀ) * A.map (starRingEnd ℂ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.J (Fin n) ℂ * A.map (starRingEnd ℂ) := by rw [h]
  · intro h
    calc
      A * Matrix.J (Fin n) ℂ * Aᵀ = (Matrix.J (Fin n) ℂ * A.map (starRingEnd ℂ)) * Aᵀ := by rw [h]
      _ = Matrix.J (Fin n) ℂ * (A.map (starRingEnd ℂ) * Aᵀ) := by rw [Matrix.mul_assoc]
      _ = Matrix.J (Fin n) ℂ := by rw [h2, Matrix.mul_one]

/-! ### Step 7: Finiteness for `SO(n)`, `SU(n)`, and `Sp(n)` -/

private lemma finite_SO (n m : ℕ) :
    Finite (Quotient (OMA.S_mo_362556.conjugateSubgroupSetoid (Matrix.specialOrthogonalGroup (Fin n) ℝ) m)) := by
  let _ : CompactSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) := compactSpace_specialUnitaryGroup
  let _ : ContinuousMul (Matrix.specialOrthogonalGroup (Fin n) ℝ) := continuousMul_specialUnitaryGroup
  refine finite_conjugacyClasses_of_homTable_finite_cover _ m fun k μ hk hμ => ?_
  refine homTable_finite_cover_of_open_rigidity fun f₁ hf₁ => ?_
  let coeM : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := Subtype.val
  let U : Set (Fin k → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
    {f₂ | 0 < (avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₂ i))).det}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_Ioi.preimage (continuous_matrix_det.comp (continuous_avgMat coeM continuous_subtype_val f₁))
  · show 0 < (avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₁ i))).det
    rw [avgMat_self hk (fun i => coeM (f₁ i)) (fun i => (f₁ i).2.1), Matrix.det_one]
    exact zero_lt_one
  · intro f₂ hf₂ hf₂U
    let A := avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₂ i))
    have hAdet_pos : 0 < A.det := hf₂U
    have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hAdet_pos)
    obtain ⟨p, hW_unit, hW_inter, hQ_eq, heig_pos⟩ := polar_factor_exists A hA_unit
    let Q : Matrix (Fin n) (Fin n) ℝ := Polynomial.aeval (Aᴴ * A) p
    let W : Matrix (Fin n) (Fin n) ℝ := A * Q
    have hQ_det_pos : 0 < Q.det := by
      let hM := Matrix.isHermitian_conjTranspose_mul_self A
      let U_eig := hM.eigenvectorUnitary
      dsimp only [Q]
      rw [hQ_eq]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, U_eig.2.2,
        Matrix.det_one, one_mul, Matrix.det_diagonal]
      exact Finset.prod_pos fun i _ => inv_pos.mpr (Real.sqrt_pos.mpr (heig_pos i))
    have hW_det_pos : 0 < W.det := by
      show 0 < (A * Q).det
      rw [Matrix.det_mul]
      exact mul_pos hAdet_pos hQ_det_pos
    have hW_det_sq : W.det * W.det = 1 := by
      have hWTW : Wᵀ * W = 1 := by
        have h1 : star W * W = 1 := hW_unit.1
        simpa [Matrix.star_eq_conjTranspose] using h1
      have h := congr_arg Matrix.det hWTW
      simpa [Matrix.det_mul, Matrix.det_transpose] using h
    have hW_det : W.det = 1 := by nlinarith
    let g : Matrix.specialOrthogonalGroup (Fin n) ℝ := ⟨W, hW_unit, hW_det⟩
    refine ⟨g, fun i => ?_⟩
    have hint : coeM (f₂ i) * A = A * coeM (f₁ i) :=
      avgMat_intertwine hμ (fun j => coeM (f₁ j)) (fun j => coeM (f₂ j))
        (fun j => (f₁ j).2.1)
        (fun a b => by simpa [coeM] using congr_arg Subtype.val (hf₁ a b))
        (fun a b => by simpa [coeM] using congr_arg Subtype.val (hf₂ a b)) i
    have hCW : coeM (f₂ i) * W = W * coeM (f₁ i) :=
      hW_inter (coeM (f₁ i)) (coeM (f₂ i)) hint (f₁ i).2.1 (f₂ i).2.1
    apply Subtype.ext
    show W * coeM (f₁ i) * star W = coeM (f₂ i)
    rw [← hCW, Matrix.mul_assoc, hW_unit.2, Matrix.mul_one]

private lemma finite_SU (n m : ℕ) :
    Finite (Quotient (OMA.S_mo_362556.conjugateSubgroupSetoid (Matrix.specialUnitaryGroup (Fin n) ℂ) m)) := by
  let _ : CompactSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) := compactSpace_specialUnitaryGroup
  let _ : ContinuousMul (Matrix.specialUnitaryGroup (Fin n) ℂ) := continuousMul_specialUnitaryGroup
  refine finite_conjugacyClasses_of_homTable_finite_cover _ m fun k μ hk hμ => ?_
  refine homTable_finite_cover_of_open_rigidity fun f₁ hf₁ => ?_
  let coeM : Matrix.specialUnitaryGroup (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := Subtype.val
  let U : Set (Fin k → Matrix.specialUnitaryGroup (Fin n) ℂ) :=
    {f₂ | (avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₂ i))).det ≠ 0}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_compl_singleton.preimage
      (continuous_matrix_det.comp (continuous_avgMat coeM continuous_subtype_val f₁))
  · show (avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₁ i))).det ≠ 0
    rw [avgMat_self hk (fun i => coeM (f₁ i)) (fun i => (f₁ i).2.1), Matrix.det_one]
    exact one_ne_zero
  · intro f₂ hf₂ hf₂U
    let A := avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₂ i))
    have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hf₂U
    obtain ⟨p, hW_unit, hW_inter, _, _⟩ := polar_factor_exists A hA_unit
    let W : Matrix (Fin n) (Fin n) ℂ := A * Polynomial.aeval (Aᴴ * A) p
    have hW_conj : ∀ i : Fin k, coeM (f₂ i) * W = W * coeM (f₁ i) := fun i => by
      have hint : coeM (f₂ i) * A = A * coeM (f₁ i) :=
        avgMat_intertwine hμ (fun j => coeM (f₁ j)) (fun j => coeM (f₂ j))
          (fun j => (f₁ j).2.1)
          (fun a b => by simpa [coeM] using congr_arg Subtype.val (hf₁ a b))
          (fun a b => by simpa [coeM] using congr_arg Subtype.val (hf₂ a b)) i
      exact hW_inter (coeM (f₁ i)) (coeM (f₂ i)) hint (f₁ i).2.1 (f₂ i).2.1
    by_cases hn : n = 0
    · subst hn
      have hW_det : W.det = 1 := by simp [Matrix.det_isEmpty]
      let g : Matrix.specialUnitaryGroup (Fin 0) ℂ := ⟨W, hW_unit, hW_det⟩
      refine ⟨g, fun i => ?_⟩
      apply Subtype.ext
      show W * coeM (f₁ i) * star W = coeM (f₂ i)
      rw [← hW_conj i, Matrix.mul_assoc, hW_unit.2, Matrix.mul_one]
    · have hdet_unit : W.det ∈ unitary ℂ := Matrix.det_of_mem_unitary hW_unit
      have hdet_norm : ‖W.det‖ = 1 := by
        have h1 : Complex.normSq W.det = 1 := by
          have h := hdet_unit.1
          rw [Complex.star_def, mul_comm, Complex.mul_conj] at h
          exact_mod_cast h
        rw [Complex.norm_def, h1, Real.sqrt_one]
      let θ : ℝ := Complex.arg W.det
      let c : ℂ := Complex.exp (((-(θ / (n : ℝ)) : ℝ) : ℂ) * Complex.I)
      have hc_norm : ‖c‖ = 1 := by
        simpa [c] using Complex.norm_exp_ofReal_mul_I (-(θ / (n : ℝ)))
      have hc_star : star c * c = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
        simp
      have hc_pow : c ^ n * W.det = 1 := by
        have hcn : c ^ n = Complex.exp (-(θ * Complex.I)) := by
          dsimp only [c]
          rw [← Complex.exp_nat_mul]
          congr 1
          have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          push_cast
          field_simp [hn']
        have hWexp : Complex.exp (θ * Complex.I) = W.det := by
          have := Complex.norm_mul_exp_arg_mul_I W.det
          simpa [θ, hdet_norm] using this
        rw [hcn, Complex.exp_neg, hWexp]
        exact inv_mul_cancel₀ (by intro h; simp [h] at hdet_norm)
      let W' : Matrix (Fin n) (Fin n) ℂ := c • W
      have hW'_unit : W' ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        show star (c • W) * (c • W) = 1
        rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_star, one_smul]
        exact hW_unit.1
      have hW'_det : W'.det = 1 := by
        show (c • W).det = 1
        rw [Matrix.det_smul, Fintype.card_fin]
        exact hc_pow
      let g : Matrix.specialUnitaryGroup (Fin n) ℂ := ⟨W', hW'_unit, hW'_det⟩
      refine ⟨g, fun i => ?_⟩
      apply Subtype.ext
      show W' * coeM (f₁ i) * star W' = coeM (f₂ i)
      have hCW' : coeM (f₂ i) * W' = W' * coeM (f₁ i) := by
        dsimp only [W']
        rw [Matrix.mul_smul, Matrix.smul_mul, hW_conj i]
      rw [← hCW', Matrix.mul_assoc, hW'_unit.2, Matrix.mul_one]

private lemma finite_Sp (n m : ℕ) :
    Finite (Quotient (OMA.S_mo_362556.conjugateSubgroupSetoid (OMA.S_mo_362556.compactSymplecticGroup n) m)) := by
  let _ : CompactSpace (OMA.S_mo_362556.compactSymplecticGroup n) := compactSpace_compactSymplecticGroup n
  let _ : ContinuousMul (OMA.S_mo_362556.compactSymplecticGroup n) := continuousMul_compactSymplecticGroup n
  refine finite_conjugacyClasses_of_homTable_finite_cover _ m fun k μ hk hμ => ?_
  refine homTable_finite_cover_of_open_rigidity fun f₁ hf₁ => ?_
  let coeM : OMA.S_mo_362556.compactSymplecticGroup n →
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fun x => x.1.1
  have hcoe_cont : Continuous coeM := continuous_subtype_val.comp continuous_subtype_val
  let U : Set (Fin k → OMA.S_mo_362556.compactSymplecticGroup n) :=
    {f₂ | (avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₂ i))).det ≠ 0}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_compl_singleton.preimage
      (continuous_matrix_det.comp (continuous_avgMat coeM hcoe_cont f₁))
  · show (avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₁ i))).det ≠ 0
    rw [avgMat_self hk (fun i => coeM (f₁ i)) (fun i => (f₁ i).1.2), Matrix.det_one]
    exact one_ne_zero
  · intro f₂ hf₂ hf₂U
    let A := avgMat (fun i => coeM (f₁ i)) (fun i => coeM (f₂ i))
    have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hf₂U
    obtain ⟨p, hW_unit, hW_inter, _, _⟩ := polar_factor_exists A hA_unit
    let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Polynomial.aeval (Aᴴ * A) p
    let W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := A * Q
    have hA_symp : A ∈ sympRealSubalgebra n := by
      unfold A avgMat
      refine (sympRealSubalgebra n).smul_mem ?_ ((k : ℝ)⁻¹)
      refine (sympRealSubalgebra n).sum_mem fun i _ => ?_
      have h2 : coeM (f₂ i) ∈ sympRealSubalgebra n :=
        (mem_symplecticGroup_iff_mem_sympRealSubalgebra (f₂ i).1.2).mp (f₂ i).2
      have h1 : coeM (f₁ i) ∈ sympRealSubalgebra n :=
        (mem_symplecticGroup_iff_mem_sympRealSubalgebra (f₁ i).1.2).mp (f₁ i).2
      exact (sympRealSubalgebra n).mul_mem h2 (conjTranspose_mem_sympRealSubalgebra h1)
    have hM_symp : Aᴴ * A ∈ sympRealSubalgebra n :=
      (sympRealSubalgebra n).mul_mem (conjTranspose_mem_sympRealSubalgebra hA_symp) hA_symp
    have hQ_symp : Q ∈ sympRealSubalgebra n := aeval_mem_subalgebra (sympRealSubalgebra n) hM_symp p
    have hW_symp_alg : W ∈ sympRealSubalgebra n := (sympRealSubalgebra n).mul_mem hA_symp hQ_symp
    have hW_symp : W ∈ Matrix.symplecticGroup (Fin n) ℂ :=
      (mem_symplecticGroup_iff_mem_sympRealSubalgebra hW_unit).mpr hW_symp_alg
    let g : OMA.S_mo_362556.compactSymplecticGroup n := ⟨⟨W, hW_unit⟩, hW_symp⟩
    refine ⟨g, fun i => ?_⟩
    have hint : coeM (f₂ i) * A = A * coeM (f₁ i) :=
      avgMat_intertwine hμ (fun j => coeM (f₁ j)) (fun j => coeM (f₂ j))
        (fun j => (f₁ j).1.2)
        (fun a b => by simpa [coeM] using congr_arg (fun x => x.1.1) (hf₁ a b))
        (fun a b => by simpa [coeM] using congr_arg (fun x => x.1.1) (hf₂ a b)) i
    have hCW : coeM (f₂ i) * W = W * coeM (f₁ i) :=
      hW_inter (coeM (f₁ i)) (coeM (f₂ i)) hint (f₁ i).1.2 (f₂ i).1.2
    apply Subtype.ext
    apply Subtype.ext
    show W * coeM (f₁ i) * star W = coeM (f₂ i)
    rw [← hCW, Matrix.mul_assoc, hW_unit.2, Matrix.mul_one]

end OMA.Mo362556

theorem OMA.solution : type_of% @OMA.S_mo_362556.main := fun n m =>
  ⟨OMA.Mo362556.finite_SO n m, OMA.Mo362556.finite_SU n m, OMA.Mo362556.finite_Sp n m⟩
