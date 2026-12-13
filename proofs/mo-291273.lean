import OMAStatements.S_mo_291273
import Mathlib

open scoped Matrix

theorem Ystep1 {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hst : ∀ j, ∑ i, π i * P i j = π j) (g : ι → ℝ) :
    OMA.S_mo_291273.energy π (P *ᵥ g) ≤ OMA.S_mo_291273.energy π g := by
  unfold OMA.S_mo_291273.energy
  have hj : ∀ i, (P *ᵥ g) i ^ 2 ≤ ∑ j, P i j * g j ^ 2 := by
    intro i
    have := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le
      (t := Finset.univ) (w := fun j => P i j) (p := g) (fun j _ => hP i j) (hrow i)
      (fun j _ => Set.mem_univ _)
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using this
  calc ∑ i, π i * (P *ᵥ g) i ^ 2 ≤ ∑ i, π i * ∑ j, P i j * g j ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hj i) (hπ i).le)
    _ = ∑ j, (∑ i, π i * P i j) * g j ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    _ = ∑ j, π j * g j ^ 2 := by simp only [hst]

theorem Ypow {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hst : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) (f : ι → ℝ) :
    OMA.S_mo_291273.energy π ((P ^ k) *ᵥ f) ≤ OMA.S_mo_291273.energy π f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (Ystep1 P π hP hrow hπ hst _).trans ih

theorem Ygap {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hst : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) :
    0 ≤ OMA.S_mo_291273.gapRatio P π k ∧ OMA.S_mo_291273.gapRatio P π k ≤ 1 / ((k : ℝ) + 1) := by
  have hle : ∀ a ∈ OMA.S_mo_291273.rayleighValues P π (k + 1), a ≤ 1 := by
    rintro a (rfl | ⟨f, _, hf1, rfl⟩)
    · norm_num
    · rw [← hf1]; exact Ypow P π hP hrow hπ hst _ f
  have h0 : (0 : ℝ) ∈ OMA.S_mo_291273.rayleighValues P π (k + 1) := Or.inl rfl
  have hS1 : sSup (OMA.S_mo_291273.rayleighValues P π (k + 1)) ≤ 1 := csSup_le ⟨0, h0⟩ hle
  have hS0 : 0 ≤ sSup (OMA.S_mo_291273.rayleighValues P π (k + 1)) := le_csSup ⟨1, hle⟩ h0
  unfold OMA.S_mo_291273.gapRatio
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  constructor
  · apply div_nonneg <;> linarith
  · apply div_le_div_of_nonneg_right _ hk.le; linarith

theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hP hrow hπ _ hst K
  have hg := Ygap P π hP hrow hπ hst
  have hbdd : BddAbove (Set.range (OMA.S_mo_291273.gapRatio P π)) := by
    refine ⟨1, ?_⟩
    rintro a ⟨k, rfl⟩
    refine (hg k).2.trans ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hT : BddAbove {a | a = 0 ∨ ∃ k < K, a = OMA.S_mo_291273.gapRatio P π k} := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨max M 0, ?_⟩
    rintro a (rfl | ⟨k, _, rfl⟩)
    · exact le_max_right _ _
    · exact (hM ⟨k, rfl⟩).trans (le_max_left _ _)
  have hT0 : (0 : ℝ) ≤ OMA.S_mo_291273.truncatedGap P π K := le_csSup hT (Or.inl rfl)
  constructor
  · unfold OMA.S_mo_291273.truncatedGap
    refine csSup_le ⟨(0 : ℝ), Or.inl rfl⟩ ?_
    rintro a (rfl | ⟨k, _, rfl⟩)
    · exact (hg 0).1.trans (le_csSup hbdd ⟨0, rfl⟩)
    · exact le_csSup hbdd ⟨k, rfl⟩
  · unfold OMA.S_mo_291273.pseudoGap
    apply csSup_le (Set.range_nonempty _)
    rintro a ⟨k, rfl⟩
    by_cases hk : k < K
    · have : OMA.S_mo_291273.gapRatio P π k ≤ OMA.S_mo_291273.truncatedGap P π K :=
        le_csSup hT (Or.inr ⟨k, hk, rfl⟩)
      have : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
      linarith
    · have h1 := (hg k).2
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (K : ℝ) ≤ k := by exact_mod_cast (not_lt.1 hk)
        linarith
      linarith
