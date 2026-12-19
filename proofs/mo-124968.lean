import OMAStatements.S_mo_124968

open OMA.S_mo_124968
open Set

private def comparisons {I : Type*} (p : I → ℚ) : Set ((I → ℚ) →ₗ[ℚ] ℚ) :=
  range (fun i : {i : I // 0 ≤ p i} => LinearMap.proj i.val) ∪
    range (fun ij : {i : I // 0 < p i} × {j : I // p j < 0} =>
      p ij.1.val • LinearMap.proj ij.2.val - p ij.2.val • LinearMap.proj ij.1.val)

private theorem includes_nonnegative {I : Type*} {p q : I → ℚ} (hq : ∀ i, 0 ≤ q i) :
    ∀ φ ∈ comparisons p, 0 ≤ φ q := by
  intro φ hφ
  rcases hφ with ⟨i, rfl⟩ | ⟨⟨i,j⟩, rfl⟩
  · exact hq i.val
  · change 0 ≤ p i.val * q j.val - p j.val * q i.val
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg j.property.le (hq i.val)).trans
      (mul_nonneg i.property.le (hq j.val)))

private theorem includes_original {I : Type*} (p : I → ℚ) :
    ∀ φ ∈ comparisons p, 0 ≤ φ p := by
  intro φ hφ
  rcases hφ with ⟨i, rfl⟩ | ⟨⟨i,j⟩, rfl⟩
  · exact i.property
  · change 0 ≤ p i.val * p j.val - p j.val * p i.val
    rw [mul_comm (p i.val) (p j.val), sub_self]

private theorem dominance {I : Type*} [Fintype I] (p q : I → ℚ)
    (h : ∀ φ ∈ comparisons p, 0 ≤ φ q) : ∃ c : ℚ, 0 ≤ c ∧ ∀ i, c * p i ≤ q i := by
  classical
  let J := (Finset.univ : Finset I).filter fun i => p i < 0
  let ratios := insert 0 (J.image fun i => q i / p i)
  have hr : (0 : ℚ) ∈ ratios := by simp [ratios]
  let c := ratios.max' ⟨0, hr⟩
  have hc : 0 ≤ c := Finset.le_max' _ _ hr
  refine ⟨c, hc, fun i => ?_⟩
  rcases lt_trichotomy (p i) 0 with hi | hi | hi
  · have hMem : q i / p i ∈ ratios :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, by simp [J,hi], rfl⟩)
    exact (div_le_iff_of_neg hi).mp (Finset.le_max' _ _ hMem)
  · have hq : 0 ≤ q i := h (LinearMap.proj i) (Or.inl ⟨⟨i, hi.symm.le⟩,rfl⟩)
    simpa [hi] using hq
  · have hq : 0 ≤ q i := h (LinearMap.proj i) (Or.inl ⟨⟨i, hi.le⟩,rfl⟩)
    refine (le_div_iff₀ hi).mp (Finset.max'_le _ _ _ ?_)
    intro r hMem
    rcases Finset.mem_insert.mp hMem with rfl | hMem
    · exact div_nonneg hq hi.le
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hMem
      have hj' : p j < 0 := (Finset.mem_filter.mp hj).2
      have hcomp := h (p i • LinearMap.proj j - p j • LinearMap.proj i)
        (Or.inr ⟨(⟨i, hi⟩, ⟨j, hj'⟩), rfl⟩)
      change 0 ≤ p i * q j - p j * q i at hcomp
      apply (le_div_iff₀ hi).mpr
      rw [div_mul_eq_mul_div]
      exact (div_le_iff_of_neg hj').mpr (by nlinarith only [hcomp])

theorem OMA.solution : type_of% @OMA.S_mo_124968.main := by
  classical
  intro n d p hp
  let Φ := comparisons p
  have hf : Φ.Finite := by
    unfold Φ comparisons
    exact (Set.finite_range _).union (Set.finite_range _)
  let U : Set (Poly n d) := ⋂ i : Exponent n d, {q | 0 < q i}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i)
  have hs : U ⊆ nef n d Φ := by
    intro q hq
    exact includes_nonnegative fun i => le_of_lt (mem_iInter.mp hq i)
  have h1 : (fun _ : Exponent n d => (1 : ℚ)) ∈ interior (nef n d Φ) := by
    apply interior_mono hs
    rw [ho.interior_eq]
    exact mem_iInter.mpr fun _ => by norm_num
  refine ⟨Φ,hf,⟨_,h1⟩,includes_original p,?_⟩
  intro q hq
  obtain ⟨c,hc,hdom⟩ := dominance p q hq
  intro x
  calc
    0 ≤ c * (∑ a : Exponent n d, p a * ∏ i : Fin n, (x i : ℚ) ^ (a.val i).val) :=
      mul_nonneg hc (hp x)
    _ ≤ ∑ a : Exponent n d, q a * ∏ i : Fin n, (x i : ℚ) ^ (a.val i).val := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hdom a) (by positivity)
