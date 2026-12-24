import OMAStatements.S_mo_261135
import Mathlib

open Complex
open OMA.S_mo_261135

private lemma mem_invSet' {n : ℕ} {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ invSet w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := by
  simp [invSet]

private lemma completedZeta_ne_zero_of_one_lt_re {w : ℂ} (hw : 1 < w.re) :
    completedRiemannZeta w ≠ 0 := by
  have hne0 : w ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hz := riemannZeta_def_of_ne_zero hne0
  intro h0; rw [h0, zero_div] at hz
  exact riemannZeta_ne_zero_of_one_lt_re hw hz

private lemma telescope_maxPar_col (p : ℕ) (hp : 1 ≤ p) (w : ℂ)
    (hΛ : ∀ r : ℕ, r ≤ p → completedRiemannZeta (w - (r : ℂ) + 1) ≠ 0) :
    (∏ i : Fin p,
      completedRiemannZeta (w - (i.val : ℂ)) / completedRiemannZeta (w - (i.val : ℂ) + 1)) =
      completedRiemannZeta (w - ((p - 1 : ℕ) : ℂ)) / completedRiemannZeta (w + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ ↦
    completedRiemannZeta (w - (i : ℂ)) / completedRiemannZeta (w - (i : ℂ) + 1))]
  have htel : ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∏ i ∈ Finset.range m,
        completedRiemannZeta (w - (i : ℂ)) / completedRiemannZeta (w - (i : ℂ) + 1)) =
      completedRiemannZeta (w - ((m - 1 : ℕ) : ℂ)) / completedRiemannZeta (w + 1) := by
    intro m hm hmp
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        rw [Finset.prod_range_succ, ih (by omega) (by omega)]
        have hmid : completedRiemannZeta (w - ((m' + 1 : ℕ) : ℂ) + 1) ≠ 0 := hΛ (m' + 1) (by omega)
        have h0 : completedRiemannZeta (w + 1) ≠ 0 := by simpa using hΛ 0 (by omega)
        have heq : w - ((m' + 1 - 1 : ℕ) : ℂ) = w - ((m' + 1 : ℕ) : ℂ) + 1 := by
          simp only [Nat.add_sub_cancel]; push_cast; ring
        have heq2 : ((m' + 1 + 1 - 1 : ℕ) : ℂ) = ((m' + 1 : ℕ) : ℂ) := by
          simp only [Nat.add_sub_cancel]
        rw [heq, heq2]
        field_simp [hmid, h0]
  exact htel p hp le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_261135.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Minimal-parabolic cocycle identity
    intro n w₁ w₂ s hno_cancel
    have hunion : invSet (w₂ * w₁) =
        invSet w₁ ∪ (invSet w₂).image (fun β ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_image, mem_invSet', Equiv.Perm.mul_apply,
        Prod.mk.injEq]
      constructor
      · intro ⟨hij, hw⟩
        by_cases h1 : w₁ j < w₁ i
        · exact Or.inl ⟨hij, h1⟩
        · have h1lt : w₁ i < w₁ j := lt_of_le_of_ne (le_of_not_gt h1) (fun h ↦ hij.ne (w₁.injective h))
          exact Or.inr ⟨(w₁ i, w₁ j), ⟨h1lt, hw⟩, w₁.symm_apply_apply i, w₁.symm_apply_apply j⟩
      · rintro (⟨hij, h1⟩ | ⟨⟨a, b⟩, ⟨hab, h2⟩, ha, hb⟩)
        · exact ⟨hij, hno_cancel (i, j) (mem_invSet'.mpr ⟨hij, h1⟩)⟩
        · have hwa : w₁ i = a := by rw [← ha]; exact w₁.apply_symm_apply a
          have hwb : w₁ j = b := by rw [← hb]; exact w₁.apply_symm_apply b
          rw [hwa, hwb]
          refine ⟨?_, h2⟩
          by_contra hnot
          have hlt : j < i := lt_of_le_of_ne (le_of_not_gt hnot) (fun h ↦ hab.ne (by rw [← hwa, ← hwb, h]))
          have hgt := hno_cancel (j, i) (mem_invSet'.mpr ⟨hlt, by rw [hwa, hwb]; exact hab⟩)
          simp only at hgt
          rw [hwa, hwb] at hgt
          exact lt_asymm h2 hgt
    have hdisj : Disjoint (invSet w₁) ((invSet w₂).image (fun β ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      rw [mem_invSet'] at h1
      simp only [Finset.mem_image, mem_invSet', Prod.mk.injEq] at h2
      obtain ⟨⟨a, b⟩, ⟨hab, _⟩, ha, hb⟩ := h2
      have hwa : w₁ i = a := by rw [← ha]; exact w₁.apply_symm_apply a
      have hwb : w₁ j = b := by rw [← hb]; exact w₁.apply_symm_apply b
      rw [← hwa, ← hwb] at hab
      exact lt_asymm h1.2 hab
    have hinj : Function.Injective (fun β : Fin n × Fin n ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2)) := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (w₁⁻¹.injective h.1) (w₁⁻¹.injective h.2)
    unfold glnC
    rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
    rfl
  · -- 2. Long-element functional equation
    intro n s hne
    unfold glnC
    have hinv_rev : invSet (Fin.revPerm (n := n)) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
      ext ⟨i, j⟩
      simp only [mem_invSet', Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
        Fin.rev_lt_rev]
      tauto
    rw [hinv_rev]
    have hreindex : (∏ α ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        completedRiemannZeta ((s ∘ Fin.revPerm) α.1 - (s ∘ Fin.revPerm) α.2) /
        completedRiemannZeta ((s ∘ Fin.revPerm) α.1 - (s ∘ Fin.revPerm) α.2 + 1)) =
      ∏ α ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        completedRiemannZeta (s α.2 - s α.1) / completedRiemannZeta (s α.2 - s α.1 + 1) := by
      refine Finset.prod_bij (fun α _ ↦ (α.2.rev, α.1.rev)) ?_ ?_ ?_ ?_
      · intro α hα; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        exact Fin.rev_lt_rev.mpr hα
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)
      · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨(b.2.rev, b.1.rev), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.rev_lt_rev.mpr hb,
          by simp⟩
      · intro α _; simp [Function.comp_apply, Fin.revPerm_apply]
    rw [hreindex, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun α hα ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    obtain ⟨h1, h2⟩ := hne α.1 α.2 hα
    have heq1 : s α.2 - s α.1 = 1 - (s α.1 - s α.2 + 1) := by ring
    have heq2 : s α.2 - s α.1 + 1 = 1 - (s α.1 - s α.2) := by ring
    rw [heq2, heq1, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub]
    field_simp [h1, h2]
  · -- 3. Closed telescoping formula for P_{(p, q)}
    intro p q hp z hΛ
    unfold maxParC
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcol := telescope_maxPar_col p hp (z + (j.val : ℂ)) (fun r hr ↦ by
      have heq : z + (j.val : ℂ) - (r : ℂ) + 1 = z - (p : ℂ) + 1 + ((p - r + j.val : ℕ) : ℂ) := by
        rw [Nat.cast_add, Nat.cast_sub hr]; ring
      rw [heq]; exact hΛ (p - r + j.val) (by have := j.isLt; omega))
    have heq_l : (∏ i : Fin p,
        completedRiemannZeta (z - (i.val : ℂ) + (j.val : ℂ)) /
        completedRiemannZeta (z - (i.val : ℂ) + (j.val : ℂ) + 1)) =
      ∏ i : Fin p,
        completedRiemannZeta (z + (j.val : ℂ) - (i.val : ℂ)) /
        completedRiemannZeta (z + (j.val : ℂ) - (i.val : ℂ) + 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 2 <;> ring
    rw [heq_l, hcol]
    congr 2 <;> ring
  · -- 4a. Specialization q = 1 (line-stabilizing parabolic P_{(n-1, 1)})
    intro n hn z hΛ
    unfold maxParC
    have hΛ' : ∀ r : ℕ, r ≤ n - 1 → completedRiemannZeta (z - (r : ℂ) + 1) ≠ 0 := fun r hr ↦ by
      have heq : z - (r : ℂ) + 1 = z - ((n - 1 : ℕ) : ℂ) + 1 + ((n - 1 - r : ℕ) : ℂ) := by
        rw [Nat.cast_sub hr]; ring
      rw [heq]; exact hΛ (n - 1 - r) (by omega)
    have hcol := telescope_maxPar_col (n - 1) (by omega) z hΛ'
    simp only [Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero, add_zero]
    rw [hcol, show n - 1 - 1 = n - 2 by omega]
  · -- 4b. Functional equation of P_{(n-1, 1)}
    intro n hn z h1 h2
    have heq1 : (((n - 2 : ℕ) : ℂ) - z) - ((n - 2 : ℕ) : ℂ) = 1 - (z + 1) := by ring
    have heq2 : (((n - 2 : ℕ) : ℂ) - z) + 1 = 1 - (z - ((n - 2 : ℕ) : ℂ)) := by ring
    rw [heq1, heq2, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub]
    field_simp [h1, h2]
  · -- 5. Rightmost pole at z = p and ρ_B concatenation
    intro p q hp hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_sub hp, Nat.cast_one]; ring
    · intro j hj
      refine ⟨by omega, ?_⟩
      apply completedZeta_ne_zero_of_one_lt_re
      rw [show (p : ℂ) - ((p - 1 : ℕ) : ℂ) + (j.val : ℂ) = ((p - (p - 1) + j.val : ℕ) : ℂ) by
        rw [Nat.cast_add, Nat.cast_sub (by omega : p - 1 ≤ p)]]
      simp
      have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
      have h2 : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj
      rw [h1]; linarith
    · intro j
      refine ⟨by omega, ?_⟩
      apply completedZeta_ne_zero_of_one_lt_re
      simp; have : (2 : ℝ) ≤ (p : ℝ) + 1 + (j.val : ℝ) := by
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp
        linarith [Nat.cast_nonneg (α := ℝ) j.val]
      linarith
    · intro k hk
      dsimp only
      by_cases h1 : k + 1 < p
      · have h0 : k < p := by omega
        simp only [h0, h1, ↓reduceIte]; push_cast; ring
      · by_cases h2 : k < p
        · have hkp : k + 1 = p := by omega
          simp only [h2, ↓reduceIte, hkp, lt_irrefl, Nat.sub_self, Nat.cast_zero, sub_zero]
          have : (p : ℂ) - (k : ℂ) = 1 := by
            have : (k : ℂ) + 1 = (p : ℂ) := by exact_mod_cast hkp
            linear_combination -this
          exact this
        · have hsub : k + 1 - p = (k - p) + 1 := by omega
          simp only [h2, h1, ↓reduceIte, hsub]; push_cast; ring
  · -- 6. Nonvanishing in {Re z > p}
    intro p q hp z hz j
    constructor
    · apply completedZeta_ne_zero_of_one_lt_re
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re]
      have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
      rw [this]; linarith [Nat.cast_nonneg (α := ℝ) j.val]
    · apply completedZeta_ne_zero_of_one_lt_re
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      linarith [Nat.cast_nonneg (α := ℝ) j.val]
