import OMAStatements.S_mo_287513

open OMA.S_mo_287513

theorem OMA.solution : type_of% @OMA.S_mo_287513.main := by
  have split (R : Type _) [CommRing R] (z h g w : R) :
      w ^ 2 - (z * h + g ^ 2) ∈ Ideal.span ({z, w - g} : Set R) ∧
      w ^ 2 - (z * h + g ^ 2) ∈ Ideal.span ({z, w + g} : Set R) := by
    constructor
    · have hz : z ∈ Ideal.span ({z, w - g} : Set R) :=
        Ideal.subset_span (by simp)
      have hw : w - g ∈ Ideal.span ({z, w - g} : Set R) :=
        Ideal.subset_span (by simp)
      rw [show w ^ 2 - (z * h + g ^ 2) = (w + g) * (w - g) - h * z by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ hz)
    · have hz : z ∈ Ideal.span ({z, w + g} : Set R) :=
        Ideal.subset_span (by simp)
      have hw : w + g ∈ Ideal.span ({z, w + g} : Set R) :=
        Ideal.subset_span (by simp)
      rw [show w ^ 2 - (z * h + g ^ 2) = (w - g) * (w + g) - h * z by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ hz)
  have det (hh hc cc : ℤ) : (gram2 hh hc cc).det = hh * cc - hc * hc := by
    rw [Matrix.det_fin_two]
    rfl
  have zeroPair (x z : ℂ) (hs : 4 * x ^ 3 + z ^ 3 = 0)
      (hp : 3 * x * z ^ 2 = 0) : x = 0 ∧ z = 0 := by
    rcases mul_eq_zero.mp hp with h | h
    · have hx : x = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      have hz : z ^ 3 = 0 := by simpa [hx] using hs
      exact ⟨hx, eq_zero_of_pow_eq_zero hz⟩
    · have hz : z = 0 := eq_zero_of_pow_eq_zero h
      have hx : 4 * x ^ 3 = 0 := by simpa [hz] using hs
      exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left (by norm_num)), hz⟩
  refine ⟨split, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ x y z w
    have hl := split R z (x ^ 5 + y ^ 5 + z ^ 5) (x ^ 3 + y ^ 3) w
    have hc := split R (x * z - y ^ 2) (x ^ 4 + y ^ 4 + z ^ 4) (x ^ 3 + z ^ 3) w
    simpa only [add_comm] using And.intro hl.1 (And.intro hl.2 hc)
  · refine ⟨by norm_num [det], by norm_num, by norm_num [det], by norm_num, ?_⟩
    intro d
    have hd : (gram2 d 1 (2 - d)).det = -(d - 1) ^ 2 := by rw [det]; ring
    refine ⟨hd, ?_⟩
    intro h
    rw [hd]
    have hne : d - 1 ≠ 0 := by omega
    exact neg_ne_zero.mpr (pow_ne_zero _ hne)
  · intro P _ B H C d m hd hm hn k hk
    apply hn
    refine ⟨k, ?_⟩
    rw [hk, map_zsmul, hd, smul_eq_mul, mul_comm] at hm
    exact hm.symm
  · intro x y z w h
    obtain ⟨hx, hz⟩ := zeroPair x z h.1 h.2.2.1
    obtain ⟨hy, hw⟩ := zeroPair y w h.2.1 h.2.2.2
    exact ⟨hx, hy, hz, hw⟩
  · intro z w
    simp [smoothQuarticLine]
