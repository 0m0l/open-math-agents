import OMAStatements.S_mo_200172
import Mathlib

open OMA.S_mo_200172

private lemma a_ne_two {s : ℂ} (hs : s ^ 2 = -7) : a s ≠ 2 := by
  intro h
  unfold a at h
  have hs' : s = 7 / 3 := by linear_combination (2 / 3 : ℂ) * h
  rw [hs'] at hs
  norm_num at hs

private lemma a_sq_ne_four {s : ℂ} (hs : s ^ 2 = -7) : a s ^ 2 ≠ 4 := by
  intro h
  unfold a at h
  -- a^2 = 9(1 - 2s + s^2)/4 = -9(3 + s)/2
  have hs' : s = -35 / 9 := by linear_combination (-2 / 9 : ℂ) * h + (1 / 2 : ℂ) * hs
  rw [hs'] at hs
  norm_num at hs

theorem OMA.solution : type_of% @OMA.S_mo_200172.main := by
  intro s hs
  refine ⟨fun x y z => ?_, ?_, ?_, fun t ht => ?_, ?_⟩
  · unfold F; ring
  · rintro ⟨x, y, z, l, hne, hF, h1, h2, h3⟩
    have hx : x * (l ^ 2 + 1) = 0 := by linear_combination -h2 - l * h1
    rcases mul_eq_zero.mp hx with hx0 | hl
    · subst hx0
      have hy0 : y = 0 := by simpa using h1
      subst hy0
      have hz : z ≠ 0 := by intro hz; exact hne (by simp [hz])
      have : z ^ 4 = 0 := by simpa [F] using hF
      exact hz (pow_eq_zero_iff (by norm_num) |>.mp this)
    · have hl1 : l ≠ 1 := by intro h; rw [h] at hl; norm_num at hl
      have hz0 : z = 0 := by
        have : z * (1 - l) = 0 := by linear_combination h3
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hl1))
      subst hz0
      have hx0 : x ≠ 0 := by
        intro hx0; subst hx0
        have : y = 0 := by simpa using h1
        exact hne (by simp [this])
      have hl2 : l ^ 2 = -1 := by linear_combination hl
      have h4 : x ^ 4 * (2 - a s) = 0 := by
        rw [h1] at hF
        unfold F at hF
        linear_combination hF + (x ^ 4 * (1 - l ^ 2) - a s * x ^ 4) * hl2
      rcases mul_eq_zero.mp h4 with h | h
      · exact hx0 (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact a_ne_two hs (by linear_combination -h)
  · intro x y z l hne hF h1 h2 h3
    have hz0 : z = 0 := by
      by_contra hz
      have hl : l = 1 := by
        have : z * (l - 1) = 0 := by linear_combination -h3
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz))
      subst hl
      have hx : x = 0 := by linear_combination -h1 / 2
      have hy : y = 0 := by linear_combination -h2 / 2
      subst hx hy
      have : z ^ 4 = 0 := by simpa [F] using hF
      exact hz (pow_eq_zero_iff (by norm_num) |>.mp this)
    subst hz0
    have hx0 : x ≠ 0 := by
      intro hx0; subst hx0
      have : y ^ 4 = 0 := by simpa [F] using hF
      have hy : y = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
      exact hne (by simp [hy])
    refine ⟨rfl, hx0, ?_⟩
    have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx0
    unfold F at hF
    field_simp
    linear_combination hF
  · unfold F; linear_combination ht
  · set A := a s with hAdef
    have hA : A ^ 2 ≠ 4 := a_sq_ne_four hs
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (A ^ 2 - 4) two_pos
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((-A + z) / 2) two_pos
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((-A - z) / 2) two_pos
    have hfac : ∀ t : ℂ, t ^ 4 + A * t ^ 2 + 1 = (t - u) * (t + u) * ((t - w) * (t + w)) := by
      intro t
      linear_combination (t ^ 2 - w ^ 2) * hu + (t ^ 2 - (-A + z) / 2) * hw + hz / 4
    have hu0 : u ≠ 0 := by
      intro h; rw [h] at hu
      have h4 : (4 : ℂ) = 0 := by linear_combination hz + 2 * (A + z) * hu
      norm_num at h4
    have hw0 : w ≠ 0 := by
      intro h; rw [h] at hw
      have h4 : (4 : ℂ) = 0 := by linear_combination hz + 2 * (A - z) * hw
      norm_num at h4
    have huw : u ^ 2 ≠ w ^ 2 := by
      intro h
      have hz0 : z = 0 := by linear_combination -hu + hw + h
      rw [hz0] at hz
      apply hA; linear_combination -hz
    have hset : {t : ℂ | t ^ 4 + A * t ^ 2 + 1 = 0} = {u, -u, w, -w} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hfac,
        mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
      tauto
    rw [hset]
    have h1 : u ≠ -u := fun h => hu0 (by linear_combination h / 2)
    have h2 : u ≠ w := fun h => huw (by rw [h])
    have h3 : u ≠ -w := fun h => huw (by rw [h]; ring)
    have h4 : -u ≠ w := fun h => huw (by rw [← h]; ring)
    have h5 : -u ≠ -w := fun h => huw (by rw [neg_inj.mp h])
    have h6 : w ≠ -w := fun h => hw0 (by linear_combination h / 2)
    rw [Set.ncard_insert_of_notMem (by simp [h1, h2, h3]),
      Set.ncard_insert_of_notMem (by simp [h4, h5]), Set.ncard_pair h6]
