import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Credit: @bigdegenenergy

open Finset
open OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro T z b a ha hz hThree hstrong hZ9
  have htzero (t : ℕ) (ht : t ∈ T) : t ≠ 0 := by
    have hdiv : t ∣ a := dvd_prod_of_mem id ht
    exact Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdiv ha)
  have htone (t : ℕ) (ht : t ∈ T) : t ≠ 1 := by
    intro he
    subst t
    have hh := hstrong 1 ht
    simp only [Nat.sub_self, mul_zero, Nat.div_one, zero_dvd_iff] at hh
    have hlt : 1 < z * a := calc
      1 < z := hz
      _ = z * 1 := by simp
      _ ≤ z * a := Nat.mul_le_mul_left _ ha
    omega
  have hBasePos : (T.lcm fun t => t * (t - 1)) ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro t ht
    have h0 := htzero t ht
    have h1 := htone t ht
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  let m := Nat.lcm 9 (T.lcm fun t => t * (t - 1))
  have hpos : 0 < m := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by decide) hBasePos)
  have hZ : ∀ t ∈ T, Nat.ModEq (t * (t - 1)) (z * (a / t)) 1 := by
    intro t ht
    apply (Nat.modEq_iff_dvd' (by
      have hdiv : t ∣ a := dvd_prod_of_mem id ht
      have hq := Nat.div_pos (Nat.le_of_dvd ha hdiv) (Nat.pos_of_ne_zero (htzero t ht))
      exact Nat.mul_pos (by omega : 0 < z) hq)).mpr (hstrong t ht) |>.symm
  let w := z % m
  have hWZ : Nat.ModEq m w z := Nat.mod_modEq _ _
  refine ⟨hpos, w, Nat.mod_lt _ hpos, ?_, ?_, ?_⟩
  · constructor
    · intro t ht
      have hdvd : t * (t - 1) ∣ m :=
        (Finset.dvd_lcm ht).trans (Nat.dvd_lcm_right _ _)
      exact ((hWZ.of_dvd hdvd).mul_right (a / t)).trans (hZ t ht)
    · exact ((hWZ.of_dvd (Nat.dvd_lcm_left _ _)).mul_right (a / 3)).trans hZ9
  · intro v hv hV
    change v < m at hv
    have hloc (t : ℕ) (ht : t ∈ T) : Nat.ModEq (t * (t - 1)) v z := by
      have hvz := (hV.1 t ht).mul_right z
      have hzv := (hZ t ht).mul_left v
      rw [mul_assoc, mul_comm (a / t) z, one_mul] at hvz
      simpa only [mul_one] using hzv.symm.trans hvz
    have hZ3 : Nat.ModEq 3 ((a / 3) * z) 1 := by
      simpa [mul_comm] using (hZ 3 hThree).of_dvd (dvd_mul_right 3 (3 - 1))
    have hcop3 := (Nat.coprime_of_mul_modEq_one z hZ3).symm
    have hcop9 : Nat.Coprime 9 (a / 3) :=
      (Nat.coprime_pow_left_iff (by decide : 0 < 2) 3 (a / 3)).mpr hcop3
    have h9 : Nat.ModEq 9 v z :=
      Nat.ModEq.cancel_right_of_coprime hcop9 (hV.2.trans hZ9.symm)
    have hAtLcm (S : Finset ℕ)
        (hLoc : ∀ t ∈ S, Nat.ModEq (t * (t - 1)) v z) :
        Nat.ModEq (S.lcm fun t => t * (t - 1)) v z := by
      induction S using Finset.induction_on with
      | empty => simp [Nat.ModEq, Nat.mod_one]
      | insert t S ht ih =>
        rw [Finset.lcm_insert]
        exact Nat.mod_lcm (hLoc t (mem_insert_self _ _))
          (ih fun u hu => hLoc u (mem_insert_of_mem hu))
    have hall : Nat.ModEq m v z := Nat.mod_lcm h9 (hAtLcm T hloc)
    have he := hall.trans hWZ.symm
    change v % m = w % m at he
    rwa [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (Nat.mod_lt z hpos)] at he
  · exact (Nat.mod_add_div z m).symm
