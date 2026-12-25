import OMAReductions.R_oeis_a324296_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. Iterating a base-100 branching bound through arbitrarily many digits.
private lemma count_units : ((Finset.range 100).filter (fun n => ¬ 5 ∣ n)).card ≤ 80 := by
  decide +kernel

private lemma count_digit (x a b : ℕ) (h : a * 100 ∣ b) :
    x % b / a % 100 = x / a % 100 := by
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd x h, Nat.mod_mul_right_div_self]

theorem OMA.solution : OMA.R_oeis_a324296_R1_H2_R1.H3 := by
  intro F hF j
  let S := fun k : ℕ => (Finset.range (100^(k+1))).filter (fun n => ¬ 5 ∣ n ∧
      ∀ i ∈ Finset.range k, n / 100^(i+1) % 100 ∈ F i (n % 100^(i+1)))
  change (S j).card ≤ 80 * 77^j
  induction j with
  | zero => simpa [S] using count_units
  | succ j ih =>
    let b : ℕ := 100^(j+1)
    let children := fun r : ℕ => (F j r).image (fun q => r + b * q)
    have sub : S (j+1) ⊆ (S j).biUnion children := by
      intro n hn
      obtain ⟨hr, h5, hd⟩ := Finset.mem_filter.mp hn
      have hb : 0 < b := by unfold b; positivity
      have hlt : n < b * 100 := by
        simpa only [b, pow_succ 100 (j+1)] using Finset.mem_range.mp hr
      have hq : n / b < 100 := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
      have hlast : n / b % 100 ∈ F j (n % b) := hd j (Finset.mem_range.mpr (by omega))
      rw [Nat.mod_eq_of_lt hq] at hlast
      refine Finset.mem_biUnion.mpr ⟨n % b, ?_, Finset.mem_image.mpr ⟨n / b, hlast, Nat.mod_add_div n b⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hb), ?_, ?_⟩
      · have h5b : 5 ∣ b := dvd_pow (by decide : 5 ∣ 100) (Nat.succ_ne_zero j)
        rwa [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ h5b, ← Nat.dvd_iff_mod_eq_zero]
      · intro i hi
        have hij := Finset.mem_range.mp hi
        have hpb : 100^(i+1) * 100 ∣ b := by
          rw [← pow_succ]
          exact pow_dvd_pow _ (by omega : i+1+1 ≤ j+1)
        rw [count_digit _ _ _ hpb, Nat.mod_mod_of_dvd _ (dvd_of_mul_right_dvd hpb)]
        exact hd i (Finset.mem_range.mpr (by omega))
    calc
      _ ≤ ((S j).biUnion children).card := Finset.card_le_card sub
      _ ≤ (S j).card * 77 := Finset.card_biUnion_le_card_mul _ _ _ fun r _ =>
        Finset.card_image_le.trans (hF j r)
      _ ≤ (80 * 77^j) * 77 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]
