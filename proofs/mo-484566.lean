import OMAStatements.S_mo_484566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484566.main := by
  intro p I _ A B _ D H _ _ compose pre idX hid htor
  have key : (∃ (a : ∀ i, A i) (b : ∀ i, B i), ∑ i, compose i (b i) (a i) = idX) →
        ∃ n : ℕ, ∀ h : H, (p ^ n) • h = 0 := by
    rintro ⟨a, b, hab⟩
    choose n hn using fun i => htor i (a i)
    refine ⟨∑ i, n i, fun h => ?_⟩
    have h0 : (p ^ (∑ i, n i)) • idX = 0 := by
      rw [← hab, Finset.smul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨c, hc⟩ := pow_dvd_pow p (Finset.single_le_sum (f := n) (fun j _ => Nat.zero_le _) hi)
      rw [← map_nsmul, hc, mul_comm, mul_smul, hn i, smul_zero, map_zero]
    calc (p ^ (∑ i, n i)) • h = (p ^ (∑ i, n i)) • pre h idX := by rw [hid]
      _ = 0 := by rw [← map_nsmul, h0, map_zero]
  refine ⟨key, ?_⟩
  rintro ⟨h, hh⟩ a b hab
  obtain ⟨n, hn⟩ := key ⟨a, b, hab⟩
  exact hh n (hn h)
