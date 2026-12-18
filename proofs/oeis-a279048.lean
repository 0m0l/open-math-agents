import OMAStatements.S_oeis_a279048
import Mathlib

namespace OMA.P279048

theorem bin (e : ℕ) : ∀ m : ℕ, m < 2 ^ e → ∃ s : Finset ℕ, (∀ i ∈ s, i < e) ∧ ∑ i ∈ s, 2 ^ i = m := by
  induction e with
  | zero =>
    intro m hm
    refine ⟨∅, by simp, by simp at hm ⊢; omega⟩
  | succ e ih =>
    intro m hm
    by_cases h : m < 2 ^ e
    · obtain ⟨s, hs, hsum⟩ := ih m h
      exact ⟨s, fun i hi => Nat.lt_succ_of_lt (hs i hi), hsum⟩
    · have h2 : m - 2 ^ e < 2 ^ e := by rw [pow_succ] at hm; omega
      obtain ⟨s, hs, hsum⟩ := ih (m - 2 ^ e) h2
      have he : e ∉ s := fun h' => lt_irrefl e (hs e h')
      refine ⟨insert e s, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · omega
        · exact Nat.lt_succ_of_lt (hs i hi)
      · rw [Finset.sum_insert he, hsum]; omega

end OMA.P279048

theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  intro n hn
  obtain ⟨t, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have ho0 : 0 < o := ho.pos
  refine ⟨o, ?_⟩
  set E := o + t with hE
  have hN : 2 ^ o * (2 ^ t * o) = 2 ^ E * o := by rw [hE, pow_add]; ring
  rw [hN]
  have hoE : o < 2 ^ E := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right two_pos (by omega))
  intro m hm0 hmN
  by_cases hfull : m = 2 ^ E * o
  · exact ⟨{m}, by simp [hfull], by simp⟩
  have hmlt : m < 2 ^ E * o := lt_of_le_of_ne hmN hfull
  by_cases ho1 : o = 1
  · subst ho1
    rw [mul_one] at hmlt
    obtain ⟨s, hs, hsum⟩ := OMA.P279048.bin E m hmlt
    refine ⟨s.image (fun i => 2 ^ i), ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      rw [mul_one]
      exact pow_dvd_pow 2 (hs i hi).le
    · rw [Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective le_rfl h)]
      exact hsum
  · have ha : m / o < 2 ^ E := by
      rw [Nat.div_lt_iff_lt_mul ho0]; exact hmlt
    have hb : m % o < 2 ^ E := lt_trans (Nat.mod_lt _ ho0) hoE
    obtain ⟨sA, hsA, hsumA⟩ := OMA.P279048.bin E (m / o) ha
    obtain ⟨sB, hsB, hsumB⟩ := OMA.P279048.bin E (m % o) hb
    have hdisj : Disjoint (sA.image (fun j => o * 2 ^ j)) (sB.image (fun i => 2 ^ i)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, _, hij⟩ := Finset.mem_image.mp hx'
      have hdvd : o ∣ 2 ^ i := ⟨2 ^ j, hij⟩
      have hcop : Nat.Coprime o (2 ^ i) := (Nat.coprime_two_right.mpr ho).pow_right i
      exact ho1 (Nat.Coprime.eq_one_of_dvd hcop hdvd)
    refine ⟨sA.image (fun j => o * 2 ^ j) ∪ sB.image (fun i => 2 ^ i), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
        rw [mul_comm o]
        exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 (hsA j hj).le) o
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
        exact Dvd.dvd.mul_right (pow_dvd_pow 2 (hsB i hi).le) o
    · rw [Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective le_rfl
          (Nat.eq_of_mul_eq_mul_left ho0 h)),
        Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective le_rfl h),
        ← Finset.mul_sum, hsumA, hsumB]
      exact Nat.div_add_mod m o
