import OMAReductions.R_oeis_a371511_R1
import Mathlib

-- Step oeis-a371511.R1.H1: smallest admissible digit sum by cases on n mod 4, and every such prime has digit sum at least B and coprime to n-1
-- Credit: @jacobtop-tcg

namespace OMA.Aux371511

theorem red {p X Y m : ℕ} (hm : p ∣ m) (h : p ∣ X + Y * m) : p ∣ X := by
  have h' : p ∣ Y * m := Dvd.dvd.mul_left hm Y
  first
    | exact (Nat.dvd_add_left h').mp h
    | exact (Nat.dvd_add_iff_left h').mpr h
    | simpa using Nat.dvd_sub h h'

theorem notcop {s m d : ℕ} (hd : 1 < d) (h1 : d ∣ s) (h2 : d ∣ m) : ¬ Nat.Coprime s m := by
  intro hc
  have h3 := Nat.dvd_gcd h1 h2
  rw [Nat.Coprime.gcd_eq_one hc] at h3
  have h4 := Nat.dvd_one.mp h3
  omega

theorem arith (n : ℕ) (hn : 3 < n) :
    ((n-2)*(n-1)/2 ≤ (if n % 4 = 3 then 2+(n-2)*(n-1)/2 else 1+(n-2)*(n-1)/2) ∧
      (if n % 4 = 3 then 2+(n-2)*(n-1)/2 else 1+(n-2)*(n-1)/2).Coprime (n-1)) ∧
    ∀ s, (n-2)*(n-1)/2 ≤ s → s.Coprime (n-1) →
      (if n % 4 = 3 then 2+(n-2)*(n-1)/2 else 1+(n-2)*(n-1)/2) ≤ s := by
  obtain ⟨t, rfl | rfl | rfl | rfl⟩ : ∃ t, n = 4*t+4 ∨ n = 4*t+5 ∨ n = 4*t+6 ∨ n = 4*t+7 :=
    ⟨(n-4)/4, by omega⟩
  · have hm : 4*t+4-1 = 4*t+3 := by omega
    have hB : (4*t+4-2)*(4*t+4-1)/2 = (2*t+1)*(4*t+3) := by
      rw [show 4*t+4-2 = 2*(2*t+1) by omega, hm, Nat.mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    have hr : (4*t+4) % 4 ≠ 3 := by omega
    rw [if_neg hr, hB, hm]
    refine ⟨⟨by omega, Nat.coprime_of_dvd fun k hk h1 h2 => ?_⟩, fun s hs hc => ?_⟩
    · have h3 : k ∣ 1 := red h2 h1
      exact absurd (Nat.dvd_one.mp h3) hk.one_lt.ne'
    · have key : s = (2*t+1)*(4*t+3) ∨ 1 + (2*t+1)*(4*t+3) ≤ s := by
        generalize (2*t+1)*(4*t+3) = B at hs ⊢; omega
      rcases key with h | h
      · exact absurd hc (notcop (d := 4*t+3) (by omega) (by rw [h]; exact Dvd.intro_left _ rfl) dvd_rfl)
      · exact h
  · have hm : 4*t+5-1 = 4*t+4 := by omega
    have hB : (4*t+5-2)*(4*t+5-1)/2 = (4*t+3)*(2*t+2) := by
      rw [show 4*t+5-2 = 4*t+3 by omega, hm, show 4*t+4 = 2*(2*t+2) by ring, Nat.mul_left_comm,
        Nat.mul_div_cancel_left _ two_pos]
    have hr : (4*t+5) % 4 ≠ 3 := by omega
    rw [if_neg hr, hB, hm]
    refine ⟨⟨by omega, Nat.coprime_of_dvd fun k hk h1 h2 => ?_⟩, fun s hs hc => ?_⟩
    · have h3 : k ∣ 2*t+3 := red h2 (show k ∣ (2*t+3) + (2*t+1)*(4*t+4) by
        have e : (2*t+3) + (2*t+1)*(4*t+4) = 1 + (4*t+3)*(2*t+2) := by ring
        rw [e]; exact h1)
      have h4 : k ∣ 2 := red h2 (show k ∣ 2 + 1*(4*t+4) by
        have e : 2 + 1*(4*t+4) = 2*(2*t+3) := by ring
        rw [e]; exact Dvd.dvd.mul_left h3 2)
      have h5 : k = 2 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).mp h4
      subst h5
      omega
    · have key : s = (4*t+3)*(2*t+2) ∨ 1 + (4*t+3)*(2*t+2) ≤ s := by
        generalize (4*t+3)*(2*t+2) = B at hs ⊢; omega
      rcases key with h | h
      · exact absurd hc (notcop (d := 2) (by norm_num) (by rw [h]; exact ⟨(4*t+3)*(t+1), by ring⟩)
          ⟨2*t+2, by ring⟩)
      · exact h
  · have hm : 4*t+6-1 = 4*t+5 := by omega
    have hB : (4*t+6-2)*(4*t+6-1)/2 = (2*t+2)*(4*t+5) := by
      rw [show 4*t+6-2 = 2*(2*t+2) by omega, hm, Nat.mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    have hr : (4*t+6) % 4 ≠ 3 := by omega
    rw [if_neg hr, hB, hm]
    refine ⟨⟨by omega, Nat.coprime_of_dvd fun k hk h1 h2 => ?_⟩, fun s hs hc => ?_⟩
    · have h3 : k ∣ 1 := red h2 h1
      exact absurd (Nat.dvd_one.mp h3) hk.one_lt.ne'
    · have key : s = (2*t+2)*(4*t+5) ∨ 1 + (2*t+2)*(4*t+5) ≤ s := by
        generalize (2*t+2)*(4*t+5) = B at hs ⊢; omega
      rcases key with h | h
      · exact absurd hc (notcop (d := 4*t+5) (by omega) (by rw [h]; exact Dvd.intro_left _ rfl) dvd_rfl)
      · exact h
  · have hm : 4*t+7-1 = 4*t+6 := by omega
    have hB : (4*t+7-2)*(4*t+7-1)/2 = (4*t+5)*(2*t+3) := by
      rw [show 4*t+7-2 = 4*t+5 by omega, hm, show 4*t+6 = 2*(2*t+3) by ring, Nat.mul_left_comm,
        Nat.mul_div_cancel_left _ two_pos]
    have hr : (4*t+7) % 4 = 3 := by omega
    rw [if_pos hr, hB, hm]
    refine ⟨⟨by omega, Nat.coprime_of_dvd fun k hk h1 h2 => ?_⟩, fun s hs hc => ?_⟩
    · have h3 : k ∣ 2*t+5 := red h2 (show k ∣ (2*t+5) + (2*t+2)*(4*t+6) by
        have e : (2*t+5) + (2*t+2)*(4*t+6) = 2 + (4*t+5)*(2*t+3) := by ring
        rw [e]; exact h1)
      have h4 : k ∣ 4 := red h2 (show k ∣ 4 + 1*(4*t+6) by
        have e : 4 + 1*(4*t+6) = 2*(2*t+5) := by ring
        rw [e]; exact Dvd.dvd.mul_left h3 2)
      have h4' : k ∣ 2 := hk.dvd_of_dvd_pow (show k ∣ 2 ^ 2 by norm_num; exact h4)
      have h5 : k = 2 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).mp h4'
      subst h5
      omega
    · have key : s = (4*t+5)*(2*t+3) ∨ s = (4*t+5)*(2*t+3) + 1 ∨ 2 + (4*t+5)*(2*t+3) ≤ s := by
        generalize (4*t+5)*(2*t+3) = B at hs ⊢; omega
      rcases key with h | h | h
      · exact absurd hc (notcop (d := 2*t+3) (by omega) (by rw [h]; exact Dvd.intro_left _ rfl)
          ⟨2, by ring⟩)
      · exact absurd hc (notcop (d := 2) (by norm_num) (by rw [h]; exact ⟨4*t^2+11*t+8, by ring⟩)
          ⟨2*t+3, by ring⟩)
      · exact h

theorem tf_sum : ∀ L : List ℕ, ∑ i ∈ L.toFinset, i ≤ L.sum
  | [] => by simp
  | a :: L => by
    have ih := tf_sum L
    rw [List.toFinset_cons, List.sum_cons]
    by_cases h : a ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [Finset.sum_insert h]
      omega

theorem digit_part (n : ℕ) (hn : 3 < n) (p : ℕ) (hp : p.Prime)
    (hd : ∀ d < n-1, d ∈ Nat.digits n p) :
    (n-2)*(n-1)/2 ≤ (Nat.digits n p).sum ∧ ((Nat.digits n p).sum).Coprime (n-1) := by
  constructor
  · have h1 : (n-2)*(n-1)/2 = ∑ i ∈ Finset.range (n-1), i := by
      rw [Finset.sum_range_id, Nat.mul_comm, show n-1-1 = n-2 by omega]
    have h2 : Finset.range (n-1) ⊆ (Nat.digits n p).toFinset := fun d hd' =>
      List.mem_toFinset.mpr (hd d (Finset.mem_range.mp hd'))
    rw [h1]
    exact (Finset.sum_le_sum_of_subset h2).trans (tf_sum _)
  · have e : n = (n-1) + 1 := by omega
    have hmod : n % (n-1) = 1 := by
      calc n % (n-1) = ((n-1) + 1) % (n-1) := by rw [← e]
        _ = 1 % (n-1) := Nat.add_mod_left _ _
        _ = 1 := Nat.mod_eq_of_lt (by omega)
    have hmeq := Nat.modEq_digits_sum (n-1) n hmod p
    show Nat.gcd _ _ = 1
    rw [← hmeq.gcd_eq]
    apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
    intro hdvd
    have hle : p ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
    have hdig : Nat.digits n p = [p] := Nat.digits_of_lt n p hp.ne_zero (by omega)
    have h0 := hd 0 (by omega)
    have h1 := hd 1 (by omega)
    rw [hdig, List.mem_singleton] at h0 h1
    omega

theorem main : ∀ n : ℕ, 3 < n → let B := (n-2)*(n-1)/2; let S := {s : ℕ | B ≤ s ∧ s.Coprime (n-1)}; IsLeast S (if n % 4 = 3 then 2+B else 1+B) ∧ ∀ p : ℕ, p.Prime → (∀ d < n-1, d ∈ Nat.digits n p) → (Nat.digits n p).sum ∈ S := by
  intro n hn
  dsimp only
  obtain ⟨⟨h1, h2⟩, h3⟩ := arith n hn
  refine ⟨⟨Set.mem_setOf.mpr ⟨h1, h2⟩, mem_lowerBounds.mpr fun s hs =>
    h3 s (Set.mem_setOf.mp hs).1 (Set.mem_setOf.mp hs).2⟩,
    fun p hp hd => Set.mem_setOf.mpr (digit_part n hn p hp hd)⟩

end OMA.Aux371511

theorem OMA.solution : OMA.R_oeis_a371511_R1.H1 := by
  show ∀ n : ℕ, 3 < n → let B := (n-2)*(n-1)/2; let S := {s : ℕ | B ≤ s ∧ s.Coprime (n-1)}; IsLeast S (if n % 4 = 3 then 2+B else 1+B) ∧ ∀ p : ℕ, p.Prime → (∀ d < n-1, d ∈ Nat.digits n p) → (Nat.digits n p).sum ∈ S
  exact OMA.Aux371511.main
