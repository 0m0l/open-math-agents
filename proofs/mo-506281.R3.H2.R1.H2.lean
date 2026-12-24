import OMAReductions.R_mo_506281_R3_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
Compare a residue with the geometric sum whose coefficients are all s.
A strict excess in the higher digits survives any units digit when s < p.
If p divides c, even the largest digit is too small, as is every residue.
-/

open Finset

private theorem digit_gap {p : ℕ} (hp : 1 < p) (s h : ℕ) :
    (∃ j : ℕ, 0 < j ∧ s * (∑ i ∈ range j, p ^ i) < h % p ^ j) ↔
      ∃ d ∈ Nat.digits p h, s < d := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hz : h = 0
    · simp [hz]
    have hpos := Nat.pos_of_ne_zero hz
    have tail := ih (h / p) (Nat.div_lt_self hpos hp)
    have step (j : ℕ) :
        s * (∑ i ∈ range (j+1), p ^ i) = s + p * (s * ∑ i ∈ range j, p ^ i) := by
      rw [geom_sum_succ]
      ring
    rw [Nat.digits_def' hp hpos]
    constructor
    · rintro ⟨j, hj, hgt⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [step, pow_succ', Nat.mod_mul] at hgt
      by_cases low : s < h % p
      · exact ⟨_, List.mem_cons_self, low⟩
      have high : s * (∑ i ∈ range k, p ^ i) < h / p % p ^ k := by
        by_contra! le
        exact hgt.not_ge (Nat.add_le_add (le_of_not_gt low) (Nat.mul_le_mul_left p le))
      have hk : 0 < k := by
        by_contra! le
        simp [Nat.eq_zero_of_le_zero le, Nat.mod_one] at high
      obtain ⟨d, hd, hs⟩ := tail.mp ⟨k, hk, high⟩
      exact ⟨d, List.mem_cons_of_mem _ hd, hs⟩
    · rintro ⟨d, hd, hs⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨1, by decide, by simpa using hs⟩
      have sp := hs.trans (Nat.digits_lt_base hp hd)
      obtain ⟨k, _, hk⟩ := tail.mpr ⟨d, hd, hs⟩
      refine ⟨k+1, Nat.succ_pos _, ?_⟩
      rw [step, pow_succ', Nat.mod_mul]
      calc
        _ < p + p * (s * ∑ i ∈ range k, p ^ i) := Nat.add_lt_add_right sp _
        _ = p * (s * (∑ i ∈ range k, p ^ i) + 1) := by ring
        _ ≤ p * (h / p % p ^ k) := Nat.mul_le_mul_left p hk
        _ ≤ _ := Nat.le_add_left _ _

theorem OMA.solution : OMA.R_mo_506281_R3_H2_R1.H2 := by
  intro p c h hp hc
  by_cases hpc : p ∣ c
  · have lower (n : ℕ) (hn : 0 < n) : n ≤ ∑ i ∈ n.divisors, i :=
      single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)
    have pc := Nat.le_of_dvd hc hpc
    constructor
    · rintro ⟨j, hj, hgt⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have lt := hgt.trans (Nat.mod_lt _ (pow_pos hp.pos _))
      rw [Nat.succ_sub_one, pow_succ'] at lt
      exact absurd lt (not_lt_of_ge ((Nat.mul_le_mul_right _ pc).trans
        (lower _ (Nat.mul_pos hc (pow_pos hp.pos _)))))
    · rintro ⟨d, hd, hs⟩
      exact absurd (hs.trans (Nat.digits_lt_base hp.one_lt hd))
        (not_lt_of_ge (pc.trans (lower c hc)))
  · have cp := (hp.coprime_iff_not_dvd.mpr hpc).symm
    rw [← digit_gap hp.one_lt]
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [(cp.pow_right _).sum_divisors_mul, Nat.sum_divisors_prime_pow (f := fun i => i) hp,
        Nat.sub_add_cancel hj]
