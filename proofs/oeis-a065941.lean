import OMAStatements.S_oeis_a065941
import Mathlib

open OMA.S_oeis_a065941

theorem OMA.solution : type_of% @OMA.S_oeis_a065941.main := by
  intro N hodd hN
  have : NeZero N := ⟨by omega⟩
  have L1 (k : ℕ) : (step N)^[k] 1 ≤ N / 2 := by
    cases k with
    | zero => simp; omega
    | succ k => rw [Function.iterate_succ_apply']; have := Nat.mod_lt (2 * (step N)^[k] 1) (show 0 < N by omega); simp only [step]; omega
  have L2 (k : ℕ) : (((step N)^[k] 1 : ℕ) : ZMod N) = 2 ^ k ∨ (((step N)^[k] 1 : ℕ) : ZMod N) = -2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have := Nat.mod_lt (2 * (step N)^[k] 1) (show 0 < N by omega)
      rcases min_choice (2 * (step N)^[k] 1 % N) (N - 2 * (step N)^[k] 1 % N) with h | h <;>
        rw [step, h] <;> simp [Nat.cast_sub this.le] <;> rcases ih with ih | ih <;> simp [ih]
  have K (x y : ℕ) (hx : x ≤ N / 2) (hy : y ≤ N / 2) (h : (x : ZMod N) = y ∨ (x : ZMod N) = -y) : x = y := by
    rcases h with h | h
    · have := (ZMod.natCast_eq_natCast_iff' x y N).1 h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    · have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff (x + y) N).1 (by push_cast; rw [h]; ring)) (by have := Nat.odd_iff.1 hodd; omega)
      omega
  have E {m : ℕ} : ((N : ℤ) ∣ 2 ^ m - 1 ∨ (N : ℤ) ∣ 2 ^ m + 1) ↔ ((2 : ZMod N) ^ m = 1 ∨ (2 : ZMod N) ^ m = -1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 hodd)
  have h12 : {m : ℕ | 0 < m ∧ ((N : ℤ) ∣ 2 ^ m - 1 ∨ (N : ℤ) ∣ 2 ^ m + 1)} ⊆
      {k : ℕ | 0 < k ∧ ∃ j < k, (step N)^[k] 1 = (step N)^[j] 1} := fun m ⟨hm, h⟩ =>
    ⟨hm, 0, hm, K _ 1 (L1 m) (by omega) (by rcases E.1 h with h | h <;> rcases L2 m with e | e <;> simp [e, h])⟩
  obtain ⟨a, -, b, -, hab, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Finset.Iic (N / 2)).card < (Finset.univ : Finset (Fin (N + 2))).card by simp; omega)
    (fun i _ => Finset.mem_Iic.2 (L1 i.1))
  obtain ⟨-, j, hjk, heq⟩ := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ∃ j < k, (step N)^[k] 1 = (step N)^[j] 1}) (by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    exacts [⟨b, by omega, a, h, hfeq.symm⟩, ⟨a, by omega, b, h, hfeq⟩])
  set k := sInf {k : ℕ | 0 < k ∧ ∃ j < k, (step N)^[k] 1 = (step N)^[j] 1}
  have hm : k - j ∈ {m : ℕ | 0 < m ∧ ((N : ℤ) ∣ 2 ^ m - 1 ∨ (N : ℤ) ∣ 2 ^ m + 1)} := by
    refine ⟨by omega, E.2 ?_⟩
    have hp : (2 : ZMod N) ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk.le]
    have hz := congrArg (fun x : ℕ => (x : ZMod N)) heq
    rcases L2 k with e | e <;> rcases L2 j with f | f <;> simp only [e, f, hp] at hz
    · exact .inl ((hu.pow j).mul_left_cancel (by linear_combination hz))
    · exact .inr ((hu.pow j).mul_left_cancel (by linear_combination hz))
    · exact .inr ((hu.pow j).mul_left_cancel (by linear_combination -hz))
    · exact .inl ((hu.pow j).mul_left_cancel (by linear_combination -hz))
  exact le_antisymm (Nat.sInf_le (h12 (Nat.sInf_mem ⟨_, hm⟩))) ((Nat.sInf_le hm).trans (Nat.sub_le _ _))
