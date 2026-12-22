import OMAStatements.S_oeis_a078251
import Mathlib

/-! Amarnath Murthy's A078251, with a divisibility observation by Sascha Kurz.
Statement #16704, first Lean proof #30434.  Apply Euler's theorem modulo
p(B−1) and cancel B−1 to obtain one witness for every base coprime to p. -/

open Finset Nat OMA.S_oeis_a078251

private lemma repetition {p B : ℕ} (hp : 0 < p) (hB : 1 < B) (hc : B.Coprime p) :
    ∃ k > 0, p ∣ ∑ i ∈ range k, B ^ i := by
  have h : B.Coprime (p * (B - 1)) := Nat.coprime_mul_iff_right.mpr
    ⟨hc, (Nat.coprime_self_sub_right hB.le).2 (Nat.coprime_one_right _)⟩
  refine ⟨(p * (B - 1)).totient, Nat.totient_pos.mpr (Nat.mul_pos hp (by omega)), ?_⟩
  have hd := (Nat.ModEq.pow_totient h).symm.dvd'
  rwa [← geom_sum_mul_of_one_le hB.le, mul_dvd_mul_iff_right (by omega : B - 1 ≠ 0)] at hd

theorem OMA.solution : type_of% @OMA.S_oeis_a078251.main := by
  intro n hn
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := prime_nth_prime _
  have h5 : 5 < p := nth_prime_two_eq_five ▸
    nth_strictMono infinite_setOfPred_prime (show 2 < n - 1 by omega)
  have hc : p.Coprime 10 := by
    rw [show 10 = 2 * 5 by decide, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_primes hp prime_two).2 (by omega),
      (Nat.coprime_primes hp prime_five).2 (by omega)⟩
  have hB := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  obtain ⟨k, hk, hd⟩ := repetition hp.pos (lt_trans (by omega : 1 < n) hB)
    (hc.symm.pow_left _)
  have hex : ∃ k > 0, p ∣ repConcat n k := ⟨k, hk, hd.mul_left n⟩
  unfold a
  dsimp only
  rw [dif_pos hex]
  unfold repConcat
  exact Nat.mul_ne_zero (by omega : n ≠ 0) (sum_pos (fun i _ => by positivity)
    (nonempty_range_iff.mpr (Nat.sInf_mem hex).1.ne')).ne'
