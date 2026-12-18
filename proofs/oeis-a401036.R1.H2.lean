import OMAReductions.R_oeis_a401036_R1
import Mathlib

open OMA.S_oeis_a401036

namespace OMAa401036R1H2

/-- The `k`-th power of the Frobenius automorphism of `GaloisField 2 N` over `ZMod 2`. -/
noncomputable def frobK (N k : ℕ) : GaloisField 2 N ≃ₐ[ZMod 2] GaloisField 2 N :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 N)) ^ k

lemma frobK_apply (N k : ℕ) (y : GaloisField 2 N) : frobK N k y = y ^ (2 ^ k) := by
  unfold frobK
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

lemma pow_mod_eq (N d k : ℕ) (hN : N ≠ 0) (hd : 1 ≤ d)
    (he : (d * 2 ^ k) % (2 ^ N - 1) ≠ 0) (x : GaloisField 2 N) :
    x ^ ((d * 2 ^ k) % (2 ^ N - 1)) = (x ^ d) ^ (2 ^ k) := by
  let _ := Fintype.ofFinite (GaloisField 2 N)
  have hcard : Fintype.card (GaloisField 2 N) = 2 ^ N := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 N hN]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow he, zero_pow (by omega : d ≠ 0), zero_pow (by positivity)]
  · have h1 : x ^ (2 ^ N - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    rw [← pow_mul]
    conv_rhs => rw [← Nat.div_add_mod (d * 2 ^ k) (2 ^ N - 1)]
    rw [pow_add, pow_mul, h1, one_pow, one_mul]

lemma trace_frobK (N k : ℕ) (y : GaloisField 2 N) :
    Algebra.trace (ZMod 2) (GaloisField 2 N) (frobK N k y) =
      Algebra.trace (ZMod 2) (GaloisField 2 N) y :=
  Algebra.trace_eq_of_algEquiv (frobK N k) y

end OMAa401036R1H2

open OMAa401036R1H2 in
theorem OMA.solution : OMA.R_oeis_a401036_R1.H2 := by
  intro n _hn d k hd1 hd2 _hcop hab
  have hN : 2 * n + 1 ≠ 0 := by omega
  have he : (d * 2 ^ k) % (2 ^ (2 * n + 1) - 1) ≠ 0 := by
    intro h0
    have hdvd : 2 ^ (2 * n + 1) - 1 ∣ d * 2 ^ k := Nat.dvd_of_mod_eq_zero h0
    have hodd : Nat.Coprime (2 ^ (2 * n + 1) - 1) (2 ^ k) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right]
      have h2 : 2 ∣ 2 ^ (2 * n + 1) := dvd_pow_self 2 hN
      have hpos : 1 ≤ 2 ^ (2 * n + 1) := Nat.one_le_two_pow
      obtain ⟨c, hc⟩ := h2
      exact ⟨c - 1, by omega⟩
    have hd : 2 ^ (2 * n + 1) - 1 ∣ d := hodd.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd (by omega) hd
    omega
  intro a b hb
  set σ := frobK (2 * n + 1) k with hσ
  have hb' : σ.symm b ≠ 0 := by
    intro h0
    apply hb
    rw [← σ.apply_symm_apply b, h0, map_zero]
  have hsum : ∀ x : GaloisField 2 (2 * n + 1),
      sgn (2 * n + 1) (b * x ^ ((d * 2 ^ k) % (2 ^ (2 * n + 1) - 1)) + a * x) =
        sgn (2 * n + 1) (σ.symm b * x ^ d + a * x) := by
    intro x
    have h1 : b * x ^ ((d * 2 ^ k) % (2 ^ (2 * n + 1) - 1)) = σ (σ.symm b * x ^ d) := by
      rw [map_mul, AlgEquiv.apply_symm_apply, hσ, frobK_apply, pow_mod_eq _ _ _ hN hd1 he]
    unfold sgn
    rw [h1, map_add, map_add, hσ, trace_frobK]
  have key := hab a (σ.symm b) hb'
  have hfun : (fun x : GaloisField 2 (2 * n + 1) =>
      sgn (2 * n + 1) (b * x ^ ((d * 2 ^ k) % (2 ^ (2 * n + 1) - 1)) + a * x)) =
      (fun x => sgn (2 * n + 1) (σ.symm b * x ^ d + a * x)) := funext hsum
  rw [hfun]
  exact key
