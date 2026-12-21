import OMAStatements.S_oeis_a227051
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_oeis_a227051

private lemma bs {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (1 + t) ^ (2 * n) = ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : R) * (t ^ 2) ^ k +
      t * ∑ j ∈ Finset.range n, (t ^ 2) ^ j * (Nat.choose (2 * n) (2 * j + 1) : R) := by
  have sr (f : ℕ → R) (m : ℕ) : ∑ r ∈ Finset.range (2 * m + 1), f r =
      (∑ k ∈ Finset.range (m + 1), f (2 * k)) + ∑ j ∈ Finset.range m, f (2 * j + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (f := fun k => f (2 * k)) (m + 1), Finset.sum_range_succ (f := fun j => f (2 * j + 1)) m,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      abel
  rw [add_comm, add_pow, sr, Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

private lemma he (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ∣ ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) ∧
    (2 : ℤ) ∣ ∑ j ∈ Finset.range n, (Nat.choose (2 * n) (2 * j + 1) : ℤ) := by
  have h1 := bs (1 : ℤ) n; have h2 := bs (-1 : ℤ) n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [pow_succ, pow_mul] at h1 h2; omega

private lemma dc2 (k : ℕ) : (denomCoeff k : ZMod 2) = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp [denomCoeff]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (he k hk).2
  push_cast [denomCoeff] at this ⊢; simp [show (-1 : ZMod 2) = 1 from rfl, this]

private lemma dc5 (k : ℕ) : (denomCoeff k : ZMod 5) = 2 * (-1 : ZMod 5) ^ k - 1 := by
  have h1 := bs (2 : ZMod 5) k; have h2 := bs (-2 : ZMod 5) k
  simp only [pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide, show (-2 : ZMod 5) ^ 2 = -1 by decide,
    show (1 + 2 : ZMod 5) ^ 2 = -1 by decide, show (1 + -2 : ZMod 5) ^ 2 = 1 by decide, one_pow] at h1 h2
  push_cast [denomCoeff]; linear_combination (norm := ring_nf) h2 - h1; reduce_mod_char

theorem OMA.solution : type_of% @OMA.S_oeis_a227051.main := fun a ha0 harec n hn => by
  have hm2 : ∀ m : ℕ, (a m : ZMod 2) = 1 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [ha0]
      have hrec := congr_arg (Int.cast (R := ZMod 2)) (harec m hm)
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (he m hm).1
      push_cast [dc2, mul_one] at hrec h
      have e : ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ZMod 2) * ((a (m - k) : ZMod 2) - 1) = a m - 1 := by
        rw [Finset.sum_eq_single 0 (fun _ _ hk0 => by rw [ih _ (by omega), sub_self, mul_zero]) (by simp)]; simp
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hrec, h] at e; linear_combination -e
  have hm5 : ∀ m : ℕ, 1 ≤ m → (a m : ZMod 5) = 3 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have sc : ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ZMod 5) * denomCoeff k = 3 * (-1 : ZMod 5) ^ m + 1 := by
        have h1 := bs (2 : ZMod 5) m; have h2 := bs (-2 : ZMod 5) m; have h3 := bs (1 : ZMod 5) m; have h4 := bs (-1 : ZMod 5) m
        simp only [pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide, show (-2 : ZMod 5) ^ 2 = -1 by decide,
          show (1 + 2 : ZMod 5) ^ 2 = -1 by decide, show (1 + -2 : ZMod 5) ^ 2 = 1 by decide,
          show (1 + 1 : ZMod 5) ^ 2 = -1 by decide, show (1 + -1 : ZMod 5) ^ 2 = 0 by decide,
          zero_pow (by omega : m ≠ 0), neg_one_sq, one_pow, mul_one] at h1 h2 h3 h4
        simp only [dc5, mul_sub, mul_one, Finset.sum_sub_distrib, mul_left_comm _ (2 : ZMod 5), ← Finset.mul_sum]
        linear_combination (norm := ring_nf) -(h1 + h2) - 2 * (h3 + h4); reduce_mod_char
      have hrec := congr_arg (Int.cast (R := ZMod 5)) (harec m hm); push_cast at hrec
      have e : ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ZMod 5) * denomCoeff k *
          ((a (m - k) : ZMod 5) - 3) = a m - 3 - 2 * denomCoeff m := by
        rw [Finset.sum_eq_add 0 m (by omega) (fun _ hk _ => by rw [ih _ (by omega) (by simp at hk; omega), sub_self, mul_zero])
          (by simp) (by simp)]
        simp [ha0, show denomCoeff 0 = 1 by simp [denomCoeff]]; ring
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at e
      rw [hrec, sc, dc5] at e; linear_combination (norm := ring_nf) -e; reduce_mod_char
  have h2 := (ZMod.intCast_eq_intCast_iff' (a n) 1 2).1 (by simpa using hm2 n)
  have h5 := (ZMod.intCast_eq_intCast_iff' (a n) 3 5).1 (by simpa using hm5 n hn)
  unfold Int.ModEq; omega
