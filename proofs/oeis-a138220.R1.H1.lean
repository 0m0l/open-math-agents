import OMAReductions.R_oeis_a138220_R1
import Mathlib

/-!
For each m from 3 to 10 a value of k is tabulated together with a Lucas certificate for
N = (30 k) ^ (2 ^ m) + 1: a base whose power N - 1 is 1 modulo N while its powers (N - 1) / q
are not, for every prime q dividing 30 k. The kernel evaluates the modular powers by repeated
squaring, raising to the power 30 k once per level.
-/

namespace A138220Bounded

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this


private def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => (if e % 2 = 1 then a else 1) * pm a m f (e / 2) ^ 2 % m

private theorem pm_eq (a m : ℕ) : ∀ f e, e < 2 ^ f → pm a m f e ≡ a ^ e [MOD m]
  | 0, e, h => by
    obtain rfl : e = 0 := by simpa using h
    rfl
  | f + 1, e, h => by
    have ih := pm_eq a m f (e / 2) (by rw [pow_succ] at h; omega)
    have hx : (if e % 2 = 1 then a else 1) ≡ a ^ (e % 2) [MOD m] := by
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h] <;> rfl
    rw [show a ^ e = a ^ (e % 2) * (a ^ (e / 2)) ^ 2 by
      rw [← pow_mul, ← pow_add]; congr 1; omega]
    exact (Nat.mod_modEq _ _).trans (hx.mul (ih.pow 2))

/-- Raise to the power `B` modulo `N`, `j` times in a row. -/
private def it (N B : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => it N B j (pm x N 24 B)

private theorem it_eq (N B : ℕ) (hB : B < 2 ^ 24) : ∀ j x, it N B j x ≡ x ^ (B ^ j) [MOD N]
  | 0, x => by
    rw [it, pow_zero, pow_one]
  | j + 1, x => by
    have ih := it_eq N B hB j (pm x N 24 B)
    have h1 := pm_eq x N 24 B hB
    rw [it, pow_succ', pow_mul]
    exact ih.trans (h1.pow _)

/-- Lucas certificate checker for `B ^ e + 1`: `l` lists the prime divisors of `B`. -/
private def cert (B e a : ℕ) (l : List ℕ) : Bool :=
  decide (0 < e ∧ 1 < B ∧ B < 2 ^ 24 ∧ l.prod ^ 24 % B = 0 ∧
    it (B ^ e + 1) B e a % (B ^ e + 1) = 1) &&
    l.all (fun q => sieve q &&
      decide (it (B ^ e + 1) B (e - 1) (pm a (B ^ e + 1) 24 (B / q)) % (B ^ e + 1) ≠ 1))

private theorem cert_sound (B e a : ℕ) (l : List ℕ) (hc : cert B e a l = true) :
    (B ^ e + 1).Prime := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨he, hB1, hB, hl, h1⟩, h2⟩ := hc
  have hpos : 0 < B ^ e := Nat.pow_pos (by omega)
  have cast (x t y : ℕ) (h : y ≡ x ^ t [MOD B ^ e + 1]) :
      (x : ZMod (B ^ e + 1)) ^ t = 1 ↔ y % (B ^ e + 1) = 1 := by
    have key : ((x ^ t : ℕ) : ZMod (B ^ e + 1)) = ((1 : ℕ) : ZMod (B ^ e + 1)) ↔
        x ^ t % (B ^ e + 1) = 1 % (B ^ e + 1) := ZMod.natCast_eq_natCast_iff' _ _ _
    rw [Nat.cast_pow, Nat.cast_one, Nat.one_mod_eq_one.mpr (by omega)] at key
    rw [key, show y % (B ^ e + 1) = x ^ t % (B ^ e + 1) from h]
  refine lucas_primality (B ^ e + 1) a ?_ ?_
  · rw [Nat.add_sub_cancel]
    exact (cast a _ _ (it_eq _ B hB e a)).mpr h1
  · intro q hq hd
    rw [Nat.add_sub_cancel] at hd ⊢
    have hqB : q ∣ B := hq.dvd_of_dvd_pow hd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp
      (hq.dvd_of_dvd_pow (hqB.trans (Nat.dvd_of_mod_eq_zero hl)))
    have hrp : r.Prime := (sieve_spec r).mp (h2 r hr).1
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    subst hqr'
    have hBe : B ^ e = B * B ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he]
    have hdiv : B ^ e / q = B / q * B ^ (e - 1) := by
      apply Nat.div_eq_of_eq_mul_left hq.pos
      rw [hBe, Nat.mul_right_comm, Nat.div_mul_cancel hqB]
    have chain : it (B ^ e + 1) B (e - 1) (pm a (B ^ e + 1) 24 (B / q)) ≡
        a ^ (B / q * B ^ (e - 1)) [MOD B ^ e + 1] := by
      rw [pow_mul]
      exact (it_eq _ B hB (e - 1) _).trans
        ((pm_eq a _ 24 (B / q) (lt_of_le_of_lt (Nat.div_le_self _ _) hB)).pow _)
    rw [Ne, hdiv, cast a _ _ chain]
    exact (h2 q hr).2

/-- The values of `k` for `m = 0, ..., 10` (entries 0 to 2 unused). -/
private def ks : List ℕ := [0, 0, 0, 8, 11, 1, 10, 4, 231, 704, 84]

/-- The bases of the certificates. -/
private def bs : List ℕ := [0, 0, 0, 14, 13, 11, 13, 19, 13, 13, 11]

/-- The prime divisors of `30 k`. -/
private def ls : List (List ℕ) := [[], [], [], [2, 3, 5], [2, 3, 5, 11], [2, 3, 5], [2, 3, 5], [2, 3, 5], [2, 3, 5, 7, 11], [2, 3, 5, 11], [2, 3, 5, 7]]

set_option maxRecDepth 100000 in
private theorem table : ∀ m : ℕ, m < 11 → 3 ≤ m →
    0 < ks.getD m 0 ∧ cert (30 * ks.getD m 0) (2 ^ m) (bs.getD m 0) (ls.getD m []) = true := by
  decide +kernel

end A138220Bounded

theorem OMA.solution : OMA.R_oeis_a138220_R1.H1 := by
  intro m lo hi
  obtain ⟨hk, hc⟩ := A138220Bounded.table m (by omega) lo
  exact ⟨_, hk, A138220Bounded.cert_sound _ _ _ _ hc⟩
