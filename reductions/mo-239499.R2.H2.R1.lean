import OMAReductions.R_mo_239499_R2
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PowModTotient

/-!
# Squarefree and repeated factors in the square-plus-four test

When an odd square plus four passes the negative Euler test, the order of
two modulo each prime factor divides the number minus one and has two
factors of two. For squarefree candidates these local order conditions
also imply the test by prime factorization. If a prime repeats, it must
be a base-two Wieferich prime. This splits the remaining case according
to whether there is a repeated prime factor.
-/

namespace OMA.R_mo_239499_R2_H2_R1

private theorem square_plus_four_mod_eight {n : ℕ} (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h with h | h | h | h <;> norm_num [h]

private theorem passing_order_at_factor {n r : ℕ} (hn : n % 2 = 1) (hr : r.Prime)
    (hrN : r ∣ 4 + n ^ 2)
    (hpass : 4 + n ^ 2 ∣ 2 ^ ((4 + n ^ 2 - 1) / 2) + 1) :
    let d := orderOf (2 : ZMod r)
    d ∣ 4 + n ^ 2 - 1 ∧ 4 ∣ d ∧ ¬ 8 ∣ d := by
  let N := 4 + n ^ 2
  let d := orderOf (2 : ZMod r)
  have he : N % 8 = 5 := square_plus_four_mod_eight hn
  have hz := (ZMod.natCast_eq_zero_iff _ r).2 (hrN.trans hpass)
  push_cast at hz
  have hneg : (2 : ZMod r) ^ ((N - 1) / 2) = -1 := eq_neg_of_add_eq_zero_left hz
  have hne : (-1 : ZMod r) ≠ 1 := by
    intro h
    have hzero : (2 : ZMod r) = 0 := by
      calc
        _ = (-1 : ZMod r) + 1 := by rw [h]; norm_num
        _ = _ := neg_add_cancel _
    have hd := (ZMod.natCast_eq_zero_iff 2 r).1 (by exact_mod_cast hzero)
    have h2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd
    have hodd := Nat.mod_eq_zero_of_dvd (h2 ▸ hrN : 2 ∣ N)
    omega
  have hfer : (2 : ZMod r) ^ (N - 1) = 1 := by
    conv_lhs => rw [show N - 1 = ((N - 1) / 2) * 2 by omega]
    rw [pow_mul, hneg]
    ring
  have hd : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hfer
  have hdn : ¬ d ∣ (N - 1) / 2 := by
    intro h
    exact hne (hneg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hfour : 4 ∣ d := by
    obtain ⟨k, hk⟩ := hd
    have hkodd : k % 2 = 1 := by
      by_contra h
      have hke : k = 2 * (k / 2) := by omega
      refine hdn ⟨k / 2, ?_⟩
      have hmul : d * k = 2 * (d * (k / 2)) := by
        conv_lhs => rw [hke]
        ring
      omega
    have hkcop : k.Coprime 2 :=
      Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hkodd)
    have hk4 : Nat.Coprime 4 k := by
      simpa using (hkcop.pow_right 2).symm
    have hd4 : 4 ∣ N - 1 := ⟨(N - 1) / 4, by omega⟩
    rw [hk] at hd4
    exact hk4.dvd_of_dvd_mul_right hd4
  have hnot8 : ¬ 8 ∣ d := by
    intro h
    have he0 := Nat.mod_eq_zero_of_dvd (h.trans hd)
    omega
  exact ⟨hd, hfour, hnot8⟩

private theorem fermat_at_factor {N m : ℕ} (hodd : N % 2 = 1) (hm : m ∣ N)
    (hpass : N ∣ 2 ^ ((N - 1) / 2) + 1) : (2 : ZMod m)^(N - 1) = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ m).2 (hm.trans hpass)
  push_cast at hz
  have hneg : (2 : ZMod m)^((N - 1)/2) = -1 := eq_neg_of_add_eq_zero_left hz
  conv_lhs => rw [show N - 1 = ((N - 1) / 2) * 2 by omega]
  rw [pow_mul, hneg]
  ring

private theorem repeated_factor_wieferich {N r : ℕ} (hodd : N % 2 = 1) (hr : r.Prime)
    (hr2 : r^2 ∣ N) (hpass : N ∣ 2 ^ ((N - 1) / 2) + 1) :
    r^2 ∣ 2^(r - 1) - 1 := by
  have hrN : r ∣ N := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hr2
  have hrc : ¬ 2 ∣ r := by
    intro h
    have h2 := Nat.mod_eq_zero_of_dvd (h.trans hrN)
    omega
  have hp : (2 : ℕ).Coprime (r^2) :=
    (Nat.prime_two.coprime_iff_not_dvd.2 hrc).pow_right 2
  let u : ZMod (r^2) := 2
  have hfer : u^(N - 1) = 1 := fermat_at_factor hodd hr2 hpass
  have hn : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hfer
  have hnot : ¬ r ∣ N - 1 := by
    intro h
    have h1 := Nat.dvd_sub hrN h
    rw [show N - (N - 1) = 1 by omega] at h1
    exact hr.not_dvd_one h1
  have hcop : Nat.Coprime (orderOf u) r :=
    (hr.coprime_iff_not_dvd.2 (fun h => hnot (h.trans hn))).symm
  have ht : u^((r^2).totient) = 1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ (r^2)).2 (Nat.ModEq.pow_totient hp)
    simpa [u] using he
  have ht' : (r^2).totient = r * (r - 1) := by
    simpa only [pow_one] using Nat.totient_prime_pow_succ hr 1
  have hd : orderOf u ∣ r * (r - 1) := by rw [← ht']; exact orderOf_dvd_of_pow_eq_one ht
  have hf : u^(r - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_left hd)
  apply (ZMod.natCast_eq_zero_iff _ (r^2)).mp
  have h1 : 1 ≤ (2 : ℕ)^(r - 1) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  change u^(r - 1) - 1 = 0
  rw [hf, sub_self]

/-- Rule out squarefree candidates through their local multiplicative orders. -/
def H1 : Prop := ∀ n a b c : ℕ, n % 2 = 1 → 2 ≤ a → 2 ≤ b → 2 ≤ c →
  4 + n ^ 2 = a * b * c → Squarefree (4 + n ^ 2) →
  (∀ r : ℕ, r.Prime → r ∣ 4 + n ^ 2 →
    orderOf (2 : ZMod r) ∣ n ^ 2 + 3 ∧ 4 ∣ orderOf (2 : ZMod r)) → False

/-- Rule out repeated-prime candidates whose repeated primes are all Wieferich. -/
def H2 : Prop := ∀ n a b c : ℕ, n % 2 = 1 → 2 ≤ a → 2 ≤ b → 2 ≤ c →
  4 + n ^ 2 = a * b * c → (∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ 4 + n ^ 2) →
  (∀ r : ℕ, r.Prime → r ^ 2 ∣ 4 + n ^ 2 → r ^ 2 ∣ 2 ^ (r - 1) - 1) →
  (∀ r : ℕ, r.Prime → r ∣ 4 + n ^ 2 →
    orderOf (2 : ZMod r) ∣ n ^ 2 + 3 ∧ 4 ∣ orderOf (2 : ZMod r)) →
  ¬ (4 + n ^ 2 ∣ 2 ^ ((4 + n ^ 2 - 1) / 2) + 1)

theorem main : H1 → H2 → OMA.R_mo_239499_R2.H2 := by
  intro hs hr n a b c hn ha hb hc he _ hpass
  have hord : ∀ r : ℕ, r.Prime → r ∣ 4 + n ^ 2 →
      orderOf (2 : ZMod r) ∣ n ^ 2 + 3 ∧ 4 ∣ orderOf (2 : ZMod r) := by
    intro r hpr hdiv
    obtain ⟨hd, hf, _⟩ := passing_order_at_factor hn hpr hdiv hpass
    rw [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] at hd
    exact ⟨hd, hf⟩
  by_cases hsf : Squarefree (4 + n ^ 2)
  · exact hs n a b c hn ha hb hc he hsf hord
  · have hrep : ∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ 4 + n ^ 2 := by
      rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      simpa only [pow_two] using hsf
    have hodd : (4 + n ^ 2) % 2 = 1 := by
      rw [Nat.add_mod, Nat.pow_mod, hn]
    exact hr n a b c hn ha hb hc he hrep
      (fun _ hpr hdiv => repeated_factor_wieferich hodd hpr hdiv hpass) hord hpass

end OMA.R_mo_239499_R2_H2_R1
