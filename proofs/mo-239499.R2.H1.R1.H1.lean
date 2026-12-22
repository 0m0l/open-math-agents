import OMAReductions.R_mo_239499_R2_H1_R1
import Mathlib

/-!
# The finite half-gcd range for MathOverflow 239499

Lean proof by @dkkn96 of the finite step in @AndrewG179's half-gcd reduction.
The original question is by Guest_2015, formalized by @bmander. The semiprime
reduction is due to @wtho704. The restrictions on the prime factors modulo
4 and 8 appear in @mattalldianhr's parent desk note 494894.

A putative square forces k to be 2 modulo 4 and 2*k to divide n^2+3.
The possible residues leave 18 exponents. Lucas certificates verify the
factorizations of 2^k+1, and an integer square-root test excludes all the
prime pairs satisfying the ordering and half-gcd constraints.
-/

namespace MO239499Residues

private theorem factor_mod_four {p n : Nat} (hp : p.Prime) (hb : 2 < p)
    (hd : p ∣ 4 + n^2) : p % 4 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnz : (2 : ZMod p) ≠ 0 := by
    change ((2 : Nat) : ZMod p) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hb)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have he : (n : ZMod p)^2 = -(2 : ZMod p)^2 := by linear_combination hz
  have hnot := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hnz he
  have ho := hp.eq_two_or_odd
  omega

theorem half_gcd_constraints {k p q n : Nat} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hg : Nat.gcd ((p-1)/2) ((q-1)/2) = k)
    (hodd : n % 2 = 1) (heq : p*q = 4+n^2) :
    k % 4 = 2 ∧ 2*k ∣ n^2+3 := by
  have hp4 := factor_mod_four hp hp2 (heq ▸ dvd_mul_right p q)
  have hq4 := factor_mod_four hq hq2 (heq ▸ dvd_mul_left q p)
  have heven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have dp := Nat.gcd_dvd_left ((p-1)/2) ((q-1)/2)
  have dq := Nat.gcd_dvd_right ((p-1)/2) ((q-1)/2)
  rw [hg] at dp dq
  obtain ⟨i, hi⟩ := dp
  obtain ⟨j, hj⟩ := dq
  have ep : p = 2 * (k*i) + 1 := by omega
  have eq : q = 2 * (k*j) + 1 := by omega
  have hd : 2*k ∣ n^2+3 := by
    refine ⟨i*q+j, ?_⟩
    calc
      n^2+3 = p*q-1 := by omega
      _ = 2*k*(i*q+j) := by
        conv_lhs => rw [ep, add_mul, one_mul, eq]
        rw [eq]
        ring_nf
        omega
  refine ⟨?_, hd⟩
  have h8 : (n^2+3)%8 = 4 := by
    have hn : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rw [Nat.add_mod, Nat.pow_mod]
    rcases hn with h | h | h | h <;> norm_num [h]
  have h4 : ¬ 4 ∣ k := by
    intro h
    obtain ⟨t, ht⟩ := h
    have hd8 : 8 ∣ 2*k := ⟨t, by rw [ht]; ring⟩
    have := Nat.mod_eq_zero_of_dvd (hd8.trans hd)
    omega
  omega

set_option maxRecDepth 16384 in
private theorem residue_table : ∀ k : Fin 215, 6 < k.val → k.val % 4 = 2 →
    (∃ i : Fin (2*k.val), (i.val^2+3) % (2*k.val) = 0) →
    k.val ∈ ([14,26,38,42,62,74,78,86,98,114,122,134,146,158,182,186,194,206] : List Nat) := by
  decide +kernel

theorem possible_k {k p q n : Nat} (hk0 : 6 < k) (hk1 : k ≤ 214)
    (hp : p ∈ (2^k+1 : Nat).primeFactors) (hq : q ∈ (2^k+1 : Nat).primeFactors)
    (hb : 73 < p) (hord : p ≤ q) (hg : Nat.gcd ((p-1)/2) ((q-1)/2) = k)
    (hodd : n % 2 = 1) (heq : p*q = 4+n^2) :
    k ∈ ([14,26,38,42,62,74,78,86,98,114,122,134,146,158,182,186,194,206] : List Nat) := by
  obtain ⟨hk, hd⟩ := half_gcd_constraints (Nat.mem_primeFactors.mp hp).1
    (Nat.mem_primeFactors.mp hq).1 (by omega) (by omega) hg hodd heq
  apply residue_table ⟨k, by omega⟩ hk0 hk
  refine ⟨⟨n % (2*k), Nat.mod_lt _ (by omega)⟩, ?_⟩
  change ((n % (2*k)) ^ 2 + 3) % (2*k) = 0
  have he := Nat.add_mod_eq_add_mod_right 3 (Nat.pow_mod n 2 (2*k)).symm
  exact he.trans (Nat.mod_eq_zero_of_dvd hd)


end MO239499Residues

namespace MO239499Finite

private abbrev CertifiedPrime := {p : ℕ // p.Prime}

private def vals (f : List CertifiedPrime) : List ℕ := f.map Subtype.val

private theorem factor_member {p : ℕ} (f : List CertifiedPrime) (hp : p.Prime)
    (hd : p ∣ (vals f).prod) : p ∈ vals f := by
  obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  have he := (Nat.prime_dvd_prime_iff_eq hp a.property).mp hpx
  exact he ▸ List.mem_map.mpr ⟨a, ha, rfl⟩

private theorem binpow_eq {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- A Lucas certificate with a list of the prime factors of n-1, with multiplicity. -/
private theorem lucas (n a : ℕ) (f : List CertifiedPrime)
    (hm : (vals f).prod = n-1)
    (h₁ : npowBinRec (n-1) (a : ZMod n) = 1)
    (h₂ : ∀ p ∈ vals f, npowBinRec ((n-1)/p) (a : ZMod n) ≠ 1) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · simpa only [binpow_eq] using h₁
  · intro p hp hd
    rw [← hm] at hd
    simpa only [binpow_eq] using h₂ p (factor_member f hp hd)

private theorem prime2 : Nat.Prime 2 := by decide +kernel

private theorem prime3 : Nat.Prime 3 := by decide +kernel

private theorem prime5 : Nat.Prime 5 := by decide +kernel

private theorem prime7 : Nat.Prime 7 := by decide +kernel

private theorem prime11 : Nat.Prime 11 := by decide +kernel

private theorem prime13 : Nat.Prime 13 := by decide +kernel

private theorem prime17 : Nat.Prime 17 := by decide +kernel

private theorem prime19 : Nat.Prime 19 := by decide +kernel

private theorem prime23 : Nat.Prime 23 := by decide +kernel

private theorem prime29 : Nat.Prime 29 := by decide +kernel

private theorem prime31 : Nat.Prime 31 := by decide +kernel

private theorem prime37 : Nat.Prime 37 := by decide +kernel

private theorem prime41 : Nat.Prime 41 := by decide +kernel

private theorem prime43 : Nat.Prime 43 := by decide +kernel

private theorem prime47 : Nat.Prime 47 := by decide +kernel

private theorem prime53 : Nat.Prime 53 := by decide +kernel

private theorem prime59 : Nat.Prime 59 := by decide +kernel

private theorem prime61 : Nat.Prime 61 := by decide +kernel

private theorem prime67 : Nat.Prime 67 := by decide +kernel

private theorem prime71 : Nat.Prime 71 := by decide +kernel

private theorem prime73 : Nat.Prime 73 := by decide +kernel

private theorem prime79 : Nat.Prime 79 := by decide +kernel

private theorem prime83 : Nat.Prime 83 := by decide +kernel

private theorem prime97 : Nat.Prime 97 := by decide +kernel

private theorem prime101 : Nat.Prime 101 := by decide +kernel

private theorem prime103 : Nat.Prime 103 := by decide +kernel

private theorem prime107 : Nat.Prime 107 := by decide +kernel

private theorem prime109 : Nat.Prime 109 := by decide +kernel

private theorem prime113 : Nat.Prime 113 := by decide +kernel

private theorem prime127 : Nat.Prime 127 := by decide +kernel

private theorem prime131 : Nat.Prime 131 := by decide +kernel

private theorem prime137 : Nat.Prime 137 := by decide +kernel

private theorem prime139 : Nat.Prime 139 := by decide +kernel

private theorem prime149 : Nat.Prime 149 := by decide +kernel

private theorem prime151 : Nat.Prime 151 := by decide +kernel

private theorem prime157 : Nat.Prime 157 := by decide +kernel

private theorem prime173 : Nat.Prime 173 := by decide +kernel

private theorem prime181 : Nat.Prime 181 := by decide +kernel

private theorem prime197 : Nat.Prime 197 := by decide +kernel

private theorem prime223 : Nat.Prime 223 := by decide +kernel

private theorem prime229 : Nat.Prime 229 := by decide +kernel

private theorem prime241 : Nat.Prime 241 := by decide +kernel

private theorem prime251 : Nat.Prime 251 := by decide +kernel

private theorem prime257 : Nat.Prime 257 := by decide +kernel

private theorem prime269 : Nat.Prime 269 := by decide +kernel

private theorem prime281 : Nat.Prime 281 := by decide +kernel

private theorem prime293 : Nat.Prime 293 := by decide +kernel

private theorem prime313 : Nat.Prime 313 := by decide +kernel

private theorem prime317 : Nat.Prime 317 := by decide +kernel

private theorem prime331 : Nat.Prime 331 := by decide +kernel

private theorem prime337 : Nat.Prime 337 := by decide +kernel

private theorem prime349 : Nat.Prime 349 := by decide +kernel

private theorem prime353 : Nat.Prime 353 := by decide +kernel

private theorem prime373 : Nat.Prime 373 := by decide +kernel

private theorem prime389 : Nat.Prime 389 := by decide +kernel

private theorem prime457 : Nat.Prime 457 := by decide +kernel

private theorem prime593 : Nat.Prime 593 := by decide +kernel

private theorem prime727 : Nat.Prime 727 := by decide +kernel

private theorem prime733 : Nat.Prime 733 := by decide +kernel

private theorem prime1049 : Nat.Prime 1049 := by decide +kernel

private theorem prime1093 : Nat.Prime 1093 := by decide +kernel

private theorem prime1163 : Nat.Prime 1163 := by decide +kernel

private theorem prime1249 : Nat.Prime 1249 := by decide +kernel

private theorem prime1429 : Nat.Prime 1429 := by decide +kernel

private theorem prime1483 : Nat.Prime 1483 := by decide +kernel

private theorem prime1543 : Nat.Prime 1543 := 
  lucas 1543 5 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1613 : Nat.Prime 1613 := 
  lucas 1613 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1709 : Nat.Prime 1709 := 
  lucas 1709 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1951 : Nat.Prime 1951 := 
  lucas 1951 3 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1973 : Nat.Prime 1973 := 
  lucas 1973 2 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2371 : Nat.Prime 2371 := 
  lucas 2371 2 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2503 : Nat.Prime 2503 := 
  lucas 2503 3 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2539 : Nat.Prime 2539 := 
  lucas 2539 2 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2621 : Nat.Prime 2621 := 
  lucas 2621 2 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2801 : Nat.Prime 2801 := 
  lucas 2801 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2953 : Nat.Prime 2953 := 
  lucas 2953 13 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3121 : Nat.Prime 3121 := 
  lucas 3121 7 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3461 : Nat.Prime 3461 := 
  lucas 3461 2 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3851 : Nat.Prime 3851 := 
  lucas 3851 2 [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3881 : Nat.Prime 3881 := 
  lucas 3881 13 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3947 : Nat.Prime 3947 := 
  lucas 3947 2 [⟨2, prime2⟩, ⟨1973, prime1973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4027 : Nat.Prime 4027 := 
  lucas 4027 3 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4657 : Nat.Prime 4657 := 
  lucas 4657 15 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4733 : Nat.Prime 4733 := 
  lucas 4733 5 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5233 : Nat.Prime 5233 := 
  lucas 5233 10 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5303 : Nat.Prime 5303 := 
  lucas 5303 5 [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5419 : Nat.Prime 5419 := 
  lucas 5419 3 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5581 : Nat.Prime 5581 := 
  lucas 5581 6 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5821 : Nat.Prime 5821 := 
  lucas 5821 6 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7703 : Nat.Prime 7703 := 
  lucas 7703 5 [⟨2, prime2⟩, ⟨3851, prime3851⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8191 : Nat.Prime 8191 := 
  lucas 8191 17 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8681 : Nat.Prime 8681 := 
  lucas 8681 15 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9929 : Nat.Prime 9929 := 
  lucas 9929 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10607 : Nat.Prime 10607 := 
  lucas 10607 5 [⟨2, prime2⟩, ⟨5303, prime5303⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12503 : Nat.Prime 12503 := 
  lucas 12503 5 [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12973 : Nat.Prime 12973 := 
  lucas 12973 14 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14449 : Nat.Prime 14449 := 
  lucas 14449 22 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14831 : Nat.Prime 14831 := 
  lucas 14831 11 [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1483, prime1483⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15727 : Nat.Prime 15727 := 
  lucas 15727 3 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2621, prime2621⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21841 : Nat.Prime 21841 := 
  lucas 21841 11 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25391 : Nat.Prime 25391 := 
  lucas 25391 7 [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2539, prime2539⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime34283 : Nat.Prime 34283 := 
  lucas 34283 2 [⟨2, prime2⟩, ⟨61, prime61⟩, ⟨281, prime281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38767 : Nat.Prime 38767 := 
  lucas 38767 5 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime41201 : Nat.Prime 41201 := 
  lucas 41201 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime49477 : Nat.Prime 49477 := 
  lucas 49477 11 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime68567 : Nat.Prime 68567 := 
  lucas 68567 5 [⟨2, prime2⟩, ⟨34283, prime34283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime78941 : Nat.Prime 78941 := 
  lucas 78941 2 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨3947, prime3947⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime83761 : Nat.Prime 83761 := 
  lucas 83761 11 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101653 : Nat.Prime 101653 := 
  lucas 101653 5 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime107843 : Nat.Prime 107843 := 
  lucas 107843 2 [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7703, prime7703⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime109097 : Nat.Prime 109097 := 
  lucas 109097 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1049, prime1049⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime109717 : Nat.Prime 109717 := 
  lucas 109717 5 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨41, prime41⟩, ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime121369 : Nat.Prime 121369 := 
  lucas 121369 7 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨389, prime389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime131101 : Nat.Prime 131101 := 
  lucas 131101 17 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime148471 : Nat.Prime 148471 := 
  lucas 148471 3 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime160969 : Nat.Prime 160969 := 
  lucas 160969 11 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨353, prime353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime162917 : Nat.Prime 162917 := 
  lucas 162917 2 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime174763 : Nat.Prime 174763 := 
  lucas 174763 17 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime185243 : Nat.Prime 185243 := 
  lucas 185243 2 [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨4027, prime4027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime215687 : Nat.Prime 215687 := 
  lucas 215687 5 [⟨2, prime2⟩, ⟨107843, prime107843⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime281651 : Nat.Prime 281651 := 
  lucas 281651 6 [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨43, prime43⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime384773 : Nat.Prime 384773 := 
  lucas 384773 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime500177 : Nat.Prime 500177 := 
  lucas 500177 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨727, prime727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime525313 : Nat.Prime 525313 := 
  lucas 525313 5 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime593627 : Nat.Prime 593627 := 
  lucas 593627 2 [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime631529 : Nat.Prime 631529 := 
  lucas 631529 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨78941, prime78941⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime658303 : Nat.Prime 658303 := 
  lucas 658303 6 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨109717, prime109717⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime855739 : Nat.Prime 855739 := 
  lucas 855739 2 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1725497 : Nat.Prime 1725497 := 
  lucas 1725497 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨215687, prime215687⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2852249 : Nat.Prime 2852249 := 
  lucas 2852249 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨31, prime31⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3456749 : Nat.Prime 3456749 := 
  lucas 3456749 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨61, prime61⟩, ⟨457, prime457⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5704499 : Nat.Prime 5704499 := 
  lucas 5704499 2 [⟨2, prime2⟩, ⟨2852249, prime2852249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15152453 : Nat.Prime 15152453 := 
  lucas 15152453 11 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨41, prime41⟩, ⟨67, prime67⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17325013 : Nat.Prime 17325013 := 
  lucas 17325013 7 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨103, prime103⟩, ⟨107, prime107⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25173179 : Nat.Prime 25173179 := 
  lucas 25173179 2 [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨31, prime31⟩, ⟨127, prime127⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36558773 : Nat.Prime 36558773 := 
  lucas 36558773 2 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨43, prime43⟩, ⟨12503, prime12503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42875177 : Nat.Prime 42875177 := 
  lucas 42875177 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨67, prime67⟩, ⟨1951, prime1951⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime184481113 : Nat.Prime 184481113 := 
  lucas 184481113 15 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨83, prime83⟩, ⟨2503, prime2503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime231769777 : Nat.Prime 231769777 := 
  lucas 231769777 5 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨103, prime103⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime311570027 : Nat.Prime 311570027 := 
  lucas 311570027 2 [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨149, prime149⟩, ⟨1163, prime1163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime520379897 : Nat.Prime 520379897 := 
  lucas 520379897 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨631529, prime631529⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime568210697 : Nat.Prime 568210697 := 
  lucas 568210697 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨83, prime83⟩, ⟨855739, prime855739⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime715827883 : Nat.Prime 715827883 := 
  lucas 715827883 5 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨151, prime151⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime916978591 : Nat.Prime 916978591 := 
  lucas 916978591 11 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨59, prime59⟩, ⟨5233, prime5233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2559066073 : Nat.Prime 2559066073 := 
  lucas 2559066073 15 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨67, prime67⟩, ⟨83761, prime83761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3555339061 : Nat.Prime 3555339061 := 
  lucas 3555339061 6 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨97, prime97⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4959325597 : Nat.Prime 4959325597 := 
  lucas 4959325597 6 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨97, prime97⟩, ⟨185243, prime185243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19707683773 : Nat.Prime 19707683773 := 
  lucas 19707683773 5 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨281651, prime281651⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime275415303169 : Nat.Prime 275415303169 := 
  lucas 275415303169 7 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨174763, prime174763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime368140581013 : Nat.Prime 368140581013 := 
  lucas 368140581013 6 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨12973, prime12973⟩, ⟨38767, prime38767⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime394563864677 : Nat.Prime 394563864677 := 
  lucas 394563864677 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨97, prime97⟩, ⟨14831, prime14831⟩, ⟨68567, prime68567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime667055378149 : Nat.Prime 667055378149 := 
  lucas 667055378149 6 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨251, prime251⟩, ⟨1049, prime1049⟩, ⟨3461, prime3461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1759217765581 : Nat.Prime 1759217765581 := 
  lucas 1759217765581 6 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨41, prime41⟩, ⟨43, prime43⟩, ⟨5419, prime5419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4981857697937 : Nat.Prime 4981857697937 := 
  lucas 4981857697937 5 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨127, prime127⟩, ⟨337, prime337⟩, ⟨148471, prime148471⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5364759977671 : Nat.Prime 5364759977671 := 
  lucas 5364759977671 6 [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨2801, prime2801⟩, ⟨1725497, prime1725497⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7390441040441 : Nat.Prime 7390441040441 := 
  lucas 7390441040441 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨593, prime593⟩, ⟨311570027, prime311570027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9739278030221 : Nat.Prime 9739278030221 := 
  lucas 9739278030221 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨17, prime17⟩, ⟨67, prime67⟩, ⟨2371, prime2371⟩, ⟨10607, prime10607⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14780882080883 : Nat.Prime 14780882080883 := 
  lucas 14780882080883 2 [⟨2, prime2⟩, ⟨7390441040441, prime7390441040441⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17637260034881 : Nat.Prime 17637260034881 := 
  lucas 17637260034881 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨97, prime97⟩, ⟨568210697, prime568210697⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime649301712182209 : Nat.Prime 649301712182209 := 
  lucas 649301712182209 13 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨73, prime73⟩, ⟨15727, prime15727⟩, ⟨109097, prime109097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime951088215727633 : Nat.Prime 951088215727633 := 
  lucas 951088215727633 5 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨25391, prime25391⟩, ⟨25173179, prime25173179⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8861085190774909 : Nat.Prime 8861085190774909 := 
  lucas 8861085190774909 6 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨1543, prime1543⟩, ⟨2953, prime2953⟩, ⟨593627, prime593627⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime473000157711296729 : Nat.Prime 473000157711296729 := 
  lucas 473000157711296729 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨107, prime107⟩, ⟨5364759977671, prime5364759977671⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime556338525912325157 : Nat.Prime 556338525912325157 := 
  lucas 556338525912325157 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨37, prime37⟩, ⟨658303, prime658303⟩, ⟨5704499, prime5704499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4611545283086450689 : Nat.Prime 4611545283086450689 := 
  lucas 4611545283086450689 11 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨151, prime151⟩, ⟨715827883, prime715827883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime381364611866507317969 : Nat.Prime 381364611866507317969 := 
  lucas 381364611866507317969 11 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩, ⟨36558773, prime36558773⟩, ⟨916978591, prime916978591⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9444732965601851473921 : Nat.Prime 9444732965601851473921 := 
  lucas 9444732965601851473921 23 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨37, prime37⟩, ⟨73, prime73⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime117070097457656623005977 : Nat.Prime 117070097457656623005977 := 
  lucas 117070097457656623005977 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨59, prime59⟩, ⟨103, prime103⟩, ⟨162917, prime162917⟩, ⟨14780882080883, prime14780882080883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime604462909806215075725313 : Nat.Prime 604462909806215075725313 := 
  lucas 604462909806215075725313 3 [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨79, prime79⟩, ⟨8191, prime8191⟩, ⟨121369, prime121369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rows : List (ℕ × List CertifiedPrime) := [
  (14, [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩]),
  (26, [⟨5, prime5⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨1613, prime1613⟩]),
  (38, [⟨5, prime5⟩, ⟨229, prime229⟩, ⟨457, prime457⟩, ⟨525313, prime525313⟩]),
  (42, [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨1429, prime1429⟩, ⟨14449, prime14449⟩]),
  (62, [⟨5, prime5⟩, ⟨5581, prime5581⟩, ⟨8681, prime8681⟩, ⟨49477, prime49477⟩, ⟨384773, prime384773⟩]),
  (74, [⟨5, prime5⟩, ⟨149, prime149⟩, ⟨593, prime593⟩, ⟨184481113, prime184481113⟩, ⟨231769777, prime231769777⟩]),
  (78, [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨313, prime313⟩, ⟨1249, prime1249⟩, ⟨1613, prime1613⟩, ⟨3121, prime3121⟩, ⟨21841, prime21841⟩]),
  (86, [⟨5, prime5⟩, ⟨173, prime173⟩, ⟨101653, prime101653⟩, ⟨500177, prime500177⟩, ⟨1759217765581, prime1759217765581⟩]),
  (98, [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨197, prime197⟩, ⟨19707683773, prime19707683773⟩, ⟨4981857697937, prime4981857697937⟩]),
  (114, [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨229, prime229⟩, ⟨457, prime457⟩, ⟨131101, prime131101⟩, ⟨160969, prime160969⟩, ⟨525313, prime525313⟩, ⟨275415303169, prime275415303169⟩]),
  (122, [⟨5, prime5⟩, ⟨733, prime733⟩, ⟨1709, prime1709⟩, ⟨3456749, prime3456749⟩, ⟨368140581013, prime368140581013⟩, ⟨667055378149, prime667055378149⟩]),
  (134, [⟨5, prime5⟩, ⟨269, prime269⟩, ⟨15152453, prime15152453⟩, ⟨42875177, prime42875177⟩, ⟨2559066073, prime2559066073⟩, ⟨9739278030221, prime9739278030221⟩]),
  (146, [⟨5, prime5⟩, ⟨293, prime293⟩, ⟨9929, prime9929⟩, ⟨649301712182209, prime649301712182209⟩, ⟨9444732965601851473921, prime9444732965601851473921⟩]),
  (158, [⟨5, prime5⟩, ⟨317, prime317⟩, ⟨381364611866507317969, prime381364611866507317969⟩, ⟨604462909806215075725313, prime604462909806215075725313⟩]),
  (182, [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨53, prime53⟩, ⟨113, prime113⟩, ⟨157, prime157⟩, ⟨1093, prime1093⟩, ⟨1093, prime1093⟩, ⟨1613, prime1613⟩, ⟨4733, prime4733⟩, ⟨8861085190774909, prime8861085190774909⟩, ⟨556338525912325157, prime556338525912325157⟩]),
  (186, [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨373, prime373⟩, ⟨5581, prime5581⟩, ⟨8681, prime8681⟩, ⟨49477, prime49477⟩, ⟨384773, prime384773⟩, ⟨951088215727633, prime951088215727633⟩, ⟨4611545283086450689, prime4611545283086450689⟩]),
  (194, [⟨5, prime5⟩, ⟨389, prime389⟩, ⟨3881, prime3881⟩, ⟨4657, prime4657⟩, ⟨5821, prime5821⟩, ⟨3555339061, prime3555339061⟩, ⟨4959325597, prime4959325597⟩, ⟨394563864677, prime394563864677⟩, ⟨17637260034881, prime17637260034881⟩]),
  (206, [⟨5, prime5⟩, ⟨41201, prime41201⟩, ⟨17325013, prime17325013⟩, ⟨520379897, prime520379897⟩, ⟨473000157711296729, prime473000157711296729⟩, ⟨117070097457656623005977, prime117070097457656623005977⟩])]

def exponents : List ℕ := [14, 26, 38, 42, 62, 74, 78, 86, 98, 114, 122, 134, 146, 158, 182, 186, 194, 206]

private theorem rows_checked : ∀ row ∈ rows,
    (vals row.2).prod = 2^row.1+1 ∧
    ∀ p ∈ vals row.2, ∀ q ∈ vals row.2, 73 < p → p ≤ q →
      Nat.gcd ((p-1)/2) ((q-1)/2) = row.1 →
      (p*q-4).sqrt ^ 2 ≠ p*q-4 := by decide +kernel

/-- Each row gives the entire prime factorization and rules out the square
for every pair satisfying the half-gcd and order constraints. -/
theorem exclusion {k p q n : ℕ} (hk : k ∈ exponents)
    (hp : p ∈ (2^k+1 : ℕ).primeFactors) (hq : q ∈ (2^k+1 : ℕ).primeFactors)
    (hb : 73 < p) (hle : p ≤ q) (hg : Nat.gcd ((p-1)/2) ((q-1)/2) = k) :
    p*q ≠ 4+n^2 := by
  have hmem : k ∈ rows.map Prod.fst := hk
  obtain ⟨⟨j,f⟩, hrow, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hm, nonsquare⟩ := rows_checked _ hrow
  obtain ⟨hp', dp, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq', dq, _⟩ := Nat.mem_primeFactors.mp hq
  have ep : (vals f).prod = 2^j+1 := hm
  rw [← ep] at dp dq
  have hh := nonsquare p (factor_member f hp' dp) q (factor_member f hq' dq) hb hle hg
  intro he
  have he' : p*q-4 = n^2 := by omega
  simp [he'] at hh

end MO239499Finite

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1.H1 := by
  intro k hk0 hk1 p hp q hq hb hle hg n hodd heq
  have hk := MO239499Residues.possible_k hk0 hk1 hp hq hb hle hg hodd heq
  exact MO239499Finite.exclusion hk hp hq hb hle hg heq
