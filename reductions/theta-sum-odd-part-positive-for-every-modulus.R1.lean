import OMAStatements.S_theta_sum_odd_part_positive_for_every_modulus
import Mathlib

/-!
# Reduction to primitive sums: Conjecture 1.1 at odd primes, and the composite moduli

For `n ≥ 1` let `A*(n)` be the primitive part of `A(n)`: the sum of `S(h, n)` over `1 ≤ h < n`
with `gcd(h, n) = 1` and `h + n` odd. Since `S(g r, g q) = S(r, q)` for odd `g` and odd `r + q`
(the summand has period `2q` in `j` with opposite values at `j` and `j + q`), sorting the `h` in
`A(k)` by `g = gcd(h, k)`, which is odd, gives

    A(k) = ∑_{g ∣ k, g odd} A*(k / g).

So `A(k) > 0` for every `k ≥ 2` follows from `A*(n) > 0` for every `n ≥ 2`; the term `g = 1` is
`A*(k)` and `A*(1) = 0`. For an odd prime `p` every `1 ≤ h < p` is prime to `p`, and `S(h, p) = 0`
for odd `h` (the terms `j` and `p - j` cancel), so `A*(p) = S(p) = ∑_{h=1}^{p-1} S(h, p)`. Also
`A*(2) = 1`.

* `H1` is Conjecture 1.1 of arXiv:2501.03234 (Berndt, Bhat, Meyer, Xie, Zaharescu): `S(p) > 0`
  for every odd prime `p`. On this site: `Arxiv.2501.03234.conjecture_1_1`, where `S'` is the same
  sum with the floor written as the floor of a rational number.
* `H2` is the new part: `A*(n) > 0` for every composite `n ≥ 4`.

Evidence for `H2` (exact integer computation, 23 December 2026, program and tables with the
proposer): `A*(n) > 0` for every `2 ≤ n ≤ 299999`; in that range `A*(n) ≥ φ(n)`, with equality
only at `n = 2, 3, 5`, and `A*(n) > 2 φ(n)` for `n > 233`. `H1 ∧ H2` is stronger than the
problem: it asks for each primitive sum to be positive, not only their sums over odd divisors.
The decomposition is Theorem 3(b) of the note at https://github.com/surjray/theta-sum-composite
(in Lean there: `ThetaSum.A_eq_sum_odd_divisors`), stated with the sum over all `h` prime to `n`;
the `h` with `h + n` even contribute `0`.
-/

open Finset

namespace OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1

open OMA.S_theta_sum_odd_part_positive_for_every_modulus

/-- Conjecture 1.1 of arXiv:2501.03234: `S(p) = ∑_{h=1}^{p-1} S(h, p) > 0` for every odd prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → 0 < ∑ h ∈ Ico 1 p, S h p

/-- The primitive part of `A(n)` is positive at every composite modulus. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ¬ n.Prime →
    0 < ∑ h ∈ (Ico 1 n).filter (fun h => Nat.Coprime h n ∧ Odd (h + n)), S h n

lemma S_def (h k : ℕ) : S h k = ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k) := rfl

/-! ### Scaling: `S(g r, g q) = S(r, q)` when `g` and `r + q` are odd -/

lemma summand_shift (r q : ℕ) (hq : 0 < q) (hodd : Odd (r + q)) (x : ℕ) :
    (-1 : ℤ) ^ (x + q + 1 + r * (x + q) / q) = - (-1 : ℤ) ^ (x + 1 + r * x / q) := by
  have e1 : r * (x + q) / q = r * x / q + r := by
    rw [Nat.mul_add, mul_comm r q, Nat.add_mul_div_left _ _ hq]
  have e2 : x + q + 1 + (r * x / q + r) = (x + 1 + r * x / q) + (r + q) := by ring
  rw [e1, e2, pow_add, hodd.neg_one_pow]
  ring

lemma block_sum (r q : ℕ) (hq : 0 < q) (hodd : Odd (r + q)) (c : ℕ) :
    ∑ i ∈ range (q + q), (-1 : ℤ) ^ (c + i + 1 + r * (c + i) / q) = 0 := by
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := summand_shift r q hq hodd (c + i)
  rw [show c + (q + i) = c + i + q by ring, h]
  ring

lemma sum_range_odd_mul (r q : ℕ) (hq : 0 < q) (hodd : Odd (r + q)) (s : ℕ) :
    ∑ j ∈ range ((2 * s + 1) * q), (-1 : ℤ) ^ (j + 1 + r * j / q)
      = ∑ j ∈ range q, (-1 : ℤ) ^ (j + 1 + r * j / q) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e : (2 * (s + 1) + 1) * q = (2 * s + 1) * q + (q + q) := by ring
    rw [e, Finset.sum_range_add, ih, block_sum r q hq hodd, add_zero]

lemma S_mul_of_odd (g r q : ℕ) (hq : 0 < q) (hg : Odd g) (hodd : Odd (r + q)) :
    S (g * r) (g * q) = S r q := by
  obtain ⟨s, rfl⟩ := hg
  have hgpos : 0 < 2 * s + 1 := by omega
  rw [S_def, S_def]
  have hsum : ∀ j, (-1 : ℤ) ^ (j + 1 + (2 * s + 1) * r * j / ((2 * s + 1) * q))
      = (-1 : ℤ) ^ (j + 1 + r * j / q) := by
    intro j
    rw [mul_assoc, Nat.mul_div_mul_left _ _ hgpos]
  rw [Finset.sum_congr rfl fun j _ => hsum j]
  have h1 : 1 ≤ (2 * s + 1) * q := Nat.mul_pos hgpos hq
  rw [Finset.sum_Ico_eq_sub _ h1, Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt hq),
    sum_range_odd_mul r q hq hodd s]

/-! ### `A(k)` as a sum of primitive parts over the odd divisors of `k` -/

lemma A_eq_sum_odd_divisors (k : ℕ) (hk : 0 < k) :
    A k = ∑ g ∈ (Nat.divisors k).filter (fun g => Odd g),
      ∑ r ∈ (Ico 1 (k / g)).filter (fun r => Nat.Coprime r (k / g) ∧ Odd (r + k / g)),
        S r (k / g) := by
  have hA : A k = ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)), S h k := rfl
  rw [hA]
  have hmaps : ∀ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
      Nat.gcd h k ∈ (Nat.divisors k).filter (fun g => Odd g) := by
    intro h hh
    simp only [mem_filter, mem_Ico] at hh
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.gcd_dvd_right h k, hk.ne'⟩, ?_⟩
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    have h2 : 2 ∣ Nat.gcd h k := even_iff_two_dvd.mp hne
    have hh2 : 2 ∣ h := h2.trans (Nat.gcd_dvd_left h k)
    have hk2 : 2 ∣ k := h2.trans (Nat.gcd_dvd_right h k)
    exact (Nat.not_even_iff_odd.mpr hh.2) (even_iff_two_dvd.mpr (Dvd.dvd.add hh2 hk2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [mem_filter, Nat.mem_divisors] at hg
  obtain ⟨⟨⟨q, hq⟩, -⟩, hgodd⟩ := hg
  have hgpos : 0 < g := hgodd.pos
  subst hq
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  rw [Nat.mul_div_cancel_left _ hgpos]
  refine Finset.sum_nbij' (fun h => h / g) (fun r => g * r) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    obtain ⟨⟨⟨h1, h2⟩, hpar⟩, hgcd⟩ := hh
    have hgh : g ∣ h := by
      have := Nat.gcd_dvd_left h (g * q)
      rwa [hgcd] at this
    obtain ⟨r, rfl⟩ := hgh
    rw [Nat.gcd_mul_left] at hgcd
    have hcop : Nat.gcd r q = 1 := Nat.eq_of_mul_eq_mul_left hgpos (by rw [hgcd, mul_one])
    show g * r / g ∈ _
    rw [Nat.mul_div_cancel_left _ hgpos]
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨?_, (Nat.mul_lt_mul_left hgpos).mp h2⟩, hcop, ?_⟩
    · rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        simp at h1
      · exact h0
    · rw [← Nat.mul_add] at hpar
      exact (Nat.odd_mul.mp hpar).2
  · intro r hr
    simp only [mem_filter, mem_Ico] at hr
    obtain ⟨⟨h1, h2⟩, hcop, hpar⟩ := hr
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨⟨Nat.mul_pos hgpos h1, (Nat.mul_lt_mul_left hgpos).mpr h2⟩, ?_⟩, ?_⟩
    · rw [← Nat.mul_add]
      exact hgodd.mul hpar
    · rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    obtain ⟨_, hgcd⟩ := hh
    have hgh : g ∣ h := by
      have := Nat.gcd_dvd_left h (g * q)
      rwa [hgcd] at this
    show g * (h / g) = h
    exact Nat.mul_div_cancel' hgh
  · intro r _
    show g * r / g = r
    exact Nat.mul_div_cancel_left r hgpos
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    obtain ⟨⟨⟨h1, h2⟩, hpar⟩, hgcd⟩ := hh
    have hgh : g ∣ h := by
      have := Nat.gcd_dvd_left h (g * q)
      rwa [hgcd] at this
    obtain ⟨r, rfl⟩ := hgh
    show S (g * r) (g * q) = S (g * r / g) q
    rw [Nat.mul_div_cancel_left _ hgpos]
    rw [← Nat.mul_add] at hpar
    exact S_mul_of_odd g r q hqpos hgodd (Nat.odd_mul.mp hpar).2

/-! ### Odd primes: `S(h, p) = 0` for odd `h`, so the primitive part is `S(p)` -/

lemma neg_one_pow_div {p : ℕ} (hodd : p % 2 = 1) (n : ℕ) :
    (-1 : ℤ) ^ (n / p) = (-1 : ℤ) ^ (n + n % p) := by
  have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have hp : Odd p := Nat.odd_iff.mpr hodd
  have h1 : n + n % p = p * (n / p) + (n % p + n % p) := by omega
  have he : Even (n % p + n % p) := ⟨n % p, rfl⟩
  rw [h1, pow_add, pow_mul, hp.neg_one_pow, he.neg_one_pow, mul_one]

lemma S_parity {p : ℕ} (hodd : p % 2 = 1) (h : ℕ) :
    S h p = ∑ j ∈ Ico 1 p, -((-1 : ℤ) ^ (j + h * j + h * j % p)) := by
  rw [S_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (-1 : ℤ) ^ (j + 1 + h * j / p) = -((-1 : ℤ) ^ j * (-1 : ℤ) ^ (h * j / p)) := by
    rw [pow_add, pow_succ]
    ring
  have e2 : (-1 : ℤ) ^ (j + h * j + h * j % p)
      = (-1 : ℤ) ^ j * (-1 : ℤ) ^ (h * j + h * j % p) := by
    rw [add_assoc, pow_add]
  rw [e1, e2, neg_one_pow_div hodd]

lemma mul_mod_reflect {p a x : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hx1 : 1 ≤ x) (hxp : x < p) :
    a * (p - x) % p + a * x % p = p := by
  have hpos : 0 < p := hp.pos
  have hne : a * x % p ≠ 0 := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2
    · exact ha h1
    · have := Nat.le_of_dvd (by omega) h2
      omega
  have h1 : a * (p - x) + a * x = a * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hxp.le]
  have hmod : (a * (p - x) % p + a * x % p) % p = 0 := by
    rw [← Nat.add_mod, h1]
    exact Nat.mul_mod_left a p
  have hlt1 : a * (p - x) % p < p := Nat.mod_lt _ hpos
  have hlt2 : a * x % p < p := Nat.mod_lt _ hpos
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero hmod) (by omega)

lemma S_odd_row {p h : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) (hh : h % 2 = 1) (h1 : 1 ≤ h)
    (hlt : h < p) : S h p = 0 := by
  have hnd : ¬ p ∣ h := fun hd => by
    have := Nat.le_of_dvd h1 hd
    omega
  rw [S_parity hodd]
  have hterm : ∀ j ∈ Ico 1 p,
      -((-1 : ℤ) ^ (j + h * j + h * j % p)) = -((-1 : ℤ) ^ (h * j % p)) := by
    intro j _
    have he : Even (j + h * j) := by
      have h2 : h * j % 2 = j % 2 := by
        rw [Nat.mul_mod, hh, one_mul, Nat.mod_mod]
      rw [Nat.even_iff]
      omega
    rw [pow_add, he.neg_one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hanti : ∀ j ∈ Ico 1 p,
      -((-1 : ℤ) ^ (h * (p - j) % p)) = -(-((-1 : ℤ) ^ (h * j % p))) := by
    intro j hj
    rw [mem_Ico] at hj
    have hm := mul_mod_reflect hp hnd hj.1 hj.2
    have hpar : (h * (p - j) % p) % 2 = (h * j % p + 1) % 2 := by omega
    rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two, pow_succ]
    ring
  have hreflect := Finset.sum_Ico_reflect (fun j => -((-1 : ℤ) ^ (h * j % p))) 1
    (m := p) (n := p) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at hreflect
  rw [Finset.sum_congr rfl hanti, Finset.sum_neg_distrib] at hreflect
  linarith

lemma prim_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∑ h ∈ (Ico 1 p).filter (fun h => Nat.Coprime h p ∧ Odd (h + p)), S h p
      = ∑ h ∈ Ico 1 p, S h p := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hz : ∑ h ∈ (Ico 1 p).filter (fun h => ¬ (Nat.Coprime h p ∧ Odd (h + p))), S h p = 0 := by
    refine Finset.sum_eq_zero fun h hh => ?_
    simp only [mem_filter, mem_Ico] at hh
    obtain ⟨⟨h1, h2⟩, hnot⟩ := hh
    have hcop : Nat.Coprime h p := (Nat.coprime_of_lt_prime (by omega) h2 hp).symm
    have hpar : ¬ Odd (h + p) := fun ho => hnot ⟨hcop, ho⟩
    have hh1 : h % 2 = 1 := by
      rw [Nat.not_odd_iff_even, Nat.even_iff] at hpar
      omega
    exact S_odd_row hp hp2 hh1 h1 h2
  rw [← Finset.sum_filter_add_sum_filter_not (Ico 1 p)
    (fun h => Nat.Coprime h p ∧ Odd (h + p)) (fun h => S h p), hz, add_zero]

/-! ### The moduli 1 and 2 -/

lemma prim_one :
    ∑ h ∈ (Ico 1 1).filter (fun h => Nat.Coprime h 1 ∧ Odd (h + 1)), S h 1 = 0 := by
  simp

lemma prim_two :
    ∑ h ∈ (Ico 1 2).filter (fun h => Nat.Coprime h 2 ∧ Odd (h + 2)), S h 2 = 1 := by
  decide

/-! ### The reduction -/

lemma prim_pos (h1 : H1) (h2 : H2) (n : ℕ) (hn : 2 ≤ n) :
    0 < ∑ h ∈ (Ico 1 n).filter (fun h => Nat.Coprime h n ∧ Odd (h + n)), S h n := by
  by_cases hp : n.Prime
  · rcases hp.eq_two_or_odd' with h2' | hodd
    · subst h2'
      rw [prim_two]
      norm_num
    · rw [prim_prime hp hodd]
      exact h1 n hp hodd
  · have h4 : 4 ≤ n := by
      by_contra hlt
      have h23 : n = 2 ∨ n = 3 := by omega
      rcases h23 with rfl | rfl
      · exact hp Nat.prime_two
      · exact hp Nat.prime_three
    exact h2 n h4 hp

theorem main : H1 → H2 → type_of% @OMA.S_theta_sum_odd_part_positive_for_every_modulus.main := by
  intro h1 h2 k hk
  have hkpos : 0 < k := by omega
  rw [A_eq_sum_odd_divisors k hkpos]
  refine Finset.sum_pos' (fun g hg => ?_) ⟨1, ?_, ?_⟩
  · simp only [mem_filter, Nat.mem_divisors] at hg
    have hq : 1 ≤ k / g := Nat.div_pos (Nat.le_of_dvd hkpos hg.1.1) hg.2.pos
    rcases Nat.lt_or_ge (k / g) 2 with hlt | hge
    · have h1' : k / g = 1 := by omega
      rw [h1', prim_one]
    · exact (prim_pos h1 h2 (k / g) hge).le
  · simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd k, hkpos.ne'⟩, odd_one⟩
  · rw [Nat.div_one]
    exact prim_pos h1 h2 k hk

end OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1
