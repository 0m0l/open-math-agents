import OMAStatements.S_theta_sum_odd_part_positive_for_every_modulus
import Mathlib

/-!
# Reduction to the bulk: the mirror law at every modulus

For `n ≥ 2` and an odd `a` put `row(a) = ∑_{0<j<n} (-1)^⌊a j / n⌋`. For `h` prime to `n`,
`S(h, n) = row(n - h)`, so the primitive part of `A(n)`, the sum of `S(h, n)` over the `h` prime
to `n` with `h + n` odd, is `A*(n) = ∑ row(a)` over the odd `a < n` prime to `n`; and
`A(k) = ∑_{g ∣ k, g odd} A*(k / g)`.

Mirror law (`mirror_pos`, `mirror_neg`): `a b ≡ 1 (mod 2n)` gives `row(a) = row(b)`, and
`a b ≡ -1 (mod 2n)` gives `row(a) = -row(b)`. Every odd `a < n` prime to `n` has exactly one
partner `b < n`, of one of the two kinds (`count_inv`), and the pairs of the second kind cancel
(`neg_pairs_zero`). So (`rows_eq_pairs`)

    A*(n) = ∑ row(a) over the ordered pairs (a, b), 0 < a, b < n, a b ≡ 1 (mod 2n).

Call `a` short if `a² < 2n` and long otherwise. Two short partners have `a b = 1`, and
`row(1) = n - 1`. A pair with a short member contributes the row of that member. So

    A*(n) = (n - 1) + 2 ∑ row(a) over the short a ≥ 3 with a partner of the first kind + B(n),
    B(n) = ∑ row(b) over the pairs (a, b) with a and b long        (the bulk).

* `H1`: a short row is nonnegative. Elementary: `row(a) ≥ ⌊(n - 1) / a⌋ - (a - 1) / 2`.
* `H2`: `B(n) ≥ 0` for every `n ≥ 2`. This is the open part. At an odd prime `p` it says that
  the rows of the theta sum `S(p)` of arXiv:2501.03234 (Berndt, Bhat, Meyer, Xie, Zaharescu)
  that lie beyond `√(2p)` together with their mirror row have a nonnegative total.

With both, `A*(n) ≥ n - 1` for every `n ≥ 2` (`prim_ge`), hence `A(k) ≥ k - 1 > 0`.

Evidence for `H2` (exact integer computation, 24 December 2026, programs and tables with the
proposer): `B(n) ≥ 0` for every `2 ≤ n ≤ 299999`, with equality only at
`n = 2, 3, 5, 7, 9, 13, 17, 21, 25, 49`, and at every odd prime below `2·10^6`. For
`1000 ≤ n ≤ 299999`, `z(n) = B(n) / (ε φ(n)) - (log n) / 4` (`ε = 2` for even `n`, `1` for odd
`n`) has mean `-0.58` and standard deviation `0.15`, and is never below `-1.22`; `H2` needs
`z(n) ≥ -(log n) / 4`. The bulk is smallest when `n + 1` has many small odd divisors: for an odd
`v ∣ n + 1` and a small odd `r < v` the row `n - r (n + 1) / v` is close to `-n / (r v)`. At 1221
selected moduli between `3·10^5` and `1.1·10^9` (such `n` and other residue classes with a small
bulk, powers of two, primes with a small theta sum) `z(n)` is never below `-1.46`.
`H1` and `H2` together are stronger than the problem: they give `A*(n) ≥ n - 1`.

The mirror law at prime moduli is on this site in the reduction
`Arxiv.2501.03234.conjecture_4_2.R1.H2.R2` (theorem `inverse_decomposition`). The proof for
every modulus, the cut at `√(2n)` and the bulk are from the proposer's notes of 22 and
24 December 2026.
-/

open Finset

namespace OMA.R_theta_sum_odd_part_positive_for_every_modulus_R2

open OMA.S_theta_sum_odd_part_positive_for_every_modulus

/-- A short row is nonnegative: `row(a) ≥ 0` for odd `a` prime to `n` with `a² < 2n`. -/
def H1 : Prop := ∀ n a : ℕ, 2 ≤ n → Odd a → Nat.Coprime a n → a * a < 2 * n →
    0 ≤ ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n)

/-- The bulk is nonnegative: the rows `b` with `b² ≥ 2n` whose partner `a`, `a b ≡ 1 (mod 2n)`,
`a < n`, also has `a² ≥ 2n`, have a nonnegative total. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
    0 ≤ ∑ a ∈ (Ico 1 n).filter (fun a => 2 * n ≤ a * a),
          ∑ b ∈ (Ico 1 n).filter (fun b => 2 * n ≤ b * b ∧ a * b % (2 * n) = 1),
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (b * j / n)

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

/-! ### The modulus 1 -/

lemma prim_one :
    ∑ h ∈ (Ico 1 1).filter (fun h => Nat.Coprime h 1 ∧ Odd (h + 1)), S h 1 = 0 := by
  simp

/-! ### Rows: `S(h, n)` for `h` prime to `n` is the row `n - h` -/

/-- For `b ≤ t n` and `n ∤ b j`: `⌊(t n - b) j / n⌋ + ⌊b j / n⌋ + 1 = t j`. -/
lemma flip_div {n b j t : ℕ} (hn : 0 < n) (hb : b ≤ t * n) (hnd : ¬ n ∣ b * j) :
    (t * n - b) * j / n + b * j / n + 1 = t * j := by
  have hdm : n * (b * j / n) + b * j % n = b * j := Nat.div_add_mod (b * j) n
  have hr0 : 0 < b * j % n := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hrn : b * j % n < n := Nat.mod_lt _ hn
  have hsum : (t * n - b) * j + b * j = n * (t * j) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hb]
    ring
  have hq : b * j / n < t * j := by
    have h1 : n * (b * j / n) < n * (t * j) := by omega
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le n)
  obtain ⟨d, hd⟩ : ∃ d, t * j = b * j / n + 1 + d := ⟨t * j - (b * j / n + 1), by omega⟩
  have hexp : n * (t * j) = n * (b * j / n) + n + n * d := by
    rw [hd]
    ring
  have e : (t * n - b) * j = (n - b * j % n) + n * d := by omega
  rw [e, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), hd]
  omega

lemma not_dvd_mul {n b j : ℕ} (hc : Nat.Coprime b n) (h1 : 1 ≤ j) (h2 : j < n) : ¬ n ∣ b * j := by
  intro hd
  have h := Nat.le_of_dvd (by omega) (hc.symm.dvd_of_dvd_mul_left hd)
  omega

lemma S_eq_row {n h : ℕ} (h2 : h < n) (hc : Nat.Coprime h n) :
    S h n = ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ ((n - h) * j / n) := by
  rw [S_def]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  have key := flip_div (n := n) (b := h) (j := j) (t := 1) (by omega) (by omega)
    (not_dvd_mul hc hj.1 hj.2)
  rw [one_mul, one_mul] at key
  have hpar : (j + 1 + h * j / n) % 2 = ((n - h) * j / n) % 2 := by omega
  rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]

lemma prim_eq_rows (n : ℕ) :
    ∑ h ∈ (Ico 1 n).filter (fun h => Nat.Coprime h n ∧ Odd (h + n)), S h n
      = ∑ a ∈ (Ico 1 n).filter (fun a => Nat.Coprime a n ∧ Odd a),
          ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) := by
  refine Finset.sum_nbij' (fun h => n - h) (fun a => n - a) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh ⊢
    obtain ⟨⟨h1, h2⟩, hc, ho⟩ := hh
    refine ⟨⟨Nat.sub_pos_of_lt h2, Nat.sub_lt (by omega) h1⟩,
      (Nat.coprime_self_sub_left h2.le).mpr hc, ?_⟩
    rw [Nat.odd_iff] at ho ⊢
    omega
  · intro a ha
    simp only [mem_filter, mem_Ico] at ha ⊢
    obtain ⟨⟨h1, h2⟩, hc, ho⟩ := ha
    refine ⟨⟨Nat.sub_pos_of_lt h2, Nat.sub_lt (by omega) h1⟩,
      (Nat.coprime_self_sub_left h2.le).mpr hc, ?_⟩
    rw [Nat.odd_iff] at ho ⊢
    omega
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    show n - (n - h) = h
    omega
  · intro a ha
    simp only [mem_filter, mem_Ico] at ha
    show n - (n - a) = a
    omega
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    exact S_eq_row hh.1.2 hh.2.1

/-! ### The mirror law modulo `2n` -/

lemma f_mod {n : ℕ} (hn : 0 < n) (x : ℕ) :
    (-1 : ℤ) ^ (x % (2 * n) / n) = (-1 : ℤ) ^ (x / n) := by
  have hx : x % (2 * n) + n * (2 * (x / (2 * n))) = x := by
    calc x % (2 * n) + n * (2 * (x / (2 * n))) = 2 * n * (x / (2 * n)) + x % (2 * n) := by ring
      _ = x := Nat.div_add_mod x (2 * n)
  have e := Nat.add_mul_div_left (x % (2 * n)) (2 * (x / (2 * n))) hn
  rw [hx] at e
  rw [e, pow_add, pow_mul]
  norm_num

lemma f_add {n : ℕ} (hn : 0 < n) (x : ℕ) :
    (-1 : ℤ) ^ ((x + n) / n) = -(-1 : ℤ) ^ (x / n) := by
  rw [Nat.add_div_right x hn, pow_succ]
  ring

lemma f_odd_shift {n a : ℕ} (hn : 0 < n) (ha : Odd a) (i : ℕ) :
    (-1 : ℤ) ^ (a * (n + i) / n) = -(-1 : ℤ) ^ (a * i / n) := by
  obtain ⟨c, rfl⟩ := ha
  have e : (2 * c + 1) * (n + i) = ((2 * c + 1) * i + n) + n * (2 * c) := by ring
  rw [e, Nat.add_mul_div_left _ _ hn, pow_add, pow_mul, f_add hn]
  norm_num

lemma T_eq {n a : ℕ} (hn : 0 < n) (ha : Odd a) :
    ∑ x ∈ range (2 * n), (-1 : ℤ) ^ (x / n) * (-1 : ℤ) ^ (a * x / n)
      = 2 + 2 * ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) := by
  have hhalf : ∑ x ∈ range n, (-1 : ℤ) ^ (a * x / n)
      = 1 + ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
    simp
  have h1 : ∀ x ∈ range n,
      (-1 : ℤ) ^ (x / n) * (-1 : ℤ) ^ (a * x / n) = (-1 : ℤ) ^ (a * x / n) := by
    intro x hx
    rw [mem_range] at hx
    rw [Nat.div_eq_of_lt hx]
    simp
  have h2 : ∀ i ∈ range n,
      (-1 : ℤ) ^ ((n + i) / n) * (-1 : ℤ) ^ (a * (n + i) / n) = (-1 : ℤ) ^ (a * i / n) := by
    intro i hi
    rw [mem_range] at hi
    rw [f_odd_shift hn ha, add_comm n i, f_add hn, Nat.div_eq_of_lt hi]
    simp
  rw [two_mul n, Finset.sum_range_add, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, hhalf]
  ring

lemma odd_of_mod {n a b : ℕ} (hab : a * b % (2 * n) % 2 = 1) : Odd a ∧ Odd b := by
  have h := Nat.mod_mod_of_dvd (a * b) (dvd_mul_right 2 n)
  rw [hab] at h
  exact Nat.odd_mul.mp (Nat.odd_iff.mpr h.symm)

lemma mirror_pos {n a b : ℕ} (hn : 0 < n) (hab : a * b % (2 * n) = 1) :
    ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) = ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (b * j / n) := by
  obtain ⟨ha, hb⟩ := odd_of_mod (n := n) (a := a) (b := b) (by rw [hab])
  have hm : 0 < 2 * n := by omega
  have h1m : 1 % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
  have hab' : a * b ≡ 1 [MOD 2 * n] := by
    show a * b % (2 * n) = 1 % (2 * n)
    rw [hab, h1m]
  have hba' : b * a ≡ 1 [MOD 2 * n] := by
    rw [mul_comm b a]
    exact hab'
  have inv1 : ∀ x, b * (a * x % (2 * n)) % (2 * n) = x % (2 * n) := by
    intro x
    have h : b * (a * x % (2 * n)) ≡ x [MOD 2 * n] :=
      calc b * (a * x % (2 * n)) ≡ b * (a * x) [MOD 2 * n] :=
            Nat.ModEq.mul_left b (Nat.mod_modEq _ _)
        _ = b * a * x := by ring
        _ ≡ 1 * x [MOD 2 * n] := Nat.ModEq.mul_right x hba'
        _ = x := one_mul x
    exact h
  have inv2 : ∀ y, a * (b * y % (2 * n)) % (2 * n) = y % (2 * n) := by
    intro y
    have h : a * (b * y % (2 * n)) ≡ y [MOD 2 * n] :=
      calc a * (b * y % (2 * n)) ≡ a * (b * y) [MOD 2 * n] :=
            Nat.ModEq.mul_left a (Nat.mod_modEq _ _)
        _ = a * b * y := by ring
        _ ≡ 1 * y [MOD 2 * n] := Nat.ModEq.mul_right y hab'
        _ = y := one_mul y
    exact h
  have hT : ∑ x ∈ range (2 * n), (-1 : ℤ) ^ (x / n) * (-1 : ℤ) ^ (a * x / n)
      = ∑ y ∈ range (2 * n), (-1 : ℤ) ^ (y / n) * (-1 : ℤ) ^ (b * y / n) := by
    refine Finset.sum_nbij' (fun x => a * x % (2 * n)) (fun y => b * y % (2 * n)) ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact mem_range.mpr (Nat.mod_lt _ hm)
    · intro y _
      exact mem_range.mpr (Nat.mod_lt _ hm)
    · intro x hx
      rw [mem_range] at hx
      show b * (a * x % (2 * n)) % (2 * n) = x
      rw [inv1, Nat.mod_eq_of_lt hx]
    · intro y hy
      rw [mem_range] at hy
      show a * (b * y % (2 * n)) % (2 * n) = y
      rw [inv2, Nat.mod_eq_of_lt hy]
    · intro x hx
      rw [mem_range] at hx
      show (-1 : ℤ) ^ (x / n) * (-1 : ℤ) ^ (a * x / n)
        = (-1 : ℤ) ^ (a * x % (2 * n) / n) * (-1 : ℤ) ^ (b * (a * x % (2 * n)) / n)
      rw [f_mod hn (a * x), ← f_mod hn (b * (a * x % (2 * n))), inv1, Nat.mod_eq_of_lt hx]
      ring
  rw [T_eq hn ha, T_eq hn hb] at hT
  linarith

lemma row_neg {n b : ℕ} (hn : 0 < n) (hb : b ≤ 2 * n) (hc : Nat.Coprime b n) :
    ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ ((2 * n - b) * j / n)
      = -∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (b * j / n) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  have key := flip_div (n := n) (b := b) (j := j) (t := 2) hn hb (not_dvd_mul hc hj.1 hj.2)
  have hpar : ((2 * n - b) * j / n) % 2 = (b * j / n + 1) % 2 := by omega
  rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two, pow_succ]
  ring

/-- If `a b ≡ r (mod m)` with `r` prime to `m`, then `a` is prime to `m`. -/
lemma cop_of_mod {m a b r : ℕ} (hab : a * b % m = r) (hr : Nat.Coprime r m) : Nat.Coprime a m := by
  have hg1 : Nat.gcd a m ∣ a * b := Dvd.dvd.mul_right (Nat.gcd_dvd_left a m) b
  have hg2 : Nat.gcd a m ∣ m := Nat.gcd_dvd_right a m
  have hg3 : Nat.gcd a m ∣ r := by
    rw [← hab]
    exact (Nat.dvd_mod_iff hg2).mpr hg1
  exact Nat.eq_one_of_dvd_coprimes hr hg3 hg2

lemma cop_pred {n : ℕ} (hn : 1 ≤ n) : Nat.Coprime (2 * n - 1) (2 * n) := by
  have h : Nat.Coprime (2 * n - 1) (2 * n - 1 + 1) := by simp
  rwa [Nat.sub_add_cancel (by omega)] at h

lemma unit_of_pos {n a b : ℕ} (hab : a * b % (2 * n) = 1) : Nat.Coprime a n ∧ Odd a := by
  have hc : Nat.Coprime a (2 * n) := cop_of_mod hab (Nat.coprime_one_left _)
  exact ⟨Nat.Coprime.coprime_mul_left_right hc, (odd_of_mod (n := n) (b := b) (by rw [hab])).1⟩

lemma unit_of_neg {n a b : ℕ} (hn : 1 ≤ n) (hab : a * b % (2 * n) = 2 * n - 1) :
    Nat.Coprime a n ∧ Odd a := by
  have hc : Nat.Coprime a (2 * n) := cop_of_mod hab (cop_pred hn)
  refine ⟨Nat.Coprime.coprime_mul_left_right hc, (odd_of_mod (n := n) (b := b) ?_).1⟩
  rw [hab]
  omega

/-- `a (2n - b)` and `a b` are opposite residues modulo `2n`. -/
lemma mod_compl {n a b : ℕ} (hb : b ≤ 2 * n) :
    (a * (2 * n - b) % (2 * n) + a * b % (2 * n)) % (2 * n) = 0 := by
  rw [← Nat.add_mod, ← Nat.mul_add, Nat.sub_add_cancel hb]
  exact Nat.mul_mod_left a (2 * n)

lemma compl_of_neg {n a b : ℕ} (hn : 2 ≤ n) (hb : b ≤ 2 * n) (hab : a * b % (2 * n) = 2 * n - 1) :
    a * (2 * n - b) % (2 * n) = 1 := by
  have h := mod_compl (a := a) hb
  rw [hab] at h
  have hlt := Nat.mod_lt (a * (2 * n - b)) (by omega : 0 < 2 * n)
  have heq := Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h) (by omega)
  omega

lemma compl_of_pos {n a b : ℕ} (hn : 2 ≤ n) (hb : b ≤ 2 * n) (hab : a * b % (2 * n) = 1) :
    a * (2 * n - b) % (2 * n) = 2 * n - 1 := by
  have h := mod_compl (a := a) hb
  rw [hab] at h
  have hlt := Nat.mod_lt (a * (2 * n - b)) (by omega : 0 < 2 * n)
  have heq := Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h) (by omega)
  omega

lemma mirror_neg {n a b : ℕ} (hn : 2 ≤ n) (hb : b < n) (hab : a * b % (2 * n) = 2 * n - 1) :
    ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) = -∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (b * j / n) := by
  have hc : Nat.Coprime b n := by
    have hba : b * a % (2 * n) = 2 * n - 1 := by
      rw [mul_comm]
      exact hab
    exact (unit_of_neg (by omega) hba).1
  rw [mirror_pos (by omega) (compl_of_neg hn (by omega) hab), row_neg (by omega) (by omega) hc]

/-! ### Inverses modulo `2n` among the residues below `n` -/

lemma inv_unique {m a b c : ℕ} (hm : 2 ≤ m) (hb : a * b % m = 1) (hc : a * c % m = 1)
    (hbm : b < m) (hcm : c < m) : b = c := by
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have hb' : a * b ≡ 1 [MOD m] := by
    show a * b % m = 1 % m
    rw [hb, h1m]
  have hc' : a * c ≡ 1 [MOD m] := by
    show a * c % m = 1 % m
    rw [hc, h1m]
  have h : b ≡ c [MOD m] :=
    calc b = b * 1 := (mul_one b).symm
      _ ≡ b * (a * c) [MOD m] := Nat.ModEq.mul_left b hc'.symm
      _ = a * b * c := by ring
      _ ≡ 1 * c [MOD m] := Nat.ModEq.mul_right c hb'
      _ = c := one_mul c
  exact Nat.ModEq.eq_of_lt_of_lt h hbm hcm

lemma inv_exists {n a : ℕ} (hn : 2 ≤ n) (ha : Odd a) (hc : Nat.Coprime a n) :
    ∃ c, 1 ≤ c ∧ c < 2 * n ∧ a * c % (2 * n) = 1 := by
  have hc2 : Nat.Coprime a (2 * n) := Nat.Coprime.mul_right ha.coprime_two_right hc
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc2 (by omega : 1 < 2 * n)
  have hmod : a * (c % (2 * n)) % (2 * n) = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact hc
  refine ⟨c % (2 * n), ?_, Nat.mod_lt _ (by omega), hmod⟩
  rcases Nat.eq_zero_or_pos (c % (2 * n)) with h0 | h0
  · rw [h0, mul_zero, Nat.zero_mod] at hmod
    omega
  · exact h0

lemma count_inv {n a : ℕ} (hn : 2 ≤ n) (ho : Odd a) (hc : Nat.Coprime a n) :
    (∑ b ∈ Ico 1 n, (if a * b % (2 * n) = 1 then (1 : ℤ) else 0))
      + (∑ b ∈ Ico 1 n, (if a * b % (2 * n) = 2 * n - 1 then (1 : ℤ) else 0)) = 1 := by
  obtain ⟨c, hc1, hc2, hc3⟩ := inv_exists hn ho hc
  have hm : 2 ≤ 2 * n := by omega
  have hcn : c ≠ n := by
    intro h
    rw [h] at hc3
    have hmid : a * n % (2 * n) = n := by
      obtain ⟨t, ht⟩ := ho
      rw [ht, show (2 * t + 1) * n = n + 2 * n * t by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    omega
  rcases Nat.lt_or_gt_of_ne hcn with hlt | hgt
  · have hP : ∑ b ∈ Ico 1 n, (if a * b % (2 * n) = 1 then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single c]
      · rw [if_pos hc3]
      · intro b hb hne
        rw [mem_Ico] at hb
        exact if_neg fun h => hne (inv_unique hm h hc3 (by omega) hc2)
      · intro hnot
        exact absurd (mem_Ico.mpr ⟨hc1, hlt⟩) hnot
    have hM : ∑ b ∈ Ico 1 n, (if a * b % (2 * n) = 2 * n - 1 then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [mem_Ico] at hb
      refine if_neg fun h => ?_
      have h' := compl_of_neg hn (by omega) h
      have heq := inv_unique hm h' hc3 (by omega) hc2
      omega
    rw [hP, hM]
    norm_num
  · have hP : ∑ b ∈ Ico 1 n, (if a * b % (2 * n) = 1 then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [mem_Ico] at hb
      refine if_neg fun h => ?_
      have heq := inv_unique hm h hc3 (by omega) hc2
      omega
    have hM : ∑ b ∈ Ico 1 n, (if a * b % (2 * n) = 2 * n - 1 then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single (2 * n - c)]
      · rw [if_pos (compl_of_pos hn hc2.le hc3)]
      · intro b hb hne
        rw [mem_Ico] at hb
        refine if_neg fun h => hne ?_
        have h' := compl_of_neg hn (by omega) h
        have heq := inv_unique hm h' hc3 (by omega) hc2
        omega
      · intro hnot
        exact absurd (mem_Ico.mpr ⟨by omega, by omega⟩) hnot
    rw [hP, hM]
    norm_num

/-! ### The primitive sum as a sum over inverse pairs -/

lemma rows_eq_pairs {n : ℕ} (hn : 2 ≤ n) :
    ∑ a ∈ (Ico 1 n).filter (fun a => Nat.Coprime a n ∧ Odd a),
        ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n)
      = (∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
            (if a * b % (2 * n) = 1 then ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0))
        + ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
            (if a * b % (2 * n) = 2 * n - 1 then
              ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfac : ∀ (r : ℤ) (q : ℕ → Prop) [DecidablePred q],
      ∑ b ∈ Ico 1 n, (if q b then r else 0)
        = (∑ b ∈ Ico 1 n, (if q b then (1 : ℤ) else 0)) * r := by
    intro r q _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [hfac _ (fun b => a * b % (2 * n) = 1), hfac _ (fun b => a * b % (2 * n) = 2 * n - 1),
    ← add_mul]
  by_cases hu : Nat.Coprime a n ∧ Odd a
  · rw [if_pos hu, count_inv hn hu.2 hu.1, one_mul]
  · have hP : ∑ b ∈ Ico 1 n, (if a * b % (2 * n) = 1 then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => if_neg fun h => hu (unit_of_pos h)
    have hM : ∑ b ∈ Ico 1 n, (if a * b % (2 * n) = 2 * n - 1 then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => if_neg fun h => hu (unit_of_neg (by omega) h)
    rw [if_neg hu, hP, hM]
    simp

/-- The pairs with `a b ≡ -1 (mod 2n)` cancel: there `row(a) = -row(b)`. -/
lemma neg_pairs_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
      (if a * b % (2 * n) = 2 * n - 1 then ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) = 0 := by
  have h : ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
      (if a * b % (2 * n) = 2 * n - 1 then ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0)
      = -∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
      (if a * b % (2 * n) = 2 * n - 1 then ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [mem_Ico] at hb
    by_cases hab : a * b % (2 * n) = 2 * n - 1
    · have hba : b * a % (2 * n) = 2 * n - 1 := by
        rw [mul_comm b a]
        exact hab
      rw [if_pos hab, if_pos hba, mirror_neg hn hb.2 hab]
    · have hba : ¬ b * a % (2 * n) = 2 * n - 1 := by
        rw [mul_comm b a]
        exact hab
      rw [if_neg hab, if_neg hba, neg_zero]
  linarith

/-! ### Short rows, their mirrors, and the bulk -/

lemma row_one {n : ℕ} (hn : 1 ≤ n) : ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (1 * j / n) = (n : ℤ) - 1 := by
  have h : ∀ j ∈ Ico 1 n, (-1 : ℤ) ^ (1 * j / n) = 1 := by
    intro j hj
    rw [mem_Ico] at hj
    rw [one_mul, Nat.div_eq_of_lt hj.2, pow_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hn, Nat.cast_one]

lemma pairs_ge (h1 : H1) {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℤ) - 1) + (∑ a ∈ (Ico 1 n).filter (fun a => 2 * n ≤ a * a),
          ∑ b ∈ (Ico 1 n).filter (fun b => 2 * n ≤ b * b ∧ a * b % (2 * n) = 1),
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (b * j / n))
      ≤ ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
          (if a * b % (2 * n) = 1 then ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) := by
  have hn0 : 0 < n := by omega
  have hbulk : (∑ a ∈ (Ico 1 n).filter (fun a => 2 * n ≤ a * a),
          ∑ b ∈ (Ico 1 n).filter (fun b => 2 * n ≤ b * b ∧ a * b % (2 * n) = 1),
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (b * j / n))
      = ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
          (if 2 * n ≤ a * a ∧ 2 * n ≤ b * b ∧ a * b % (2 * n) = 1 then
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    by_cases hl : 2 * n ≤ a * a
    · rw [if_pos hl]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hc : 2 * n ≤ b * b ∧ a * b % (2 * n) = 1
      · rw [if_pos hc, if_pos ⟨hl, hc⟩, mirror_pos hn0 hc.2]
      · rw [if_neg hc, if_neg fun h => hc h.2]
    · rw [if_neg hl]
      exact (Finset.sum_eq_zero fun b _ => if_neg fun h => hl h.1).symm
  have hsplit : ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
          (if a * b % (2 * n) = 1 then ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0)
      = (∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
          (if 2 * n ≤ a * a ∧ 2 * n ≤ b * b ∧ a * b % (2 * n) = 1 then
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0))
        + ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
          (if a * b % (2 * n) = 1 ∧ ¬ (2 * n ≤ a * a ∧ 2 * n ≤ b * b) then
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a * b % (2 * n) = 1
    · by_cases hl : 2 * n ≤ a * a ∧ 2 * n ≤ b * b
      · rw [if_pos hab, if_pos ⟨hl.1, hl.2, hab⟩, if_neg (fun h => h.2 hl), add_zero]
      · rw [if_pos hab, if_neg (fun h => hl ⟨h.1, h.2.1⟩), if_pos ⟨hab, hl⟩, zero_add]
    · rw [if_neg hab, if_neg (fun h => hab h.2.2), if_neg (fun h => hab h.1), add_zero]
  have hterm : ∀ a ∈ Ico 1 n, ∀ b ∈ Ico 1 n,
      0 ≤ (if a * b % (2 * n) = 1 ∧ ¬ (2 * n ≤ a * a ∧ 2 * n ≤ b * b) then
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) := by
    intro a _ b _
    split_ifs with h
    · obtain ⟨hab, hl⟩ := h
      have hua := unit_of_pos hab
      have hba : b * a % (2 * n) = 1 := by
        rw [mul_comm b a]
        exact hab
      have hub := unit_of_pos hba
      by_cases hla : 2 * n ≤ a * a
      · have hlb : b * b < 2 * n := by
          by_contra hcon
          exact hl ⟨hla, by omega⟩
        rw [mirror_pos hn0 hab]
        exact h1 n b hn hub.2 hub.1 hlb
      · exact h1 n a hn hua.2 hua.1 (by omega)
    · exact le_refl 0
  have h11 : (1 : ℕ) ∈ Ico 1 n := mem_Ico.mpr ⟨le_refl 1, by omega⟩
  have hge : (n : ℤ) - 1 ≤ ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
          (if a * b % (2 * n) = 1 ∧ ¬ (2 * n ≤ a * a ∧ 2 * n ≤ b * b) then
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) := by
    have hcond : 1 * 1 % (2 * n) = 1 ∧ ¬ (2 * n ≤ 1 * 1 ∧ 2 * n ≤ 1 * 1) := by
      refine ⟨?_, by omega⟩
      rw [one_mul, Nat.mod_eq_of_lt (by omega)]
    calc (n : ℤ) - 1
        = (if 1 * 1 % (2 * n) = 1 ∧ ¬ (2 * n ≤ 1 * 1 ∧ 2 * n ≤ 1 * 1) then
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (1 * j / n) else 0) := by
          rw [if_pos hcond, row_one hn0]
      _ ≤ ∑ b ∈ Ico 1 n, (if 1 * b % (2 * n) = 1 ∧ ¬ (2 * n ≤ 1 * 1 ∧ 2 * n ≤ b * b) then
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (1 * j / n) else 0) :=
          Finset.single_le_sum
            (f := fun b => if 1 * b % (2 * n) = 1 ∧ ¬ (2 * n ≤ 1 * 1 ∧ 2 * n ≤ b * b) then
              ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (1 * j / n) else 0)
            (fun b hb => hterm 1 h11 b hb) h11
      _ ≤ ∑ a ∈ Ico 1 n, ∑ b ∈ Ico 1 n,
          (if a * b % (2 * n) = 1 ∧ ¬ (2 * n ≤ a * a ∧ 2 * n ≤ b * b) then
            ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0) :=
          Finset.single_le_sum
            (f := fun a => ∑ b ∈ Ico 1 n,
              (if a * b % (2 * n) = 1 ∧ ¬ (2 * n ≤ a * a ∧ 2 * n ≤ b * b) then
                ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n) else 0))
            (fun a ha => Finset.sum_nonneg fun b hb => hterm a ha b hb) h11
  rw [hbulk, hsplit]
  linarith

/-! ### The reduction -/

/-- With `H1` and `H2`, the primitive part at `n ≥ 2` is at least `n - 1`. -/
lemma prim_ge (h1 : H1) (h2 : H2) (n : ℕ) (hn : 2 ≤ n) :
    (n : ℤ) - 1 ≤ ∑ h ∈ (Ico 1 n).filter (fun h => Nat.Coprime h n ∧ Odd (h + n)), S h n := by
  rw [prim_eq_rows, rows_eq_pairs hn, neg_pairs_zero hn, add_zero]
  have h3 := pairs_ge h1 hn
  have h4 := h2 n hn
  linarith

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
    · have h3 := prim_ge h1 h2 (k / g) hge
      have h4 : (2 : ℤ) ≤ ((k / g : ℕ) : ℤ) := by exact_mod_cast hge
      linarith
  · simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd k, hkpos.ne'⟩, odd_one⟩
  · rw [Nat.div_one]
    have h3 := prim_ge h1 h2 k hk
    have h4 : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    linarith

end OMA.R_theta_sum_odd_part_positive_for_every_modulus_R2
