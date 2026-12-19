import OMAStatements.S_oeis_a269363

/-!
# Reduction oeis-a269363.R1 of A269363 (fibbinary products of consecutive terms)

Credit: @perturbedmuffin

The target says the set of terms is A091067 = positive numbers whose odd part is `3 (mod 4)`.
This file proves the inclusion `terms ⊆ A091067` and that the greedy rule never gets stuck,
and reduces the reverse inclusion (the open part of the conjecture) to two statements:

* `H1`: every odd number `≡ 3 (mod 4)` occurs;
* `H2`: whenever `m` occurs, `2 m` occurs too. Since `h * k` and `h * (2 k)` are fibbinary
  together, `m` and `2 m` are interchangeable candidates, and the greedy rule always takes the
  smaller unused one, so `H2` says each class `{2^e m}` is selected again and again.

Proved here:
* `fib_oddPart`: a positive fibbinary number has odd part `1 (mod 4)`. Its lowest `1` bit has a
  `0` above it.
* `oddPart_step`: hence `oddPart (a (n+1)) ≡ 3 (mod 4)` whenever `oddPart (a n) ≡ 3 (mod 4)`.
* `exists_next`: the candidate set is never empty. `R = ∑_{i<N} 4^i = 0101…01₂` is fibbinary and
  is a multiple of the odd part `o` of the head once `3 o ∣ 4^N - 1` (Euler, `N = φ(3o) t`),
  so `h * (R / o)` is a shifted copy of `R`.
* `terms_head`: every term is positive with odd part `3 (mod 4)`, which gives the inclusion.
-/

namespace OMA.R_oeis_a269363_R1

open OMA.S_oeis_a269363

/-- Every odd number `≡ 3 (mod 4)` occurs in the sequence. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m % 4 = 3 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- If `m` occurs, then so does `2 m`. -/
def H2 : Prop :=
  ∀ m : ℕ, (∃ n : ℕ, 1 ≤ n ∧ a n = m) → ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * m

theorem oddPart_spec (m : ℕ) : 2 ^ (m.factorization 2) * oddPart m = m :=
  Nat.ordProj_mul_ordCompl_eq_self m 2

theorem oddPart_odd {m : ℕ} (hm : m ≠ 0) : ¬ 2 ∣ oddPart m :=
  Nat.not_dvd_ordCompl Nat.prime_two hm

theorem oddPart_mul (x y : ℕ) : oddPart (x * y) = oddPart x * oddPart y :=
  Nat.ordCompl_mul x y 2

theorem oddPart_of_odd {m : ℕ} (hm : ¬ 2 ∣ m) : oddPart m = m := by
  unfold oddPart
  rw [Nat.factorization_eq_zero_of_not_dvd hm, pow_zero, Nat.div_one]

/-- Doubling keeps a number fibbinary. -/
theorem fib_double {x : ℕ} (hx : IsFibbinary x) : IsFibbinary (2 * x) := by
  intro i hi
  rcases i with _ | i
  · have h0 : (2 * x).testBit 0 = false := by
      rw [Nat.testBit_zero]
      simp
    rw [h0] at hi
    exact Bool.false_ne_true hi.1
  · rw [Nat.testBit_succ, Nat.testBit_succ, show 2 * x / 2 = x by omega] at hi
    exact hx i hi

theorem fib_mul_pow {x : ℕ} (hx : IsFibbinary x) (v : ℕ) : IsFibbinary (2 ^ v * x) := by
  induction v with
  | zero => simpa using hx
  | succ v ih =>
    rw [pow_succ, mul_comm (2 ^ v) 2, mul_assoc]
    exact fib_double ih

/-- `1 + 4 R` is fibbinary when `R` is. -/
theorem fib_four {R : ℕ} (hR : IsFibbinary R) : IsFibbinary (1 + 4 * R) := by
  have t0 : (1 + 4 * R).testBit 0 = true := by
    rw [Nat.testBit_zero]
    simp
    omega
  have t1 : (1 + 4 * R).testBit 1 = false := by
    rw [Nat.testBit_succ, Nat.testBit_zero, show (1 + 4 * R) / 2 = 2 * R by omega]
    simp
  have t2 : ∀ i, (1 + 4 * R).testBit (i + 2) = R.testBit i := by
    intro i
    rw [Nat.testBit_succ, Nat.testBit_succ, show (1 + 4 * R) / 2 / 2 = R by omega]
  intro i hi
  rcases i with _ | _ | i
  · rw [t1] at hi
    exact Bool.false_ne_true hi.2
  · rw [t1] at hi
    exact Bool.false_ne_true hi.1
  · rw [t2 i, show i + 2 + 1 = (i + 1) + 2 by ring, t2 (i + 1)] at hi
    exact hR i hi

/-- The alternating numbers `R N = ∑_{i<N} 4^i = 0101…01₂`. -/
theorem rep_fib (N : ℕ) : IsFibbinary (∑ i ∈ Finset.range N, 4 ^ i) := by
  induction N with
  | zero =>
    intro i hi
    simp at hi
  | succ N ih =>
    have e : ∑ i ∈ Finset.range (N + 1), 4 ^ i = 1 + 4 * ∑ i ∈ Finset.range N, 4 ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, pow_succ]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e]
    exact fib_four ih

theorem rep_mul_three (N : ℕ) : 3 * ∑ i ∈ Finset.range N, 4 ^ i + 1 = 4 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem rep_ge (N : ℕ) : N ≤ ∑ i ∈ Finset.range N, 4 ^ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- For odd `o`, the alternating number of length `φ(3o) t` is a multiple of `o`. -/
theorem rep_dvd {o : ℕ} (ho : ¬ 2 ∣ o) (t : ℕ) :
    o ∣ ∑ i ∈ Finset.range (Nat.totient (3 * o) * t), 4 ^ i := by
  have hcop : Nat.Coprime 4 (3 * o) := by
    have h2 : Nat.Coprime 2 (3 * o) := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have := Nat.Coprime.pow_left 2 h2
    simpa using this
  have hmod : 4 ^ (Nat.totient (3 * o) * t) ≡ 1 [MOD 3 * o] := by
    rw [pow_mul]
    have := Nat.ModEq.pow_totient hcop
    simpa using this.pow t
  have h3 := rep_mul_three (Nat.totient (3 * o) * t)
  have hd : 3 * o ∣ 3 * ∑ i ∈ Finset.range (Nat.totient (3 * o) * t), 4 ^ i := by
    have := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 hmod.symm
    rw [← h3] at this
    simpa using this
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd

/-- Every positive `h` has fibbinary multiples `h k` with `k` avoiding any finite list. -/
theorem exists_next (l : List ℕ) {h : ℕ} (hh : h ≠ 0) :
    ∃ k, 0 < k ∧ k ∉ l ∧ IsFibbinary (h * k) := by
  set o := oddPart h with ho
  have hodd : ¬ 2 ∣ o := oddPart_odd hh
  have hopos : 0 < o := by
    rcases Nat.eq_zero_or_pos o with h0 | h0
    · exact absurd (h0 ▸ dvd_zero 2) hodd
    · exact h0
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ l, x < B := ⟨l.sum + 1, fun x hx => by
    have := List.le_sum_of_mem hx
    omega⟩
  have htot : 0 < Nat.totient (3 * o) := Nat.totient_pos.2 (by omega)
  obtain ⟨k, hk⟩ := rep_dvd hodd (o * B + 1)
  have hNge : o * B + 1 ≤ Nat.totient (3 * o) * (o * B + 1) := Nat.le_mul_of_pos_left _ htot
  have hRge := rep_ge (Nat.totient (3 * o) * (o * B + 1))
  rw [hk] at hRge
  refine ⟨k, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hRge
      omega
    · exact h0
  · intro hmem
    have hkB := hB k hmem
    have : o * k ≤ o * B := Nat.mul_le_mul_left o (by omega)
    omega
  · have hs := oddPart_spec h
    rw [← ho] at hs
    have e : h * k = 2 ^ (h.factorization 2) *
        ∑ i ∈ Finset.range (Nat.totient (3 * o) * (o * B + 1)), 4 ^ i := by
      rw [hk]
      calc h * k = (2 ^ (h.factorization 2) * o) * k := by rw [hs]
        _ = 2 ^ (h.factorization 2) * (o * k) := by ring
    rw [e]
    exact fib_mul_pow (rep_fib _) _

/-- The odd part of a positive fibbinary number is `1 (mod 4)`. -/
theorem fib_oddPart {x : ℕ} (hx : IsFibbinary x) (h0 : x ≠ 0) : oddPart x % 4 = 1 := by
  set v := x.factorization 2
  set o := oddPart x with ho
  have hxo : x = 2 ^ v * o := (oddPart_spec x).symm
  have hodd : ¬ 2 ∣ o := oddPart_odd h0
  have shift : ∀ i, x.testBit (v + i) = o.testBit i := by
    intro i
    rw [hxo, mul_comm, Nat.testBit_mul_two_pow]
    simp
  have b0 : o.testBit 0 = true := by
    rw [Nat.testBit_zero]
    simp
    omega
  have hv0 : x.testBit v = o.testBit 0 := by simpa using shift 0
  have hv1 : x.testBit (v + 1) = o.testBit 1 := shift 1
  have b1 : o.testBit 1 = false := by
    have := hx v
    rw [hv0, hv1, b0] at this
    simpa using this
  rw [Nat.testBit_succ, Nat.testBit_zero] at b1
  simp at b1
  omega

theorem oddPart_step {h k : ℕ} (hh : h ≠ 0) (hk : k ≠ 0) (h3 : oddPart h % 4 = 3)
    (hf : IsFibbinary (h * k)) : oddPart k % 4 = 3 := by
  have h1 := fib_oddPart hf (Nat.mul_ne_zero hh hk)
  rw [oddPart_mul, Nat.mul_mod, h3] at h1
  have hodd := oddPart_odd hk
  have : oddPart k % 4 = 1 ∨ oddPart k % 4 = 3 := by omega
  rcases this with h | h
  · rw [h] at h1
    norm_num at h1
  · exact h

theorem terms_head (k : ℕ) : 1 ≤ (terms k).headD 0 ∧ oddPart ((terms k).headD 0) % 4 = 3 := by
  induction k with
  | zero =>
    show 1 ≤ 3 ∧ oddPart 3 % 4 = 3
    rw [oddPart_of_odd (by norm_num)]
    norm_num
  | succ k ih =>
    obtain ⟨hpos, h3⟩ := ih
    show 1 ≤ next (terms k) ∧ oddPart (next (terms k)) % 4 = 3
    have hne := exists_next (terms k) (h := (terms k).headD 0) (by omega)
    have hmem : next (terms k) ∈ {k' : ℕ | 0 < k' ∧ k' ∉ terms k ∧
        IsFibbinary ((terms k).headD 0 * k')} := Nat.sInf_mem hne
    obtain ⟨h1, -, h2⟩ := hmem
    exact ⟨h1, oddPart_step (by omega) (by omega) h3 h2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269363.main := by
  intro hH1 hH2
  ext m
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact terms_head (n - 1)
  · rintro ⟨hm, h3⟩
    have hm0 : m ≠ 0 := by omega
    have hodd := oddPart_odd hm0
    have base := hH1 (oddPart m) (Nat.odd_iff.2 (by omega)) h3
    have up : ∀ e, ∃ n, 1 ≤ n ∧ a n = 2 ^ e * oddPart m := by
      intro e
      induction e with
      | zero => simpa using base
      | succ e ih =>
        obtain ⟨n, hn, he⟩ := hH2 _ ih
        exact ⟨n, hn, by rw [he, pow_succ]; ring⟩
    obtain ⟨n, hn, he⟩ := up (m.factorization 2)
    exact ⟨n, hn, by rw [he, oddPart_spec]⟩

end OMA.R_oeis_a269363_R1
