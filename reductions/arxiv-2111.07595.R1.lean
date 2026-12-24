import OMAStatements.S_arxiv_2111_07595
import Mathlib

/-!
# Reduction of He's first supercongruence to Wei's Theorem 1.1

Source: https://arxiv.org/abs/2111.07595
Credit: @vincentmele

The target (statement `OMA.S_arxiv_2111_07595.main`) is He's first
supercongruence, equation (1.5) of Wei's paper: for every prime
`p ≡ 3 [MOD 4]`, the truncated hypergeometric sum `heSum p` is `0`
modulo `p ^ 4`.

Wei proves this as Corollary 1.2 (with `r = 1`) of his Theorem 1.1, a
`q`-congruence: for `n ≡ 3 [MOD 4]`,

```
∑_{k=0}^{n-1} [6k+1](q) · (q;q²)_k³ (q;q⁴)_k / ((q²;q²)_k (q⁴;q⁴)_k³) · q^{k²+k}
  ≡ 0  (mod [n](q) · Φ_n(q)³),
```

where `[m](q) = 1 + q + ⋯ + q^{m-1}`.  This reduction records the *prime
case* of that theorem as hypothesis `H1` and derives the target from it.

The bridge is clean at `n = p` prime: every factor `(1 - q^m)` splits as
`(1-q)·[m](q)`, and per index `k` the numerator carries exactly as many
`(1-q)` factors (three from `(q;q²)_k³`, one from `(q;q⁴)_k`) as the
denominator (one from `(q²;q²)_k`, three from `(q⁴;q⁴)_k³`), so the
`1/4`-powers of `1-q` cancel.  Writing the surviving common denominator as
`D̃ = ∏_k D_k` (with `D_k = ∏_{j<k} [2j+2]·[4j+4]³`) and the numerator as
`Ñ = ∑_k [6k+1]·A_k·q^{k²+k}·∏_{k'≠k} D_{k'}` (with
`A_k = ∏_{j<k} [2j+1]³·[4j+1]`), Wei's congruence for `n = p` says
exactly `[p](q)⁴ | Ñ` (there is no pole at `q = 1`: the denominators
`[m]` evaluate to nonzero integers).  `H1` below is this statement.

The bridge from `H1` to the target: evaluating at `q = 1` gives
`Ñ(1) = p⁴·C(1)` (as `[p](1) = p`), while termwise evaluation identifies
`Ñ(1) = D̃(1)·heSum p`, since each summand of `heSum p` satisfies
`t_k = A_k(1)/D_k(1)`.  Because `p ∤ D̃(1)` (each factor `[2j+2](1)` or
`[4j+4](1)` has `j ≤ k-1 ≤ p-2`, so `p ∤ 2j+2, 4j+4` for the odd prime
`p ≡ 3 mod 4`) and `heSum p`'s own reduced denominator is `p`-coprime
(summand denominators `k!⁴4^k`, `k < p`), the equality
`heSum p · D̃(1) = p⁴·C(1)` forces `p⁴ | (heSum p).num`, i.e.
`ratMod p (heSum p) = 0`.

`H2` records the general-`n` form of Wei's Theorem 1.1 (with the
cyclotomic polynomial), for which the paper's proof method (Gasper–Rahman
summation, root-of-unity cancellation and CRT) would apply; it is not
needed for the bridge and is kept as the faithful general statement.

Numerical sanity checks (exact integer arithmetic, Go):
`[n]Φ_n³ | Ñ_n` holds for `n ∈ {3, 7, 11, 15, 19, 23, 27, 35, 63, 99,
147, 195, 343}`; `Ñ_p(1) = D̃_p(1)·heSum p` for `p ∈ {3, 7, 11}`; and
`p ∤ D̃_p(1)` for the tested primes.
-/

namespace OMA.R_arxiv_2111_07595_R1

open OMA.S_arxiv_2111_07595
open Polynomial

/-- The `q`-integer `[m](q) = 1 + q + ⋯ + q^{m-1}` as an integer polynomial. -/
private noncomputable def qint (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range m, (X : ℤ[X]) ^ i

/-- `A_k`: the surviving numerator factor of the `k`-th summand of
Theorem 1.1 after cancelling the powers of `1 - q`. -/
private noncomputable def atil (k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range k, (qint (2 * j + 1)) ^ 3 * qint (4 * j + 1)

/-- `D_k`: the surviving denominator factor of the `k`-th summand of
Theorem 1.1 after cancelling the powers of `1 - q`. -/
private noncomputable def dtil (k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range k, qint (2 * j + 2) * (qint (4 * j + 4)) ^ 3

/-- `D̃_n = ∏_{k < n} D_k`, the common denominator of the cancelled
summands. -/
private noncomputable def Dtil (n : ℕ) : ℤ[X] := ∏ k ∈ Finset.range n, dtil k

/-- `Ñ_n`, the numerator of Theorem 1.1's sum over the common
denominator `D̃_n`. -/
private noncomputable def Ntil (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range n,
    qint (6 * k + 1) * atil k * (X : ℤ[X]) ^ (k ^ 2 + k) *
      ∏ k' ∈ Finset.range n \ {k}, dtil k'

/-! ## Elementary evaluation lemmas -/

private theorem qint_eval (m : ℕ) : (qint m).eval 1 = (m : ℤ) := by
  simp [qint, Polynomial.eval_sum, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.sum_const, Finset.card_range]

private theorem sum_eval {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℤ[X]) (x : ℤ) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem prod_intCast {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℤ) : ((∏ i ∈ s, f i : ℤ) : ℚ) = ∏ i ∈ s, ((f i : ℤ) : ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.cast_mul, ih]

private theorem sum_intCast {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℤ) : ((∑ i ∈ s, f i : ℤ) : ℚ) = ∑ i ∈ s, ((f i : ℤ) : ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.cast_add, ih]

private theorem factorial_eq_prod (k : ℕ) :
    Nat.factorial k = ∏ j ∈ Finset.range k, (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, ih]
    ring

/-! ## Evaluating the pieces at `q = 1` -/

private theorem d_ev (k : ℕ) :
    (dtil k).eval 1 = ∏ j ∈ Finset.range k,
      ((2 * (j + 1) : ℕ) : ℤ) * ((4 * (j + 1) : ℕ) : ℤ) ^ 3 := by
  simp only [dtil, qint_eval, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_pow]
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

private theorem a_ev (k : ℕ) :
    (atil k).eval 1 = ∏ j ∈ Finset.range k,
      ((2 * j + 1 : ℕ) : ℤ) ^ 3 * ((4 * j + 1 : ℕ) : ℤ) := by
  simp only [atil, qint_eval, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_pow]

private theorem D_ev (n : ℕ) :
    (Dtil n).eval 1 = ∏ k ∈ Finset.range n, (dtil k).eval 1 := by
  simp [Dtil, Polynomial.eval_prod]

private theorem d_evℚ (k : ℕ) :
    (((dtil k).eval 1 : ℤ) : ℚ) = ∏ j ∈ Finset.range k,
      (((2 * (j + 1) : ℕ) : ℚ) * (((4 * (j + 1) : ℕ) : ℚ) ^ 3)) := by
  rw [d_ev, prod_intCast]
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

private theorem a_evℚ (k : ℕ) :
    (((atil k).eval 1 : ℤ) : ℚ) = ∏ j ∈ Finset.range k,
      (((2 * j + 1 : ℕ) : ℚ) ^ 3 * ((4 * j + 1 : ℕ) : ℚ)) := by
  rw [a_ev, prod_intCast]
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

private theorem poch_half (k : ℕ) :
    poch (1 / 2 : ℚ) k = ∏ j ∈ Finset.range k, (((2 * j + 1 : ℕ) : ℚ) / 2) := by
  unfold poch
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

private theorem poch_quarter (k : ℕ) :
    poch (1 / 4 : ℚ) k = ∏ j ∈ Finset.range k, (((4 * j + 1 : ℕ) : ℚ) / 4) := by
  unfold poch
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

/-- The denominator of the `k`-th summand of `heSum`, as a product. -/
private theorem Y_eq (k : ℕ) :
    ((Nat.factorial k : ℚ) ^ 4 * (4 : ℚ) ^ k) =
      ∏ j ∈ Finset.range k, ((4 : ℚ) * (((j : ℕ) : ℚ) + 1) ^ 4) := by
  have hf : ((Nat.factorial k : ℚ)) = ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast factorial_eq_prod k
  rw [hf, ← Finset.prod_pow, Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

/-! ## The per-term bridge identity -/

/-- Cross-multiplied form of `t_k = A_k(1)/D_k(1)` for each summand of
`heSum`. -/
private theorem term_mul (k : ℕ) :
    (((6 * k + 1 : ℕ) : ℚ) * (poch (1 / 2 : ℚ) k ^ 3 * poch (1 / 4 : ℚ) k) *
        (((dtil k).eval 1 : ℤ) : ℚ)) =
      (((6 * k + 1 : ℕ) : ℚ) * (((atil k).eval 1 : ℤ) : ℚ) *
        ((Nat.factorial k : ℚ) ^ 4 * (4 : ℚ) ^ k)) := by
  rw [poch_half, poch_quarter, d_evℚ, a_evℚ, Y_eq, ← Finset.prod_pow]
  simp only [mul_assoc]
  simp only [← Finset.prod_mul_distrib]
  refine congrArg (fun x => ((6 * k + 1 : ℕ) : ℚ) * x) ?_
  exact Finset.prod_congr rfl fun j _ => by
    push_cast
    field_simp
    ring

/-! ## Divisibility helpers -/

private theorem prime_dvd_prod_int (p : ℕ) (hp : p.Prime) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (p : ℤ) ∣ ∏ i ∈ s, f i → ∃ i, i ∈ s ∧ (p : ℤ) ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    exact absurd (Int.natCast_dvd.mp h) (by simpa using hp.not_dvd_one)
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases Int.Prime.dvd_mul' hp h with h' | h'
    · exact ⟨a, Finset.mem_insert_self _ _, h'⟩
    · obtain ⟨i, hi, hi'⟩ := ih h'
      exact ⟨i, Finset.mem_insert_of_mem hi, hi'⟩

/-- If `p` is prime, `p ∤ b` and `p ^ k ∣ a * b`, then `p ^ k ∣ a`. -/
private theorem prime_pow_dvd_int (p : ℕ) (hp : p.Prime) {b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) :
    ∀ (k : ℕ) (a : ℤ), (p : ℤ) ^ k ∣ a * b → (p : ℤ) ^ k ∣ a := by
  intro k
  induction k with
  | zero => intro a h; simpa using h
  | succ k ih =>
    intro a h
    have hpz : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hdvd : ((p : ℕ) : ℤ) ∣ a * b :=
      (dvd_pow_self ((p : ℕ) : ℤ) (Nat.succ_ne_zero k)).trans h
    rcases Int.Prime.dvd_mul' hp hdvd with h' | h'
    · obtain ⟨a', ha⟩ := h'
      rw [ha, pow_succ] at h ⊢
      obtain ⟨c, hc⟩ := h
      have hcancel : a' * b = ((p : ℕ) : ℤ) ^ k * c :=
        mul_left_cancel₀ hpz (by linear_combination hc)
      have hih : ((p : ℕ) : ℤ) ^ k ∣ a' := ih a' ⟨c, hcancel⟩
      -- goal: `↑p ^ k * ↑p ∣ ↑p * a'` (from `pow_succ : a^(k+1) = a^k * a`)
      have := mul_dvd_mul_right hih ((p : ℕ) : ℤ)
      rwa [mul_comm a' ((p : ℕ) : ℤ)] at this
    · exact absurd h' hb

/-! ## The bridge lemmas -/

private theorem N_evℚ (p : ℕ) :
    (((Ntil p).eval 1 : ℤ) : ℚ) = ∑ k ∈ Finset.range p,
      (((6 * k + 1 : ℕ) : ℚ) * (((atil k).eval 1 : ℤ) : ℚ) *
        ∏ k' ∈ Finset.range p \ {k}, (((dtil k').eval 1 : ℤ) : ℚ)) := by
  have h0 : (Ntil p).eval 1 = ∑ k ∈ Finset.range p,
      ((qint (6 * k + 1) * atil k * (X : ℤ[X]) ^ (k ^ 2 + k) *
        ∏ k' ∈ Finset.range p \ {k}, dtil k').eval 1) := by
    simp only [Ntil]
    rw [sum_eval]
  rw [h0, sum_intCast]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    qint_eval, one_pow, mul_one, Polynomial.eval_prod]
  push_cast
  ring_nf

private theorem NDS (p : ℕ) :
    (((Dtil p).eval 1 : ℤ) : ℚ) * heSum p = (((Ntil p).eval 1 : ℤ) : ℚ) := by
  rw [N_evℚ]
  have hheSum : heSum p = ∑ k ∈ Finset.range p,
      (((6 * k + 1 : ℕ) : ℚ) * (poch (1 / 2 : ℚ) k ^ 3 * poch (1 / 4 : ℚ) k) /
        ((Nat.factorial k : ℚ) ^ 4 * (4 : ℚ) ^ k)) := by
    unfold heSum
    exact Finset.sum_congr rfl fun k _ => by
      push_cast
      field_simp
  have hd : ∀ k, (((dtil k).eval 1 : ℤ) : ℚ) ≠ 0 := fun k => by
    rw [d_evℚ]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  rw [hheSum, Finset.mul_sum]
  have hDcast : (((Dtil p).eval 1 : ℤ) : ℚ)
      = ∏ k' ∈ Finset.range p, (((dtil k').eval 1 : ℤ) : ℚ) := by
    rw [D_ev, prod_intCast]
  rw [hDcast]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_prod_erase (Finset.range p)
      (fun k' => (((dtil k').eval 1 : ℤ) : ℚ)) (Finset.mem_range.mpr (Finset.mem_range.mp hk)),
    Finset.sdiff_singleton_eq_erase]
  push_cast
  have hY : ((Nat.factorial k : ℚ) ^ 4 * (4 : ℚ) ^ k) ≠ 0 := by positivity
  rw [← mul_div_assoc, div_eq_iff hY]
  have key := term_mul k
  push_cast at key
  linear_combination
    (∏ k' ∈ (Finset.range p).erase k, (((dtil k').eval 1 : ℤ) : ℚ)) * key

/-! ## The hypotheses -/

/-- **H1**: Wei's Theorem 1.1 in the prime case, in polynomial form:
for every prime `p ≡ 3 [MOD 4]`, the numerator `Ñ_p` of the cancelled
sum is divisible by `[p](q)^4 = Φ_p(q)^4`.  (The witness `C` is in `ℤ[X]`
automatically since `[p]^4` is monic and `Ñ_p ∈ ℤ[X]`.) -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ∃ C : ℤ[X], Ntil p = (qint p) ^ 4 * C

/-- **H2**: Wei's Theorem 1.1 for general `n ≡ 3 [MOD 4]`:
`[n](q)·Φ_n(q)^3` divides `Ñ_n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 3 →
    ∃ C : ℤ[X], Ntil n = qint n * (Polynomial.cyclotomic n ℤ) ^ 3 * C

/-! ## The bridge: `H1` implies the target -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2111_07595.main := by
  intro h1 _h2 p hp hp4
  obtain ⟨C, hC⟩ := h1 p hp hp4
  -- Step 1: `Ñ_p(1) = p⁴ · C(1)` over `ℤ`.
  have hN : (Ntil p).eval 1 = ((p : ℕ) : ℤ) ^ 4 * C.eval 1 := by
    rw [hC]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, qint_eval]
  -- Step 2: cross-multiplied over `ℤ`:
  -- `D̃(1) · (heSum p).num = Ñ(1) · (heSum p).den`.
  have hz : ((Dtil p).eval 1 : ℤ) * (heSum p).num
      = (Ntil p).eval 1 * ((heSum p).den : ℤ) := by
    have hdq : (((heSum p).den : ℕ) : ℚ) ≠ 0 := by positivity
    have h := NDS p
    rw [← Rat.num_div_den (heSum p), mul_div_assoc', div_eq_iff hdq] at h
    exact_mod_cast h  -- Step 3: `p ∤ D̃(1)`.
  have hD' : ¬ ((p : ℕ) : ℤ) ∣ (Dtil p).eval 1 := by
    intro hdvd
    rw [D_ev] at hdvd
    obtain ⟨k, hkm, hkd⟩ :=
      prime_dvd_prod_int p hp (Finset.range p) (fun k => (dtil k).eval 1) hdvd
    rw [d_ev] at hkd
    obtain ⟨j, hjm, hjd⟩ :=
      prime_dvd_prod_int p hp (Finset.range k)
        (fun j => ((2 * (j + 1) : ℕ) : ℤ) * ((4 * (j + 1) : ℕ) : ℤ) ^ 3) hkd
    have hjk : j < k := Finset.mem_range.mp hjm
    have hkp : k < p := Finset.mem_range.mp hkm
    rcases Int.Prime.dvd_mul' hp hjd with h2z | h4z
    · have h2n : p ∣ (2 * (j + 1) : ℕ) := by
        exact_mod_cast h2z
      rcases hp.dvd_or_dvd h2n with h2 | hj1
      · have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
        omega
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos j) hj1) (by omega)
    · have h4n : p ∣ (4 * (j + 1) : ℕ) ^ 3 := by
        exact_mod_cast h4z
      have h4 := hp.dvd_of_dvd_pow h4n
      rcases hp.dvd_or_dvd h4 with h4' | hj1
      · have hp4le : p ≤ 4 := Nat.le_of_dvd (by norm_num) h4'
        have hp3 : p = 3 := by omega
        rw [hp3] at h4'
        norm_num at h4'
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos j) hj1) (by omega)
  -- Step 4: `p⁴ | (heSum p).num`.
  have hz2 : ((Dtil p).eval 1 : ℤ) * (heSum p).num
      = ((p : ℕ) : ℤ) ^ 4 * (C.eval 1 * ((heSum p).den : ℤ)) := by
    rw [hz, hN]; ring
  have hdvd : ((p : ℕ) : ℤ) ^ 4 ∣ (heSum p).num * ((Dtil p).eval 1 : ℤ) := by
    rw [mul_comm]
    exact ⟨C.eval 1 * ((heSum p).den : ℤ), hz2⟩
  have hnum := prime_pow_dvd_int p hp hD' 4 _ hdvd
  -- Step 5: conclude in `ZMod (p ^ 4)`.
  have hz0 : ((heSum p).num : ZMod (p ^ 4)) = 0 :=
    (CharP.intCast_eq_zero_iff (R := ZMod (p ^ 4)) (p := p ^ 4) (heSum p).num).mpr
      (by rwa [Nat.cast_pow])
  unfold OMA.S_arxiv_2111_07595.ratMod
  rw [hz0, zero_mul]

end OMA.R_arxiv_2111_07595_R1
