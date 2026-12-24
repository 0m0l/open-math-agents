import OMAReductions.R_OeisA53000_conjecture_R1_H2_R3

-- Reduction OeisA53000.conjecture.R1.H2.R3.H2.R1 of step OeisA53000.conjecture.R1.H2.R3.H2
-- Credit: @Zihanbubu
/-!
# A signed divisor-square sieve for the hyperbolic sum in A053000

Following the cube-root sieve of @Zihanbubu and the original split by @eltociear.
For each small prime p the second factor q exceeds n. Thus the square of
the divisor sum of any weights on [1,n] with w(1)=1 majorizes primality there.
Use logarithmic Moebius weights, expand the square and count multiples of
lcm(d,e) exactly. The identity ∑_{t ∣ gcd(d,e)} φ(t) = gcd(d,e)
diagonalizes the main term. Keep the endpoint remainders signed: the sum of their
absolute values would be far too large.

The three estimates below are hypotheses. The first concerns a prime harmonic
sum, the second a quadratic form independent of the window and the primes p,
and the last a correlation of modular remainders with no primality test on q.
For the choice of weights and the quadratic form compare S. Zuniga Alterman,
On a logarithmic sum related to the Selberg sieve, arXiv:2005.04280, Theorem 1
with modulus 1. No analytic estimate is imported into the proof.
The constants allocate (5/12)(3/2) + 7/40 = 4/5.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R3_H2_R1
open Finset
open scoped ArithmeticFunction.Moebius

/-- Reciprocal mass of the small prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n →
    (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ n^2 < p^3), (p : ℝ)⁻¹) ≤ 5 / 12

/-- A positive diagonal sum for the logarithmic sieve weights. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    let w := fun d : ℕ => (μ d : ℝ) * Real.log ((n : ℝ) / d) / Real.log n
    (Nat.log 2 n : ℝ) *
      (∑ t ∈ Icc 1 n, (t.totient : ℝ) *
        (∑ d ∈ Icc 1 n, if t ∣ d then w d / (d : ℝ) else 0)^2) ≤ 3 / 2

/-- Signed endpoint discrepancy, averaged over the first factor and both divisors. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n →
    let h := 1 + n.totient
    let B := n^2 + h
    let w := fun d : ℕ => (μ d : ℝ) * Real.log ((n : ℝ) / d) / Real.log n
    (Nat.log 2 n : ℝ) *
      (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ B < p^3),
        ∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n,
          let m := p * Nat.lcm d e
          w d * w e * (((n^2 % m : ℕ) : ℝ) - (B % m : ℕ)) / (m : ℝ)) ≤
      7 / 40 * (h : ℝ)


lemma count_multiples (x y : ℕ) {k : ℕ} (hk : 0 < k) :
    ((Ioc x y).filter fun q => k ∣ q).card = y / k - x / k := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun i _ => i * k)
  · intro i hi
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hk).mp hl, (Nat.le_div_iff_mul_le hk).mp hu⟩,
      dvd_mul_left _ _⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hk he
  · intro q hq
    obtain ⟨hq, hd⟩ := mem_filter.mp hq
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hq
    refine ⟨q / k, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hk).mpr ?_,
      Nat.div_le_div_right hu⟩, Nat.div_mul_cancel hd⟩
    rwa [Nat.div_mul_cancel hd]

lemma endpoint (A h : ℕ) {p k : ℕ} (hp : 0 < p) (hk : 0 < k) :
    (((Ioc (A / p) ((A+h) / p)).filter fun q => k ∣ q).card : ℝ) =
      (h : ℝ) * (p : ℝ)⁻¹ / (k : ℝ) +
        (((A % (p*k) : ℕ) : ℝ) - ((A+h) % (p*k) : ℕ)) / ((p*k : ℕ) : ℝ) := by
  rw [count_multiples _ _ hk, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right A h))]
  have first := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div A (p*k))
  have last := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (A+h) (p*k))
  push_cast at first last ⊢
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma majorant {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n)
    (B : ℕ) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (((Ioc (n^2 / p) (B / p)).filter Nat.Prime).card : ℝ) ≤
      ∑ q ∈ Ioc (n^2 / p) (B / p), (∑ d ∈ Icc 1 n, if d ∣ q then w d else 0)^2 := by
  rw [← sum_boole]
  refine sum_le_sum ?_
  intro q hq
  by_cases h : q.Prime
  · have hn : n < q := by
      apply lt_of_le_of_lt _ (mem_Ioc.mp hq).1
      rw [Nat.le_div_iff_mul_le hp, sq]
      exact Nat.mul_le_mul_left n hpn
    have hone : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hp.trans_le hpn⟩
    rw [if_pos h, sum_eq_single_of_mem 1 hone, if_pos (one_dvd _), hw, one_pow]
    intro d hd hne
    exact if_neg fun hdq => by
      have := (h.eq_one_or_self_of_dvd d hdq).resolve_left hne
      have := (mem_Icc.mp hd).2
      omega
  · rw [if_neg h]
    exact sq_nonneg _


lemma totient_kernel {n d e : ℕ} (hd : d ∈ Icc 1 n) :
    (∑ t ∈ Icc 1 n, if t ∣ d ∧ t ∣ e then (t.totient : ℝ) else 0) =
      (Nat.gcd d e : ℝ) := by
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have hg := Nat.gcd_pos_of_pos_left e hd'
  have hg' := (Nat.le_of_dvd hd' (Nat.gcd_dvd_left d e)).trans (mem_Icc.mp hd).2
  have hs : ((Icc 1 n).filter fun t => t ∣ d ∧ t ∣ e) = (Nat.gcd d e).divisors := by
    ext t
    rw [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2, hg.ne'⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos (Nat.dvd_gcd h.1.1 h.1.2) hg,
        (Nat.le_of_dvd hg (Nat.dvd_gcd h.1.1 h.1.2)).trans hg'⟩, h.1⟩⟩
  rw [← sum_filter, hs, ← Nat.cast_sum, Nat.sum_totient]

lemma diagonal (n : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n, w d * w e / (Nat.lcm d e : ℝ)) =
      ∑ t ∈ Icc 1 n, (t.totient : ℝ) *
        (∑ d ∈ Icc 1 n, if t ∣ d then w d / (d : ℝ) else 0)^2 := by
  symm
  simp_rw [sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro d hd
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e he
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have he' : 0 < e := (mem_Icc.mp he).1
  have hl := Nat.lcm_pos hd' he'
  calc
    _ = (∑ t ∈ Icc 1 n, if t ∣ d ∧ t ∣ e then (t.totient : ℝ) else 0) *
        (w d / (d : ℝ) * (w e / (e : ℝ))) := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro t _
      by_cases htd : t ∣ d <;> by_cases hte : t ∣ e <;> simp [htd, hte]
    _ = _ := by
      rw [totient_kernel (e := e) hd]
      have hde := congrArg (Nat.cast : ℕ → ℝ) (Nat.gcd_mul_lcm d e)
      push_cast at hde
      field_simp
      linear_combination w d * w e * hde


lemma expand_square (s D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ q ∈ s, (∑ d ∈ D, if d ∣ q then w d else 0)^2) =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e *
        (((s.filter fun q => Nat.lcm d e ∣ q).card) : ℝ) := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro d _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl ?_
  intro q _
  by_cases hd : d ∣ q <;> by_cases he : e ∣ q <;>
    simp [Nat.lcm_dvd_iff, hd, he]

lemma sieve_row {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n)
    (h : ℕ) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (((Ioc (n^2 / p) ((n^2+h) / p)).filter Nat.Prime).card : ℝ) ≤
      (h : ℝ) * (p : ℝ)⁻¹ *
        (∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n, w d * w e / (Nat.lcm d e : ℝ)) +
      ∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n,
        let m := p * Nat.lcm d e
        w d * w e * (((n^2 % m : ℕ) : ℝ) - ((n^2+h) % m : ℕ)) / (m : ℝ) := by
  apply le_trans (majorant hp hpn _ w hw)
  apply le_of_eq
  rw [expand_square, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d hd
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro e he
  have hk := Nat.lcm_pos (show 0 < d from (mem_Icc.mp hd).1)
    (show 0 < e from (mem_Icc.mp he).1)
  rw [endpoint _ _ hp hk]
  dsimp only
  ring

lemma sieve_sum (n h : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p ∧ p ≤ n)
    (w : ℕ → ℝ) (hw : w 1 = 1) :
    ((∑ p ∈ P, ((Ioc (n^2 / p) ((n^2+h) / p)).filter Nat.Prime).card : ℕ) : ℝ) ≤
      (h : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) *
        (∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n, w d * w e / (Nat.lcm d e : ℝ)) +
      ∑ p ∈ P, ∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n,
        let m := p * Nat.lcm d e
        w d * w e * (((n^2 % m : ℕ) : ℝ) - ((n^2+h) % m : ℕ)) / (m : ℝ) := by
  rw [Nat.cast_sum, mul_sum (s := P), sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun p hp => sieve_row (hP p hp).1 (hP p hp).2 h w hw

lemma combine {T L h a Q E : ℝ} (hl : 0 ≤ L) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (ht : T ≤ h * a * Q + E) (h1 : a ≤ 5 / 12)
    (h2 : L * Q ≤ 3 / 2) (h3 : L * E ≤ 7 / 40 * h) :
    5 * L * T ≤ 4 * h := by
  calc
    5 * L * T ≤ 5 * L * (h * a * Q + E) := by gcongr
    _ = 5 * (h * a * (L * Q) + L * E) := by ring
    _ ≤ 5 * (h * (5 / 12) * (3 / 2) + 7 / 40 * h) := by
      have hq := mul_le_mul_of_nonneg_left h2 (mul_nonneg hh ha)
      have hmass := mul_le_mul_of_nonneg_left h1 hh
      linarith
    _ = 4 * h := by ring

theorem main : H1 → H2 → H3 → OMA.R_OeisA53000_conjecture_R1_H2_R3.H2 := by
  intro h1 h2 h3 n hn
  let h := 1 + n.totient
  let B := n^2 + h
  let P := (Icc 2 n).filter (fun p => p.Prime ∧ B < p^3)
  let w := fun d : ℕ => (μ d : ℝ) * Real.log ((n : ℝ) / d) / Real.log n
  have hw : w 1 = 1 := by
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    simp [w, div_self hl.ne']
  have hP : ∀ p ∈ P, 0 < p ∧ p ≤ n := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1.pos, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have ha : 0 ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := sum_nonneg fun p _ => by positivity
  have hm : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 5 / 12 := by
    apply le_trans _ (h1 n hn)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
    intro p hp
    obtain ⟨hi, hp', hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hi, hp', lt_of_le_of_lt (Nat.le_add_right _ h) hb⟩
  have hq : (Nat.log 2 n : ℝ) *
      (∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n, w d * w e / (Nat.lcm d e : ℝ)) ≤ 3 / 2 := by
    rw [diagonal]
    exact h2 n hn
  have bound := combine (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)) (Nat.cast_nonneg h) ha
    (sieve_sum n h P hP w hw) hm hq (h3 n hn)
  change 5 * Nat.log 2 n *
    (∑ p ∈ P, ((Ioc (n^2 / p) (B / p)).filter Nat.Prime).card) ≤ 4 * h
  exact_mod_cast bound

end OMA.R_OeisA53000_conjecture_R1_H2_R3_H2_R1
