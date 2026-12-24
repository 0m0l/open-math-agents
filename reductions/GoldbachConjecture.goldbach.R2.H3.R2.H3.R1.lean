import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R2

/-!
# A three-term divisor expansion for the reflected correlation

At the parent cutoff D set M equal to the truncated inversion coefficients,
A = M * log and W = 1 - M * zeta, with convolution as multiplication.
W vanishes through D. Three factors supported above D cannot contribute
at any index up to n. Thus the exact expansion is A + W * (A + W * A).

The first estimate concerns log-weighted prime progressions, centered by
summing the same logarithmic kernel over all integers with density 1/φ(d).
The second concerns a product sum with one factor above D and the other
at most n/(D+1). It includes the difference between the two finite models.
Both estimates remain open. No distribution estimate enters the expansion.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R2_H3_R1

open Finset ArithmeticFunction

private noncomputable def truncMu (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ D then (moebius d : ℝ) else 0, by simp⟩

private noncomputable def defect (D : ℕ) : ArithmeticFunction ℝ :=
  1 - truncMu D * (zeta : ArithmeticFunction ℝ)

private noncomputable def firstTerm (D : ℕ) : ArithmeticFunction ℝ :=
  truncMu D * ArithmeticFunction.log

private lemma cutoff {n : ℕ} (hn : 0 < n) :
    n < (Nat.sqrt (n / n.sqrt.sqrt) + 1) ^ 3 := by
  let u := n.sqrt.sqrt
  let D := Nat.sqrt (n / u)
  have hu : 0 < u := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)
  have hu2 : u * u ≤ n.sqrt := Nat.sqrt_le _
  have huD : u ≤ D := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hu).mpr
    ((Nat.mul_le_mul hu2 (Nat.sqrt_le_self _)).trans (Nat.sqrt_le n)))
  have h := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_sqrt' (n / u))
  change n < (D + 1) ^ 3
  rw [pow_succ]
  exact h.trans_le (Nat.mul_le_mul_left _ (Nat.le_succ_of_le huD))

private lemma defect_zero (D k : ℕ) (hk : k ≤ D) : defect D k = 0 := by
  have h : (truncMu D * (zeta : ArithmeticFunction ℝ)) k =
      ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) k := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hd := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (show p.1 ∣ k from ⟨p.2, he.symm⟩)).trans hk
    rw [intCoe_apply]
    change (if p.1 ≤ D then (moebius p.1 : ℝ) else 0) * _ = _
    rw [if_pos hd]
  rw [coe_moebius_mul_coe_zeta] at h
  change (1 : ArithmeticFunction ℝ) k - (truncMu D * (zeta : ArithmeticFunction ℝ)) k = 0
  exact sub_eq_zero.mpr h.symm

private lemma transport {f g : ArithmeticFunction ℝ} {a b : ℕ}
    (hf : ∀ k < a, f k = 0) (hg : ∀ k < b, g k = 0) :
    ∀ k < a * b, (f * g) k = 0 := by
  intro k hk
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h : p.1 < a
  · rw [hf _ h, zero_mul]
  · have h' : p.2 < b := by
      by_contra! hb
      exact hk.not_ge (he ▸ Nat.mul_le_mul (le_of_not_gt h) hb : a * b ≤ k)
    rw [hg _ h', mul_zero]

private lemma expand (D k : ℕ) (hk : k < (D+1)^3) :
    vonMangoldt k = firstTerm D k +
      (defect D * (firstTerm D + defect D * firstTerm D)) k := by
  have hw : ∀ i < D+1, defect D i = 0 := fun i hi => defect_zero D i (by omega)
  have hv : ∀ i < 1, vonMangoldt i = 0 := by
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ArithmeticFunction.map_zero
  have hz := transport hw (transport hw (transport hw hv)) k
    (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using hk)
  have ha : firstTerm D = (1 - defect D) * vonMangoldt := by
    unfold firstTerm defect
    rw [sub_sub_cancel, mul_assoc, zeta_mul_vonMangoldt]
  have he : vonMangoldt = firstTerm D + defect D * (firstTerm D + defect D * firstTerm D) +
      defect D * (defect D * (defect D * vonMangoldt)) := by
    rw [ha]
    ring
  have h := congrArg (fun f : ArithmeticFunction ℝ => f k) he
  simpa only [ArithmeticFunction.add_apply, hz, add_zero] using h

private def inputs (n : ℕ) := (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ x.Coprime n)

private def moduli (n D : ℕ) := (Icc 1 D).filter (fun d => d.Coprime n)

private noncomputable def progression (n d : ℕ) : ℝ :=
  ∑ x ∈ (inputs n).filter (fun x => d ∣ n - x),
    Real.log (x : ℝ) * Real.log (((n - x) / d : ℕ) : ℝ)

private noncomputable def reference (n d : ℕ) : ℝ :=
  (∑ k ∈ Icc d (n-1), Real.log ((k : ℝ) / d)) / (d.totient : ℝ)

private noncomputable def tailSum (n D k : ℕ) : ℝ :=
  ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => D < p.1 ∧ p.2 ≤ n / (D+1)),
    defect D p.1 * (firstTerm D + defect D * firstTerm D) p.2

private lemma first_divisors {n x : ℕ} (D : ℕ) (hx : x ∈ inputs n) :
    firstTerm D (n-x) = ∑ d ∈ (moduli n D).filter (fun d => d ∣ n-x),
      (moebius d : ℝ) * Real.log (((n-x)/d : ℕ) : ℝ) := by
  obtain ⟨hx', hp, hc⟩ := mem_filter.mp hx
  have hxn : x < n := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hx'
    omega
  have hpos : 0 < n-x := Nat.sub_pos_of_lt hxn
  have he : (moduli n D).filter (fun d => d ∣ n-x) =
      (n-x).divisors.filter (fun d => d ≤ D) := by
    ext d
    simp only [moduli, mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨⟨h.2, hpos.ne'⟩, h.1.1.2⟩
    · rintro ⟨⟨hd, _⟩, hD⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hD⟩,
        Nat.Coprime.of_dvd_left hd ((Nat.coprime_self_sub_left hxn.le).mpr hc)⟩, hd⟩
  rw [firstTerm, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => truncMu D a * ArithmeticFunction.log b), he, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [ArithmeticFunction.log_apply]
  change (if d ≤ D then (moebius d : ℝ) else 0) * _ = _
  split <;> simp

private lemma first_sum (n D : ℕ) :
    (∑ x ∈ inputs n, Real.log (x : ℝ) * firstTerm D (n-x)) =
      ∑ d ∈ moduli n D, (moebius d : ℝ) * progression n d := by
  calc
    _ = ∑ x ∈ inputs n, ∑ d ∈ moduli n D,
        if d ∣ n-x then (moebius d : ℝ) *
          (Real.log (x : ℝ) * Real.log (((n-x)/d : ℕ) : ℝ)) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [first_divisors D hx, sum_filter, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      split <;> ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [progression, sum_filter, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split <;> simp

private lemma tail_eq (n D k : ℕ) (hk : k ≤ n) :
    (defect D * (firstTerm D + defect D * firstTerm D)) k = tailSum n D k := by
  rw [ArithmeticFunction.mul_apply, tailSum, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases hd : D < p.1
  · have hb : p.2 ≤ n / (D+1) := by
      apply (Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr
      rw [mul_comm]
      exact (Nat.mul_le_mul_right p.2 hd).trans (he.le.trans hk)
    rw [if_pos ⟨hd, hb⟩]
  · rw [if_neg (fun h => hd h.1), defect_zero D _ (le_of_not_gt hd), zero_mul]

/-- Exact finite decomposition, with no primality constraint on the complementary index. -/
private lemma correlation (n D : ℕ) (hD : n < (D+1)^3) :
    (∑ x ∈ inputs n, Real.log (x : ℝ) * vonMangoldt (n-x)) =
      (∑ d ∈ moduli n D, (moebius d : ℝ) * progression n d) +
      ∑ x ∈ inputs n, Real.log (x : ℝ) * tailSum n D (n-x) := by
  rw [← first_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [expand D _ ((Nat.sub_le n x).trans_lt hD), tail_eq n D _ (Nat.sub_le n x), mul_add]

/-- One-sided signed error for the short progressions with a logarithmic kernel. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
  let D := Nat.sqrt (n / n.sqrt.sqrt)
  let S := (Icc 1 D).filter (fun d => d.Coprime n)
  let X := (Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ x.Coprime n)
  let P := fun d : ℕ => (∑ k ∈ Icc d (n-1), Real.log ((k : ℝ) / d)) / (d.totient : ℝ)
  (∑ d ∈ S, (moebius d : ℝ) * (P d -
    ∑ x ∈ X.filter (fun x => d ∣ n-x),
      Real.log (x : ℝ) * Real.log (((n-x)/d : ℕ) : ℝ))) ≤ (n : ℝ) / 10

/-- Lower estimate for the long-factor sum relative to the difference of the models. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
  let D := Nat.sqrt (n / n.sqrt.sqrt)
  let S := (Icc 1 D).filter (fun d => d.Coprime n)
  let X := (Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ x.Coprime n)
  let P := fun d : ℕ => (∑ k ∈ Icc d (n-1), Real.log ((k : ℝ) / d)) / (d.totient : ℝ)
  let M : ArithmeticFunction ℝ := ⟨fun d => if d ≤ D then (moebius d : ℝ) else 0, by simp⟩
  let W := 1 - M * (zeta : ArithmeticFunction ℝ)
  let A := M * ArithmeticFunction.log;
  -(∑ d ∈ S, (moebius d : ℝ) * Real.log (d : ℝ) * ((n : ℝ) / (d.totient : ℝ))) -
    (∑ d ∈ S, (moebius d : ℝ) * P d) - 3 * (n : ℝ) / 10 ≤
    ∑ x ∈ X, Real.log (x : ℝ) *
      ∑ p ∈ (n-x).divisorsAntidiagonal.filter (fun p => D < p.1 ∧ p.2 ≤ n / (D+1)),
        W p.1 * (A + W * A) p.2

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H3_R2.H3 := by
  intro h₁ h₂ n hn he
  let D := Nat.sqrt (n / n.sqrt.sqrt)
  let base := ∑ d ∈ moduli n D, (moebius d : ℝ) * Real.log (d : ℝ) *
    ((n : ℝ) / (d.totient : ℝ))
  have hs : (∑ d ∈ moduli n D, (moebius d : ℝ) *
      (reference n d - progression n d)) ≤ (n : ℝ) / 10 := h₁ n hn he
  simp only [mul_sub, sum_sub_distrib] at hs
  have ht : -base - (∑ d ∈ moduli n D, (moebius d : ℝ) * reference n d) -
      3 * (n : ℝ) / 10 ≤ ∑ x ∈ inputs n, Real.log (x : ℝ) * tailSum n D (n-x) := h₂ n hn he
  change -base - (2 : ℝ)/5 * n ≤ ∑ x ∈ inputs n, Real.log (x : ℝ) * vonMangoldt (n-x)
  rw [correlation n D (cutoff (by omega))]
  linarith only [hs, ht]

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R2_H3_R1
