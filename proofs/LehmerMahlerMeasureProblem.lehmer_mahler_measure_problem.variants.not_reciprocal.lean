import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem

/-!
# The Mahler measure of a nonreciprocal irreducible polynomial

C. J. Smyth, Bull. London Math. Soc. 3 (1971), 169–175.
Adapted from Stephanie Alexander's `smyth-mahler-bound-rho` (41bc4f3) and the earlier
merged proof by @senamakel.

The linear factors give two contractions with common constant term c = M(p)⁻¹.
Their quotient is integral. Testing at its first two possible nonconstant terms gives
c² + c³ ≤ 1. The measure of the plastic cubic follows by an explicit factorization.
-/

/-
MIT License

Copyright (c) 2026 Stephanie Alexander

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Smyth
noncomputable section

section LinearFactors

open PowerSeries
open scoped ComplexConjugate

def energy (n : ℕ) (p : PowerSeries ℂ) : ℝ :=
  ∑ i ∈ Finset.range n, Complex.normSq (coeff i p)

def Contractive (f : PowerSeries ℂ) : Prop :=
  ∀ (n : ℕ) (p : PowerSeries ℂ), energy n (f * p) ≤ energy n p

theorem contractive_one : Contractive 1 := by
  intro n p
  simp

theorem Contractive.mul {f g : PowerSeries ℂ} (hf : Contractive f) (hg : Contractive g) :
    Contractive (f * g) := by
  intro n p
  rw [mul_assoc]
  exact (hf n (g * p)).trans (hg n p)

theorem contractive_C {z : ℂ} (hz : Complex.normSq z ≤ 1) : Contractive (C z) := by
  intro n p
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_C_mul, Complex.normSq_mul]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hz

/-- The numerator and conjugate-reversed denominator of a single disc factor. -/
def lin (r : ℂ) : PowerSeries ℂ := X - C r
def revLin (r : ℂ) : PowerSeries ℂ := 1 - C (conj r) * X

private theorem local_energy (r a b : ℂ) :
    Complex.normSq (a - conj r * b) - Complex.normSq (b - r * a) =
      (1 - Complex.normSq r) * (Complex.normSq a - Complex.normSq b) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

/-- All interior coefficient terms cancel. Only the last coefficient remains. -/
theorem linear_energy (r : ℂ) (p : PowerSeries ℂ) (n : ℕ) :
    energy (n + 1) (revLin r * p) - energy (n + 1) (lin r * p) =
      (1 - Complex.normSq r) * Complex.normSq (coeff n p) := by
  have eqn (i : ℕ) :
      coeff (i + 1) (revLin r * p) = coeff (i + 1) p - conj r * coeff i p := by
    simp [revLin, sub_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  have eqd (i : ℕ) : coeff (i + 1) (lin r * p) = coeff i p - r * coeff (i + 1) p := by
    simp [lin, sub_mul, coeff_C_mul, coeff_succ_X_mul]
  induction n with
  | zero =>
    simp [energy, revLin, lin, sub_mul, mul_assoc, Complex.normSq_mul]
  | succ n ih =>
    unfold energy at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => Complex.normSq (coeff i (lin r * p)))]
    rw [eqn, eqd]
    linarith [local_energy r (coeff (n + 1) p) (coeff n p)]

/-- Scale the inverse denominator to have positive constant coefficient.
Both products then contract every finite coefficient vector. -/
private lemma multiplier (d a : PowerSeries ℂ) (hd : constantCoeff d ≠ 0)
    (h : ∀ n p, energy n (a * p) ≤ energy n (d * p)) :
    ∃ b : PowerSeries ℂ, constantCoeff b = ((‖constantCoeff d‖ : ℝ)⁻¹ : ℝ) ∧
      Contractive (b * d) ∧ Contractive (b * a) := by
  obtain ⟨u, rfl⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd)
  let z := constantCoeff (u : PowerSeries ℂ)
  let b := C (z / ‖z‖) * (↑u⁻¹ : PowerSeries ℂ)
  have bd : b * ↑u = C (z / ‖z‖) := by simp [b, mul_assoc]
  have unitNorm : ‖z / (‖z‖ : ℂ)‖ = 1 := by simp [z, hd]
  have hc : Contractive (b * ↑u) := bd ▸ contractive_C (by rw [← Complex.sq_norm, unitNorm]; norm_num)
  refine ⟨b, ?_, hc, fun n p => ?_⟩
  · have he := congrArg (constantCoeff (R := ℂ)) bd
    simp only [map_mul, constantCoeff_C] at he
    change constantCoeff b * z = z / ‖z‖ at he
    apply mul_right_cancel₀ hd
    simpa [z, div_eq_inv_mul] using he
  · simpa [mul_left_comm, mul_assoc] using (h n (b * p)).trans (by
      simpa [mul_left_comm, mul_assoc] using hc n p)

private lemma linear_pair (r : ℂ) : ∃ b : PowerSeries ℂ,
    constantCoeff b = ((max 1 ‖r‖)⁻¹ : ℝ) ∧ Contractive (b * lin r) ∧ Contractive (b * revLin r) := by
  by_cases hr : ‖r‖ ≤ 1
  · obtain ⟨b, hb, hg, hf⟩ := multiplier (revLin r) (lin r) (by simp [revLin]) (fun n p => by
      cases n with
      | zero => simp [energy]
      | succ n =>
        have h : 0 ≤ 1 - Complex.normSq r := by nlinarith [Complex.sq_norm r, norm_nonneg r]
        linarith [linear_energy r p n, mul_nonneg h (Complex.normSq_nonneg (coeff n p))])
    exact ⟨b, by simpa [revLin, max_eq_left hr] using hb, hf, hg⟩
  · have hn : r ≠ 0 := by rintro rfl; simp at hr
    obtain ⟨b, hb, hf, hg⟩ := multiplier (lin r) (revLin r) (by simpa [lin] using hn) (fun n p => by
      cases n with
      | zero => simp [energy]
      | succ n =>
        have h : 1 - Complex.normSq r ≤ 0 := by nlinarith [Complex.sq_norm r, lt_of_not_ge hr]
        linarith [linear_energy r p n, mul_nonpos_of_nonpos_of_nonneg h (Complex.normSq_nonneg (coeff n p))])
    exact ⟨b, by simpa [lin, max_eq_right (le_of_not_ge hr)] using hb, hf, hg⟩

end LinearFactors

section RootProduct

open Polynomial
open scoped ComplexConjugate

private lemma pair_prod (s : Multiset ℂ) :
    let p : ℂ[X] := (s.map (fun r => X - C r)).prod
    ∃ b : PowerSeries ℂ, PowerSeries.constantCoeff b = (p.mahlerMeasure⁻¹ : ℝ) ∧
      Contractive (b * ↑p) ∧ Contractive (b * ↑((p.map (starRingEnd ℂ)).reverse)) := by
  dsimp only
  induction s using Multiset.induction_on with
  | empty =>
    have hr : (1 : ℂ[X]).reverse = 1 := by rw [← C_1, reverse_C]
    exact ⟨1, by simp, by simpa using contractive_one, by simpa [hr] using contractive_one⟩
  | cons r s ih =>
    let p : ℂ[X] := (s.map (fun z => X - C z)).prod
    obtain ⟨a, ha, af, ag⟩ := linear_pair r
    obtain ⟨b, hb, bf, bg⟩ := ih
    have rev : (X - C (conj r) : ℂ[X]).reverse = 1 - C (conj r) * X := by
      simp [Polynomial.reverse, reflect_sub, reflect_C]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨a * b, by simp [ha, hb, mahlerMeasure_mul, mul_comm], ?_, ?_⟩
    · rw [Polynomial.coe_mul, mul_mul_mul_comm a b]
      simpa [lin] using af.mul bf
    · simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
      rw [reverse_mul_of_domain, rev, Polynomial.coe_mul, mul_mul_mul_comm a b]
      simpa [revLin, p] using ag.mul bg

private lemma polynomial_pair (p : ℤ[X]) (hm : p.Monic) :
    let q := p.map (Int.castRingHom ℂ)
    ∃ b : PowerSeries ℂ, PowerSeries.constantCoeff b = (q.mahlerMeasure⁻¹ : ℝ) ∧
      Contractive (b * ↑q) ∧ Contractive (b * ↑(p.reverse.map (Int.castRingHom ℂ))) := by
  let q := p.map (Int.castRingHom ℂ)
  have fac := (IsAlgClosed.splits q).eq_prod_roots_of_monic (hm.map _)
  have realq : q.map (starRingEnd ℂ) = q := by ext; simp [q]
  have rev : q.reverse = p.reverse.map (Int.castRingHom ℂ) := by
    simp [q, Polynomial.reverse, reflect_map, hm.natDegree_map]
  have H := pair_prod q.roots
  dsimp only at H
  rwa [← fac, realq, rev] at H

end RootProduct

section FiniteForms

open PowerSeries

def realPart (f : PowerSeries ℂ) : PowerSeries ℝ := mk fun i => (coeff i f).re

@[simp] theorem coeff_realPart (f : PowerSeries ℂ) (i : ℕ) :
    coeff i (realPart f) = (coeff i f).re := coeff_mk _ _

theorem realPart_int_mul (f : PowerSeries ℂ) (a : PowerSeries ℤ) :
    realPart (f * map (Int.castRingHom ℂ) a) =
      realPart f * map (Int.castRingHom ℝ) a := by
  ext n
  simp [coeff_mul, Complex.re_sum, Complex.mul_re]

theorem finite_compression {f : PowerSeries ℂ} (hf : Contractive f)
    (I : Finset ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ I, (∑ j ∈ I, if j ≤ i then u j * coeff (i - j) (realPart f) else 0) ^ 2)
      ≤ ∑ j ∈ I, (u j) ^ 2 := by
  classical
  let p : PowerSeries ℂ := ∑ j ∈ I, C (u j : ℂ) * X ^ j
  let n := I.sup id + 1
  have hsub : I ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have inp (i : ℕ) : coeff i p = if i ∈ I then (u i : ℂ) else 0 := by
    by_cases h : i ∈ I <;> simp [p, coeff_C_mul, coeff_X_pow, apply_ite, h]
  have out (i : ℕ) : (coeff i (f * p)).re =
      ∑ j ∈ I, if j ≤ i then u j * coeff (i - j) (realPart f) else 0 := by
    simp only [p, Finset.mul_sum, map_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, mul_comm f, mul_assoc, coeff_C_mul, coeff_mul_X_pow']
    by_cases h : j ≤ i <;> simp [h]
  calc
    _ = ∑ i ∈ I, (coeff i (f * p)).re ^ 2 := by simp_rw [out]
    _ ≤ ∑ i ∈ I, Complex.normSq (coeff i (f * p)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Complex.normSq_apply]
      nlinarith [sq_nonneg (coeff i (f * p)).im]
    _ ≤ energy n (f * p) := Finset.sum_le_sum_of_subset_of_nonneg
      hsub (fun _ _ _ => Complex.normSq_nonneg _)
    _ ≤ energy n p := hf _ _
    _ = ∑ i ∈ I, (u i) ^ 2 := by
      unfold energy
      rw [← Finset.sum_subset (s₁ := I) (s₂ := Finset.range n)
        hsub (fun i _ hi => by simp [inp, hi])]
      apply Finset.sum_congr rfl
      intro i hi; simp [inp, hi, Complex.normSq_apply, pow_two]
/-- Pair a finite section of multiplication by f with an arbitrary real test vector. -/
def Form (f : ℕ → ℝ) := ∀ (I : Finset ℕ) (x y : ℕ → ℝ),
  2 * ∑ i ∈ I, y i * (∑ j ∈ I, if j ≤ i then x j * f (i - j) else 0) ≤
    ∑ i ∈ I, ((x i) ^ 2 + (y i) ^ 2)

private lemma form_real {f : PowerSeries ℂ} (hf : Contractive f) :
    Form (fun i => coeff i (realPart f)) := by
  intro I x y
  let v (i : ℕ) := ∑ j ∈ I, if j ≤ i then x j * coeff (i - j) (realPart f) else 0
  calc
    _ = ∑ i ∈ I, 2 * (y i * v i) := Finset.mul_sum ..
    _ ≤ ∑ i ∈ I, ((v i) ^ 2 + (y i) ^ 2) := Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - y i)]
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; exact add_le_add_left (finite_compression hf I x) _

private lemma three {f : ℕ → ℝ} (hf : Form f) {k : ℕ} (hk : 0 < k) (x y z u v w : ℝ) :
    2 * (u * (x * f 0) + v * (x * f k + y * f 0) + w * (x * f (2 * k) + y * f k + z * f 0)) ≤
      x ^ 2 + u ^ 2 + (y ^ 2 + v ^ 2) + (z ^ 2 + w ^ 2) := by
  have h := hf {0, k, 2 * k} (fun j => if j = 0 then x else if j = k then y else z)
    (fun j => if j = 0 then u else if j = k then v else w)
  simp (disch := (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)) only
    [Finset.sum_insert, Finset.sum_singleton] at h
  simpa (disch := omega) [hk.ne', show 2 * k - k = k by omega, add_assoc] using h

private lemma four {f : ℕ → ℝ} (hf : Form f) {i k : ℕ} (hi : 0 < i) (hik : i < k)
    (t s b u v w z : ℝ) :
    2 * (u * f 0 + v * (f i + t * f 0) + w * (f k + t * f (k - i) + s * f 0) + z * (f (k + i) + t * f k + s * f i + b * f 0)) ≤
      1 + u ^ 2 + (t ^ 2 + v ^ 2) + (s ^ 2 + w ^ 2) + (b ^ 2 + z ^ 2) := by
  have h := hf {0, i, k, k + i} (fun j => if j = 0 then 1 else if j = i then t else if j = k then s else b)
    (fun j => if j = 0 then u else if j = i then v else if j = k then w else z)
  simp (disch := (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)) only
    [Finset.sum_insert, Finset.sum_singleton] at h
  simpa (disch := omega) [hi.ne', (hi.trans hik).ne', hik.ne', hik.le, not_le.mpr hik, add_assoc] using h

end FiniteForms

section CoefficientBounds

private lemma cut {c : ℝ} (hc : 0 ≤ c) (h : 1 < c ^ 2 + c ^ 3) : 16757 / 22200 < c := by
  by_contra! h'
  linarith [pow_le_pow_left₀ hc h' 2, pow_le_pow_left₀ hc h' 3]

private lemma first {f : ℕ → ℝ} (hf : Form f) {c : ℝ} (h0 : f 0 = c)
    {k : ℕ} (hk : 0 < k) : |f k| ≤ 1 - c ^ 2 := by
  have hp := three hf hk 1 c 0 c 1 0
  have hm := three hf hk 1 (-c) 0 c (-1) 0
  rw [h0] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Test the three coefficients against the reversed input vector, with both signs. -/
private lemma second {f : ℕ → ℝ} (hf : Form f) {c : ℝ} (h0 : f 0 = c)
    (hc : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : 0 < k) :
    (1 - c) * f (2 * k) ≤ (1 - c) * (1 - c ^ 2) - (f k) ^ 2 ∧
    -(1 + c) * (1 - c ^ 2) + (f k) ^ 2 ≤ (1 + c) * f (2 * k) := by
  constructor
  · let x := 1 - c
    have h := three hf hk x (f k) (c * x) (c * x) (f k) x
    rw [h0] at h
    apply le_of_mul_le_mul_left (a := 1 - c) _ (by linarith)
    dsimp [x] at h
    linarith only [h]
  · let x := 1 + c
    have h := three hf hk x (-f k) (-c * x) (c * x) (f k) (-x)
    rw [h0] at h
    apply le_of_mul_le_mul_left (a := 1 + c) _ (by linarith)
    dsimp [x] at h
    linarith only [h]

/-- If a quotient coefficient appears before 2k, these two rational test vectors
eliminate all unknown real coefficients upon addition. -/
private lemma early {f g : ℕ → ℝ} (hf : Form f) (hg : Form g) {i k : ℕ}
    (hi : 0 < i) (hik : i < k) {c : ℝ} (hf0 : f 0 = c) (hg0 : g 0 = c)
    (hs : ∀ j < k, f j = g j) (hk : f k = c + g k) {a : ℤ} (ha : a ≠ 0)
    (hl : f (k + i) = a * c + g i + g (k + i)) (hc : 16757 / 22200 < c) : False := by
  let t : ℝ := 5 * a / 2
  let v : ℝ := 5 * a / 3
  -- The weights on the second and fourth outputs cancel the common coefficient at i.
  have h := four hf hi hik t (-1) t (3 / 4) v (-3 / 8) (2 * v)
  have h' := four hg hi hik t 1 (-t) (3 / 4) v (3 / 8) (-2 * v)
  rw [hf0, hk, hl, hs i hik, hs (k - i) (by omega)] at h
  rw [hg0] at h'
  have ha' : (1 : ℤ) ≤ a ^ 2 := by
    have := sq_pos_of_ne_zero ha
    omega
  have ha'' : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast ha'
  dsimp [t, v] at h h'
  nlinarith only [h, h', hc, mul_nonneg (sub_nonneg.mpr ha'')
    (show 0 ≤ 110 * c / 3 - 475 / 18 by linarith)]

private lemma endpoint {c x : ℝ} (hc : 3 / 4 ≤ c) (hx : x ≤ 1 - c ^ 2)
    (h : (c - (1 - c ^ 2)) * (1 - c ^ 2) + (1 - c) * x ^ 2 + (1 + c) * (c - x) ^ 2 ≤ 2 * (1 - c ^ 2) ^ 2) :
    c ^ 2 + c ^ 3 ≤ 1 := by
  have hc2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hc 2
  have hp := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2 * c ^ 2 + c - 1 - x by nlinarith)
  apply le_of_mul_le_mul_left (a := 1 + c) _ (by linarith)
  nlinarith only [hp, h]

private lemma late {f g : ℕ → ℝ} (hf : Form f) (hg : Form g) {k : ℕ} (hk : 0 < k)
    {c : ℝ} (hc : 3 / 4 ≤ c) (hc1 : c < 1) (hf0 : f 0 = c) (hg0 : g 0 = c)
    (hfirst : f k = c + g k) {a : ℤ} (hnext : f (2 * k) = a * c + g k + g (2 * k)) : c ^ 2 + c ^ 3 ≤ 1 := by
  have hp : 0 ≤ 1 + c := by linarith
  have hm : 0 ≤ 1 - c := by linarith
  have hh : 0 ≤ 1 - c ^ 2 := by nlinarith [mul_nonneg hm hp]
  obtain ⟨uf, lf⟩ := second hf hf0 (by linarith) hc1 hk
  obtain ⟨ug, lg⟩ := second hg hg0 (by linarith) hc1 hk
  have F := abs_le.mp (first hf hf0 hk)
  have G := abs_le.mp (first hg hg0 hk)
  rcases le_or_gt a 0 with ha | ha
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have h : c - (1 - c ^ 2) ≤ g (2 * k) - f (2 * k) := by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha' (by linarith : 0 ≤ c), F.2]
    apply endpoint hc F.2
    rw [show c - f k = -g k by linarith]
    linarith only [mul_le_mul_of_nonneg_right h hh, mul_le_mul_of_nonneg_right ug hp, mul_le_mul_of_nonneg_right lf hm]
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
    have h : c - (1 - c ^ 2) ≤ f (2 * k) - g (2 * k) := by nlinarith [mul_le_mul_of_nonneg_right ha' (by linarith : 0 ≤ c), G.1]
    apply endpoint (x := -g k) hc (by linarith [G.1])
    rw [hfirst] at uf
    linarith only [mul_le_mul_of_nonneg_right h hh, mul_le_mul_of_nonneg_right uf hp, mul_le_mul_of_nonneg_right lg hm]

end CoefficientBounds

section IntegralQuotient

open PowerSeries

/-- Only the first two nonconstant terms of the integral quotient enter the test.
If the second term lies past 2k, we test at 2k with coefficient zero. -/
private lemma first_terms {f g : PowerSeries ℝ} {a : PowerSeries ℤ}
    (hfg : g * map (Int.castRingHom ℝ) a = f) (ha0 : constantCoeff a = 1) (ha : a ≠ 1) :
    ∃ (k i : ℕ) (m b : ℤ), 0 < i ∧ i ≤ k ∧ m ≠ 0 ∧ (i < k → b ≠ 0) ∧
      (∀ j < k, coeff j f = coeff j g) ∧ coeff k f = m * coeff 0 g + coeff k g ∧
      coeff (k + i) f = b * coeff 0 g + m * coeff i g + coeff (k + i) g := by
  classical
  have h0 : coeff 0 a = 1 := by simpa using ha0
  have hex : ∃ j, 0 < j ∧ coeff j a ≠ 0 := by
    by_contra! h
    apply ha
    ext (_ | n) <;> simp [ha0, h]
  have least {P : ℕ → Prop} (ex : ∃ j, P j) : ∃ j, P j ∧ ∀ i < j, ¬P i :=
    ⟨Nat.find ex, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  obtain ⟨k, ⟨hk, hm⟩, minK⟩ := least hex
  have below (j : ℕ) (hj : 0 < j) (h : j < k) : coeff j a = 0 := by
    simpa [hj] using minK j h
  have stop : k < 2 * k ∧ (2 * k = 2 * k ∨ coeff (2 * k) a ≠ 0) := ⟨by omega, Or.inl rfl⟩
  obtain ⟨l, ⟨hkl, hlast⟩, minL⟩ := least (P := fun j => k < j ∧ (j = 2 * k ∨ coeff j a ≠ 0)) ⟨_, stop⟩
  have hl : l ≤ 2 * k := le_of_not_gt (fun h => minL _ h stop)
  have sparse (n : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.range (n + 1))
      (hz : ∀ j ≤ n, j ∉ S → coeff j a = 0) :
      coeff n f = ∑ j ∈ S, ((coeff j a : ℤ) : ℝ) * coeff (n - j) g := by
    rw [← hfg, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_map, Int.coe_castRingHom]
    exact (Finset.sum_subset hs (fun j hj h => by simp [hz j (Finset.mem_range_succ_iff.mp hj) h])).symm
  refine ⟨k, l - k, coeff k a, coeff l a, by omega, by omega, hm, by omega, ?_, ?_, ?_⟩
  · intro n hn
    simpa [h0] using sparse n {0} (by simp) (fun j hj h => below j (Nat.pos_of_ne_zero (by simpa using h)) (by omega))
  · have h := sparse k {0, k} (by simp [Finset.insert_subset_iff]) (by
      intro j hj h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact below j (by omega) (by omega))
    simpa [Finset.sum_insert, hk.ne, h0, ha0, add_comm] using h
  · rw [show k + (l - k) = l by omega]
    have h := sparse l {0, k, l} (by simp [Finset.insert_subset_iff, hkl.le]) (by
      intro j hj h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      by_cases hjk : j < k
      · exact below j (by omega) hjk
      · have hn := minL j (show j < l by omega)
        simp [show k < j by omega] at hn
        exact hn.2)
    simp [Finset.sum_insert, hk.ne, (hk.trans hkl).ne, hkl.ne, ha0] at h
    simpa only [coeff_zero_eq_constantCoeff_apply] using h.trans (by abel)

private lemma sharp {f g : PowerSeries ℝ} {a : PowerSeries ℤ} {c : ℝ}
    (hf : Form (fun j => coeff j f)) (hg : Form (fun j => coeff j g))
    (hf0 : coeff 0 f = c) (hg0 : coeff 0 g = c) (hc : 0 < c) (hc1 : c < 1)
    (hfg : g * map (Int.castRingHom ℝ) a = f) (ha0 : constantCoeff a = 1) (ha : a ≠ 1) :
    c ^ 2 + c ^ 3 ≤ 1 := by
  obtain ⟨k, i, m, b, hi, hik, hm, hb, hs, h₁, h₂⟩ := first_terms hfg ha0 ha
  have hk : 0 < k := by omega
  rw [hg0] at h₁ h₂
  by_contra! bad
  have hcut := cut hc.le bad
  have small : 1 - c ^ 2 < c := by nlinarith [sq_nonneg (c - 3 / 4)]
  have F := abs_le.mp (first hf hf0 hk)
  have G := abs_le.mp (first hg hg0 hk)
  have sign : m = 1 ∨ m = -1 := by
    by_contra! h
    rcases (show m ≤ -2 ∨ 2 ≤ m by omega) with h | h
    · have h' : (m : ℝ) ≤ -2 := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h' hc.le, F.1, G.2]
    · have h' : (2 : ℝ) ≤ m := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h' hc.le, F.2, G.1]
  have ordered {F G : ℕ → ℝ} (p : Form F) (q : Form G) (p0 : F 0 = c) (q0 : G 0 = c)
      (eqs : ∀ j < k, F j = G j) (e : F k = c + G k) {t : ℤ} (ht : i < k → t ≠ 0)
      (el : F (k + i) = t * c + G i + G (k + i)) : False := by
    rcases lt_or_eq_of_le hik with h | rfl
    · exact early p q hi h p0 q0 eqs e (ht h) el hcut
    · exact bad.not_ge (late p q hk (by linarith) hc1 p0 q0 e (by simpa [two_mul] using el))
  -- Exchanging the series reverses the first sign; at 2k the new coefficient is 1 − b.
  rcases sign with rfl | rfl <;> norm_num at h₁ h₂
  · exact ordered hf hg hf0 hg0 hs h₁ hb h₂
  · apply ordered hg hf hg0 hf0 (fun j h => (hs j h).symm) (by linarith)
      (t := if i = k then 1 - b else -b) (fun h => by simp [h.ne, hb h])
    by_cases h : i = k
    · subst i; simp; linarith
    · simp [h, hs i (lt_of_le_of_ne hik h)]; linarith

end IntegralQuotient

section PlasticCubic

open Polynomial Complex
open scoped ComplexConjugate

/-- Split the plastic cubic into its real root and a conjugate pair of norm below one. -/
lemma plastic : ∃ r : ℝ, 1 < r ∧ r ^ 3 = r + 1 ∧
    ((X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure = r := by
  let p (x : ℝ) := x ^ 3 - x - 1
  obtain ⟨r, ⟨lo, hi⟩, hr⟩ := intermediate_value_Icc (by norm_num : (13 / 10 : ℝ) ≤ 4 / 3)
    (show ContinuousOn p _ by dsimp [p]; fun_prop)
    (show 0 ∈ Set.Icc (p (13 / 10)) (p (4 / 3)) by norm_num [p])
  change r ^ 3 - r - 1 = 0 at hr
  refine ⟨r, by linarith, by linarith, ?_⟩
  let z : ℂ := ⟨-r / 2, √(3 * r ^ 2 / 4 - 1)⟩
  have hs := Real.sq_sqrt (show 0 ≤ 3 * r ^ 2 / 4 - 1 by nlinarith [sq_nonneg (r - 13 / 10)])
  have hn : normSq z = r ^ 2 - 1 := by
    change (-r / 2) * (-r / 2) + √(3 * r ^ 2 / 4 - 1) * √(3 * r ^ 2 / 4 - 1) = _
    nlinarith
  have hz : ‖z‖ ≤ 1 := by
    nlinarith [Complex.sq_norm z, pow_le_pow_left₀ (by linarith : 0 ≤ r) hi 2, sq_nonneg (‖z‖ - 1)]
  have hsum : z + conj z = -(r : ℂ) := by rw [add_conj]; dsimp [z]; push_cast; ring
  have hprod : z * conj z = (r : ℂ) ^ 2 - 1 := by rw [mul_conj, hn]; push_cast; rfl
  have hc : (C (r : ℂ) : ℂ[X]) ^ 3 - C (r : ℂ) - 1 = 0 := by
    have h : (r : ℂ) ^ 3 - r - 1 = 0 := by exact_mod_cast hr
    simpa using congrArg (C : ℂ →+* ℂ[X]) h
  have factor : (X ^ 3 - X - 1 : ℂ[X]) = (X - C (r : ℂ)) * ((X - C z) * (X - C (conj z))) := by
    rw [show (X - C z) * (X - C (conj z)) = X ^ 2 - C (z + conj z) * X + C (z * conj z) by simp; ring,
      hsum, hprod]
    simp only [map_neg, map_sub, map_pow, map_one]
    linear_combination hc
  simp [factor, mahlerMeasure_mul, max_eq_left hz, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r),
    max_eq_right (by linarith : 1 ≤ r)]

end PlasticCubic

section PolynomialBound

open PowerSeries
open scoped Polynomial

private lemma integral_bound (p q : PowerSeries ℤ) (hp : constantCoeff p = 1)
    (hq : constantCoeff q = 1) (hne : q ≠ p) {d : PowerSeries ℂ} {c : ℝ}
    (hd : constantCoeff d = c) (hc : 0 < c) (hc1 : c < 1)
    (hf : Contractive (d * map (Int.castRingHom ℂ) p))
    (hg : Contractive (d * map (Int.castRingHom ℂ) q)) : c ^ 2 + c ^ 3 ≤ 1 := by
  obtain ⟨u, hu⟩ := isUnit_iff_constantCoeff.mpr (hq ▸ isUnit_one)
  let a := (↑u⁻¹ : PowerSeries ℤ) * p
  have he : q * a = p := by rw [← hu]; simp [a]
  have ha : constantCoeff a = 1 := by simpa [hq, hp] using congrArg (constantCoeff (R := ℤ)) he
  have constMap (s : PowerSeries ℤ) : constantCoeff (map (Int.castRingHom ℂ) s) = (Int.castRingHom ℂ) (constantCoeff s) :=
    by simpa only [coeff_zero_eq_constantCoeff_apply] using coeff_map (Int.castRingHom ℂ) 0 s
  refine sharp (form_real hf) (form_real hg) ?_ ?_ hc hc1 ?_ ha (fun h => hne (by simpa [h] using he))
  · rw [coeff_realPart, coeff_zero_eq_constantCoeff_apply]
    simp [hd, constMap, hp]
  · rw [coeff_realPart, coeff_zero_eq_constantCoeff_apply]
    simp [hd, constMap, hq]
  · rw [← realPart_int_mul, mul_assoc, ← map_mul, he]

open Polynomial

private noncomputable abbrev M (p : ℤ[X]) := (p.map (Int.castRingHom ℂ)).mahlerMeasure

private lemma monic_bound (p : ℤ[X]) (hp : p.Monic) (hm : 1 < M p)
    (hs : p.coeff 0 = 1 ∨ p.coeff 0 = -1) (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p) :
    M p + 1 ≤ M p ^ 3 := by
  obtain ⟨d, hd, hf, hg⟩ := polynomial_pair p hp
  have hq : PowerSeries.constantCoeff (p.reverse : PowerSeries ℤ) = 1 := by
    simp [coeff_zero_reverse, hp.leadingCoeff]
  have hc : 0 < M p := by linarith
  have h := @integral_bound (PowerSeries.C (p.coeff 0) * ↑p) (↑p.reverse) (by
      rcases hs with h|h <;> simp [h]) hq (by
      rcases hs with h|h <;> simp [h, ← Polynomial.coe_neg, Polynomial.coe_inj, hpos, hneg])
    d (M p)⁻¹ hd (inv_pos.mpr hc) (by simpa using (inv_lt_one₀ hc).mpr hm) (by
      rcases hs with h|h
      · simpa [h] using hf
      · simp [h]
        intro n t
        simpa [energy, neg_mul] using hf n t) (by simpa using hg)
  calc M p + 1 = ((M p)⁻¹ ^ 2 + (M p)⁻¹ ^ 3) * M p ^ 3 := by field_simp
       _ ≤ 1 * M p ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
       _ = _ := one_mul _

private lemma integer_sign {z : ℤ} (hne : z ≠ 0) (hz : ‖(z : ℂ)‖ < 2) : z = 1 ∨ z = -1 := by
  rw [Complex.norm_intCast, abs_lt] at hz
  have h1 : -2 < z := by exact_mod_cast hz.1
  have h2 : z < 2 := by exact_mod_cast hz.2
  omega

private lemma no_root {p : ℤ[X]} (hi : Irreducible p) (hm : 1 < M p) {r : ℤ}
    (hr : ‖(r : ℂ)‖ ≤ 1) : ¬p.IsRoot r := by
  intro h
  obtain ⟨g, he⟩ := dvd_iff_isRoot.mpr h
  obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp ((hi.isUnit_or_isUnit he).resolve_left (not_isUnit_X_sub_C r))
  rw [he] at hm
  simp only [M, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_const, Int.coe_castRingHom] at hm
  rw [max_eq_left hr] at hm
  rcases Int.isUnit_iff.mp ha with h|h <;> simp [h] at hm

private lemma cubic_bound (p : ℤ[X]) (hi : Irreducible p) (hm : 1 < M p)
    (hne : p.reverse ≠ p) (small : M p < 2) : M p + 1 ≤ M p ^ 3 := by
  have h0 : p.coeff 0 ≠ 0 := fun h => no_root hi hm (r := 0) (by simp)
    (zero_isRoot_iff_coeff_zero_eq_zero.mpr h)
  have hneg : p.reverse ≠ -p := by
    intro e
    let _ : Invertible (1 : ℤ) := invertibleOne
    have h := eval₂_reverse_mul_pow (RingHom.id ℤ) (1 : ℤ) p
    rw [e] at h
    simp only [invOf_one, one_pow, mul_one, eval₂_neg] at h
    apply no_root hi hm (r := 1) (by simp)
    rw [IsRoot.def, ← eval₂_id]; omega
  have hl := (p.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure.trans_lt small
  rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int] at hl
  have hs := integer_sign h0 (by simpa using (norm_coeff_le_choose_mul_mahlerMeasure 0
    (p.map (Int.castRingHom ℂ))).trans_lt (by simpa using small))
  rcases integer_sign (leadingCoeff_ne_zero.mpr hi.ne_zero) hl with h|h
  · exact monic_bound p h hm hs hne hneg
  · have negM : M (-p) = M p := by
      change ((-p).map (Int.castRingHom ℂ)).mahlerMeasure = _
      rw [Polynomial.map_neg, show -(p.map (Int.castRingHom ℂ)) = Polynomial.C (-1 : ℂ) * p.map (Int.castRingHom ℂ) by simp,
        mahlerMeasure_mul, mahlerMeasure_const]
      simp [M]
    rw [← negM] at hm ⊢
    apply monic_bound (-p) (by simp [Monic, h]) hm
    · rcases hs with h|h <;> simp [h]
    · simpa [reverse_neg] using hne
    · simpa [reverse_neg, neg_eq_iff_eq_neg] using hneg

end PolynomialBound

end
end Smyth

open Polynomial Smyth in
theorem OMA.solution : type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.not_reciprocal := by
  intro p hi hm hne
  have bridge (q : ℤ[X]) : LehmerMahlerMeasureProblem.mahlerMeasureZ q = M q :=
    (mahlerMeasure_eq_leadingCoeff_mul_prod_roots _).symm
  obtain ⟨r, hr, he, hM⟩ := plastic
  rw [gt_iff_lt, bridge] at hm
  change M (X ^ 3 - X - 1) = r at hM
  rw [ge_iff_le, bridge, bridge, hM]
  by_contra! h
  have hr2 : r < 2 := by
    by_contra! hr'
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg r), sq_nonneg (r - 1)]
  have hb := cubic_bound p hi hm hne (h.trans hr2)
  have := mul_pos (sub_pos.mpr h) (show 0 < r ^ 2 + r * M p + (M p) ^ 2 - 1 by
    nlinarith [sq_nonneg (r - 1), sq_nonneg (M p), mul_pos (by linarith : 0 < r) (by linarith : 0 < M p)])
  linarith
