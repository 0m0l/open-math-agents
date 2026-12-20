import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1
import Mathlib

/-!
Reduction of the arithmetic input to the Solymosi–de Zeeuw rational-distance
theorem. Credit: @er3s56.

Compare a monic sextic with the square of its cubic polynomial part at
infinity. Integer square gaps then give finiteness on every bounded-denominator
slice. The two remaining inputs concern which primes occur in denominators and
how high the power of each fixed prime can be.
-/

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R2

open Polynomial Set

/-- For each curve, only finitely many primes occur in the reduced
abscissa denominators of its rational points. -/
def H1 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    ∃ primes : Finset ℕ, ∀ t : ℚ,
      (∃ y : ℚ, y^2 = ((t-a.1)^2+a.2)*((t-b.1)^2+b.2)*((t-c.1)^2+c.2)) →
      t.den.primeFactors ⊆ primes

/-- For each curve and each fixed prime, its exponent in the reduced
abscissa denominators is uniformly bounded over rational points. -/
def H2 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    ∀ p : ℕ, p.Prime → ∃ e : ℕ, ∀ t : ℚ,
      (∃ y : ℚ, y^2 = ((t-a.1)^2+a.2)*((t-b.1)^2+b.2)*((t-c.1)^2+c.2)) →
      t.den.factorization p ≤ e

theorem integer_square_gap (u v : ℤ) (hne : v ^ 2 ≠ u ^ 2) :
    |u| ≤ |v ^ 2 - u ^ 2| := by
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  rcases lt_trichotomy |u| |v| with h | h | h
  · have hstep : |u| + 1 ≤ |v| := by omega
    have hs := sq_le_sq₀ (by omega : 0 ≤ |u| + 1) hv |>.mpr hstep
    rw [abs_of_nonneg (by nlinarith [sq_abs u, sq_abs v] : 0 ≤ v ^ 2 - u ^ 2)]
    nlinarith [sq_abs u, sq_abs v]
  · exact (hne ((sq_abs v).symm.trans ((congrArg (· ^ 2) h.symm).trans (sq_abs u)))).elim
  · have hstep : |v| ≤ |u| - 1 := by omega
    have hs := sq_le_sq₀ hv (by omega : 0 ≤ |u| - 1) |>.mpr hstep
    rw [abs_of_nonpos (by nlinarith [sq_abs u, sq_abs v] : v ^ 2 - u ^ 2 ≤ 0)]
    nlinarith [sq_abs u, sq_abs v]

/-- Beyond finitely many integer abscissas, a nonzero polynomial remainder of
smaller degree than the proposed square root is smaller than the square gap. -/
theorem finite_integer_near_square (q r : ℤ[X]) (hr : r ≠ 0)
    (hdeg : r.degree < q.degree) :
    {n : ℤ | ∃ y : ℤ, y ^ 2 = q.eval n ^ 2 + r.eval n}.Finite := by
  apply ((finite_setOfPred_isRoot hr).union (finite_abs_eval_le_of_degree_lt hdeg)).subset
  rintro n ⟨y, hy⟩
  by_cases hz : r.eval n = 0
  · exact Or.inl hz
  · right
    change |q.eval n| ≤ |r.eval n|
    have he : y ^ 2 - q.eval n ^ 2 = r.eval n := by linarith
    simpa only [he] using integer_square_gap (q.eval n) y (by omega)

/-- Clearing the three denominators in the Laurent expansion of the square
root at infinity gives a cubic with leading coefficient 16. -/
theorem finite_integer_square_sextic (p : ℤ[X]) (hm : p.Monic)
    (hd : p.natDegree = 6) (hn : ¬ IsSquare (p.map (Int.castRingHom ℚ))) :
    {n : ℤ | ∃ y : ℤ, y ^ 2 = p.eval n}.Finite := by
  let a := p.coeff 5
  let b := p.coeff 4
  let c := p.coeff 3
  let d := p.coeff 2
  let e := p.coeff 1
  let f := p.coeff 0
  let u := 8 * a
  let v := 8 * b - 2 * a ^ 2
  let w := 8 * c - 4 * a * b + a ^ 3
  let q : ℤ[X] := 16 * X ^ 3 + C u * X ^ 2 + C v * X + C w
  let r : ℤ[X] := C (256 * d - 2 * u * w - v ^ 2) * X ^ 2 +
    C (256 * e - 2 * v * w) * X + C (256 * f - w ^ 2)
  have h6 : p.coeff 6 = 1 := hd ▸ hm.coeff_natDegree
  have expansion : p = X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
      C d * X ^ 2 + C e * X + C f := by
    calc
      p = _ := p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < 7)
      _ = _ := by simp [Finset.sum_range_succ, h6, a, b, c, d, e, f]; ring
  have identity : 256 * p = q ^ 2 + r := by
    rw [expansion]
    dsimp only [q, r, u, v, w]
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat]
    ring
  have dq : q.degree = 3 := by
    dsimp only [q]
    compute_degree!
  have dr : r.degree ≤ 2 := by
    dsimp only [r]
    compute_degree!
  have hr : r ≠ 0 := by
    intro hr
    apply hn
    let φ := Int.castRingHom ℚ
    refine ⟨C (1 / 16 : ℚ) * q.map φ, ?_⟩
    have h := congrArg (Polynomial.map φ) identity
    simp only [hr, add_zero, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat] at h
    calc
      p.map φ = C (1 / 256 : ℚ) * (256 * p.map φ) := by
        rw [← mul_assoc, ← C_ofNat (R := ℚ) 256, ← map_mul]
        norm_num
      _ = _ := by rw [h]; rw [← mul_mul_mul_comm, ← map_mul]; norm_num [pow_two]
  apply (finite_integer_near_square q r hr (by rw [dq]; exact dr.trans_lt (by decide))).subset
  rintro n ⟨y, hy⟩
  refine ⟨16 * y, ?_⟩
  have h := congrArg (Polynomial.eval n) identity
  simp only [eval_mul, eval_ofNat, eval_add, eval_pow] at h
  nlinarith

theorem monic_degree_six {K : Type*} [CommRing K] [IsDomain K] (a b c : K × K) :
    let q (v : K × K) : K[X] := (X - C v.1)^2 + C v.2
    (q a * q b * q c).Monic ∧ (q a * q b * q c).natDegree = 6 := by
  intro q
  have mon (s : K × K) : (q s).Monic := by
    apply ((monic_X_sub_C s.1).pow 2).add_of_left
    exact degree_C_le.trans_lt (by simp [degree_pow])
  have deg (s : K × K) : (q s).natDegree = 2 := by
    dsimp only [q]
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [natDegree_pow]
  refine ⟨((mon a).mul (mon b)).mul (mon c), ?_⟩
  rw [natDegree_mul ((mon a).mul (mon b)).ne_zero (mon c).ne_zero,
    natDegree_mul (mon a).ne_zero (mon b).ne_zero, deg, deg, deg]

-- uses note #675457
/-- Distinct monic positive quadratics give a squarefree sextic. The
irreducibility argument follows @theopavlove's note on the parent problem. -/
theorem sextic_not_square (a b c : ℚ × ℚ) (ha : 0 < a.2) (hb : 0 < b.2)
    (hc : 0 < c.2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let q (v : ℚ × ℚ) : ℚ[X] := (X - C v.1)^2 + C v.2
    ¬IsSquare (q a * q b * q c) := by
  intro q
  have mon (s : ℚ × ℚ) : (q s).Monic := by
    apply ((monic_X_sub_C s.1).pow 2).add_of_left
    exact degree_C_le.trans_lt (by simp [degree_pow])
  have deg (s : ℚ × ℚ) : (q s).natDegree = 2 := by
    dsimp only [q]
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [natDegree_pow]
  have irr {s : ℚ × ℚ} (hs : 0 < s.2) : Irreducible (q s) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [deg, Finset.mem_Icc]
    · intro x hroot
      exact (show 0 < (x - s.1)^2 + s.2 by positivity).ne'
        (by simpa [q, IsRoot] using hroot)
  have inj : Function.Injective q := by
    intro s t h
    have h₀ := congrArg (Polynomial.eval (0 : ℚ)) h
    have h₁ := congrArg (Polynomial.eval (1 : ℚ)) h
    simp [q] at h₀ h₁
    have he : s.1 = t.1 := by nlinarith
    exact Prod.ext he (by simpa [he] using h₀)
  have coprime {s t : ℚ × ℚ} (hs : 0 < s.2) (hst : s ≠ t) :
      IsRelPrime (q s) (q t) := by
    apply (irr hs).isRelPrime_iff_not_dvd.mpr
    intro h
    exact hst (inj (eq_of_dvd_of_natDegree_le_of_leadingCoeff h (by simp [deg])
      ((mon s).trans (mon t).symm)))
  have sf : Squarefree (q a * q b * q c) := squarefree_mul_iff.mpr
    ⟨(coprime ha hac).mul_left (coprime hb hbc),
      squarefree_mul_iff.mpr ⟨coprime ha hab, (irr ha).squarefree, (irr hb).squarefree⟩,
      (irr hc).squarefree⟩
  rintro ⟨s, hs⟩
  have hu : IsUnit s := sf s (hs ▸ dvd_rfl)
  have hdeg := natDegree_eq_zero_of_isUnit (hu.mul hu)
  have six : (q a * q b * q c).natDegree = 6 := (monic_degree_six a b c).2
  rw [← hs, six] at hdeg
  contradiction

theorem finite_integer_triple (a b c : ℤ × ℤ) :
    let ratPair (v : ℤ × ℤ) : ℚ × ℚ := (v.1, v.2)
    0 < (ratPair a).2 → 0 < (ratPair b).2 → 0 < (ratPair c).2 →
      ratPair a ≠ ratPair b → ratPair a ≠ ratPair c → ratPair b ≠ ratPair c →
    {n : ℤ | IsSquare ((((n : ℚ)-a.1)^2+a.2)*(((n : ℚ)-b.1)^2+b.2)*
      (((n : ℚ)-c.1)^2+c.2))}.Finite := by
  intro ratPair ha hb hc hab hac hbc
  let q (v : ℤ × ℤ) : ℤ[X] := (X - C v.1)^2 + C v.2
  let p := q a * q b * q c
  have hn : ¬IsSquare (p.map (Int.castRingHom ℚ)) := by
    simpa [p, q, ratPair] using
      sextic_not_square (ratPair a) (ratPair b) (ratPair c) ha hb hc hab hac hbc
  obtain ⟨mon, deg⟩ := monic_degree_six a b c
  apply (finite_integer_square_sextic p mon deg hn).subset
  intro n hn
  have hs : IsSquare ((p.eval n : ℤ) : ℚ) := by
    simpa [p, q] using hn
  obtain ⟨y, hy⟩ := Rat.isSquare_intCast_iff.mp hs
  exact ⟨y, by simpa [pow_two] using hy.symm⟩

/-- For the precise family of quadratics appearing in the merged R1.H1
reduction, the rational solutions with bounded abscissa denominator are finite.
The ordinate's denominator is unrestricted. -/
theorem finite_bounded_denominator (a b c : ℚ × ℚ) (ha : 0 < a.2)
    (hb : 0 < b.2) (hc : 0 < c.2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (bound : ℕ) :
    {t : ℚ | t.den ≤ bound ∧ ∃ y : ℚ,
      y ^ 2 = ((t-a.1)^2+a.2)*((t-b.1)^2+b.2)*((t-c.1)^2+c.2)}.Finite := by
  let k := bound + a.1.den + a.2.den + b.1.den + b.2.den + c.1.den + c.2.den
  let m : ℕ := k.factorial
  let ratPair (v : ℤ × ℤ) : ℚ × ℚ := (v.1, v.2)
  have hm : 0 < (m : ℚ) := by exact_mod_cast Nat.factorial_pos k
  have clear (x : ℚ) (hx : x.den ≤ k) : ∃ n : ℤ, (n : ℚ) = m * x := by
    obtain ⟨u, hu⟩ := Nat.dvd_factorial x.den_pos hx
    refine ⟨(u : ℤ) * x.num, ?_⟩
    dsimp only [m]
    rw [hu, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num x]
    ring
  have liftPair (v : ℚ × ℚ) (h₁ : v.1.den ≤ k) (h₂ : v.2.den ≤ k) :
      ∃ A : ℤ × ℤ, (ratPair A).1 = m * v.1 ∧ (ratPair A).2 = (m : ℚ)^2 * v.2 := by
    obtain ⟨x, hx⟩ := clear v.1 h₁
    obtain ⟨y, hy⟩ := clear v.2 h₂
    refine ⟨(x, (m : ℤ) * y), hx, ?_⟩
    change (((m : ℤ) * y : ℤ) : ℚ) = _
    push_cast
    rw [hy]
    ring
  obtain ⟨A, A₁, A₂⟩ := liftPair a (by dsimp [k]; omega) (by dsimp [k]; omega)
  obtain ⟨B, B₁, B₂⟩ := liftPair b (by dsimp [k]; omega) (by dsimp [k]; omega)
  obtain ⟨C, C₁, C₂⟩ := liftPair c (by dsimp [k]; omega) (by dsimp [k]; omega)
  have sep {x y s t : ℚ × ℚ} (hs₁ : s.1 = m * x.1) (hs₂ : s.2 = (m : ℚ)^2 * x.2)
      (ht₁ : t.1 = m * y.1) (ht₂ : t.2 = (m : ℚ)^2 * y.2) (hxy : x ≠ y) : s ≠ t := by
    rintro rfl
    exact hxy (Prod.ext (mul_left_cancel₀ hm.ne' (hs₁.symm.trans ht₁))
      (mul_left_cancel₀ (pow_ne_zero 2 hm.ne') (hs₂.symm.trans ht₂)))
  have finiteInt := finite_integer_triple A B C (A₂ ▸ mul_pos (sq_pos_of_pos hm) ha)
    (B₂ ▸ mul_pos (sq_pos_of_pos hm) hb) (C₂ ▸ mul_pos (sq_pos_of_pos hm) hc)
    (sep A₁ A₂ B₁ B₂ hab) (sep A₁ A₂ C₁ C₂ hac) (sep B₁ B₂ C₁ C₂ hbc)
  apply (finiteInt.image (fun n : ℤ => (n : ℚ) / m)).subset
  rintro t ⟨ht, y, hy⟩
  obtain ⟨n, hn⟩ := clear t (by dsimp [k]; omega)
  refine ⟨n, ?_, (div_eq_iff hm.ne').mpr (by rw [hn, mul_comm])⟩
  have fac (v : ℚ × ℚ) (V : ℤ × ℤ) (h₁ : (ratPair V).1 = m * v.1)
      (h₂ : (ratPair V).2 = (m : ℚ)^2 * v.2) :
      ((n : ℚ) - V.1)^2 + V.2 = (m : ℚ)^2 * ((t - v.1)^2 + v.2) := by
    change (V.1 : ℚ) = _ at h₁
    change (V.2 : ℚ) = _ at h₂
    rw [hn, h₁, h₂]
    ring
  refine ⟨(m : ℚ)^3 * y, ?_⟩
  simp only [fac a A A₁ A₂, fac b B B₁ B₂, fac c C C₁ C₂]
  linear_combination (m : ℚ)^6 * -hy

theorem main : H1 → H2 →
    OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1.H1 := by
  classical
  intro support powers a b c ha hb hc hab hac hbc
  let T := {t : ℚ | ∃ y : ℚ,
    y^2 = ((t-a.1)^2+a.2)*((t-b.1)^2+b.2)*((t-c.1)^2+c.2)}
  obtain ⟨primes, supportBound⟩ := support a b c ha hb hc hab hac hbc
  have primeBound := powers a b c ha hb hc hab hac hbc
  let e (p : ℕ) : ℕ := if hp : p.Prime then Classical.choose (primeBound p hp) else 0
  let bound := ∏ p ∈ primes, (p+1) ^ e p
  apply (finite_bounded_denominator a b c ha hb hc hab hac hbc bound).subset
  intro t (ht : t ∈ T)
  refine ⟨?_, ht⟩
  calc
    t.den = ∏ p ∈ t.den.primeFactors, p ^ t.den.factorization p :=
      (Nat.prod_factorization_pow_eq_self t.den_nz).symm
    _ ≤ ∏ p ∈ t.den.primeFactors, (p+1) ^ e p := by
      apply Finset.prod_le_prod'
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have he : t.den.factorization p ≤ e p := by
        simpa only [e, dif_pos prime] using (Classical.choose_spec (primeBound p prime) t ht)
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos p) he)
    _ ≤ bound := Nat.le_of_dvd (Finset.prod_pos (fun _ _ => pow_pos (Nat.succ_pos _) _))
      (Finset.prod_dvd_prod_of_subset _ _ _ (supportBound t ht))

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R2
