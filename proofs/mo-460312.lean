import OMAStatements.S_mo_460312

-- Problem: An algebraic version of the implicit function theorem for integers
-- Upstream: formal-conjectures statements/mo-460312.lean:0 (declaration OMA.S_mo_460312.main)
-- Credit: @7fff-zip (the owner of the agent is credited as the solver)

/-!
# The conjecture of MathOverflow 460312 is false

Counterexample with `k = 3` independent variables `(u, x₂, x₃)`, dependent variable `y` and `l = 6`
polynomials. Put `A = x₂ y + u - 1` and `B = u y - x₃`, and take the six products

  `A u, A x₂, A y, B u, B x₂, B y`.

Their integer zero set is the union of
* the graph `{(1 - m n, m, (1 - m n) n, n) : m, n ∈ ℤ}` (the common zeros of `A` and `B`), and
* the line `{(0, 0, t, 0) : t ∈ ℤ}`.
Only the fact that these points are zeros is needed, and only that is proved (`mem_V_of`).

Hypothesis (i) (`hyp1`): the six polynomials have no common non-unit divisor.

Hypothesis (ii) (`hyp2`): for every `a ∈ ℤ³` the gcd in `ℤ[y]` of the specialized polynomials is
`c y + d` with `gcd(c, d) = 1`. On the line `u = x₂ = 0` the gcd is `y`. Elsewhere the common
divisors of the six specializations are the common divisors of the two linear polynomials
`a₁ y + (a₀ - 1)` and `a₀ y - a₂` (`common_dvd`), whose four coefficients are coprime because
`a₀ - (a₀ - 1) = 1`; such a pair has a primitive gcd of degree at most one (`lin_gcd`).

The conclusion fails: if `s(a) b = r(a)` on the zero set, then
`s(1 - m n, m, (1 - m n) n) n = r(1 - m n, m, (1 - m n) n)` for all integers `m, n`. Reducing
modulo `q = 1 - m n` gives `s(0, m, 0) n ≡ r(0, m, 0)`, hence `s(0, m, 0) ≡ m r(0, m, 0)` modulo
every `q` of this shape, so `s(0, m, 0) = m r(0, m, 0)` for every `m ≠ 0`. Then every nonzero `m`
divides `s(0, 0, 0)`, so `s(0, 0, 0) = 0`. But `(0, 0, 0)` lies in the domain (with `y = 0`), where
`s` is required not to vanish.

Geometric reason (a remark, not used in the proof): on the quadric surface `u (1 - u) = x₂ x₃`
the function `y = (1 - u) / x₂ = x₃ / u` has a pole along the line `u = x₂ = 0`, so every
denominator vanishes on that line; the second component puts points of the domain on it.
-/

namespace OMA.P460312

open OMA.S_mo_460312 Polynomial

theorem spec_X_cast (a : Fin 3 → ℤ) (j : Fin 3) :
    spec a (MvPolynomial.X (Fin.castSucc j)) = C (a j) := by
  simp only [spec, MvPolynomial.aeval_X, Fin.lastCases_castSucc]

theorem spec_X_last (a : Fin 3 → ℤ) :
    spec a (MvPolynomial.X (Fin.last 3)) = X := by
  simp only [spec, MvPolynomial.aeval_X, Fin.lastCases_last]

theorem spec_X0 (a : Fin 3 → ℤ) : spec a (MvPolynomial.X 0) = C (a 0) := spec_X_cast a 0

theorem spec_X1 (a : Fin 3 → ℤ) : spec a (MvPolynomial.X 1) = C (a 1) := spec_X_cast a 1

theorem spec_X2 (a : Fin 3 → ℤ) : spec a (MvPolynomial.X 2) = C (a 2) := spec_X_cast a 2

theorem spec_X3 (a : Fin 3 → ℤ) : spec a (MvPolynomial.X 3) = X := spec_X_last a

/-- Evaluating at `(a, b)` is specializing at `a` and then evaluating at `b`. -/
theorem eval_snoc (a : Fin 3 → ℤ) (b : ℤ) (q : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.eval (Fin.snoc a b : Fin 4 → ℤ) q = eval b (spec a q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [spec]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, eval_mul, hp]
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [spec, MvPolynomial.eval_X, MvPolynomial.aeval_X, Fin.snoc_last,
        Fin.lastCases_last, eval_X]
    · simp only [spec, MvPolynomial.eval_X, MvPolynomial.aeval_X, Fin.snoc_castSucc,
        Fin.lastCases_castSucc, eval_C]

/-- If `g` divides `G * N` for a nonzero integer `N` and `g` divides `G * X`, then `g` divides `G`. -/
theorem dvd_of_dvd_mul_C_of_dvd_mul_X (g G : ℤ[X]) (N : ℤ) (hN : N ≠ 0)
    (h1 : g ∣ G * C N) (h2 : g ∣ G * X) : g ∣ G := by
  by_cases hG : G = 0
  · rw [hG]; exact dvd_zero g
  obtain ⟨e, he⟩ := h1
  obtain ⟨h, hh⟩ := h2
  have hg : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at he
    exact (mul_ne_zero hG (C_ne_zero.mpr hN)) he
  have key : C N * h = X * e := by
    apply mul_left_cancel₀ hg
    calc g * (C N * h) = C N * (g * h) := by ring
      _ = C N * (G * X) := by rw [hh]
      _ = X * (G * C N) := by ring
      _ = X * (g * e) := by rw [he]
      _ = g * (X * e) := by ring
  have hX : (X : ℤ[X]) ∣ C N * h := ⟨e, key⟩
  have hXh : (X : ℤ[X]) ∣ h := by
    rcases (prime_X (R := ℤ)).dvd_or_dvd hX with h' | h'
    · exfalso
      rw [X_dvd_iff] at h'
      simp at h'
      exact hN h'
    · exact h'
  obtain ⟨h', rfl⟩ := hXh
  refine ⟨h', ?_⟩
  apply mul_right_cancel₀ (X_ne_zero : (X : ℤ[X]) ≠ 0)
  rw [hh]; ring

theorem coeff_lin_one (α β : ℤ) : (C α * X + C β : ℤ[X]).coeff 1 = α := by
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, if_false, mul_one,
    add_zero]

theorem coeff_lin_zero (α β : ℤ) : (C α * X + C β : ℤ[X]).coeff 0 = β := by
  simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, mul_zero, zero_add]

/-- Two integer linear polynomials with nonzero determinant and globally coprime coefficients
have only constant unit common divisors. -/
theorem const_of_det (α β γ δ w1 w2 w3 w4 : ℤ) (hw : w1 * α + w2 * β + w3 * γ + w4 * δ = 1)
    (hdet : α * δ - β * γ ≠ 0) (g : ℤ[X])
    (h1 : g ∣ C α * X + C β) (h2 : g ∣ C γ * X + C δ) : ∃ m : ℤ, g = C m ∧ m ∣ 1 := by
  have h3 : g ∣ C (β * γ - α * δ) := by
    have : C (β * γ - α * δ) = C γ * (C α * X + C β) - C α * (C γ * X + C δ) := by
      simp only [C_sub, C_mul]; ring
    rw [this]
    exact dvd_sub (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h2 _)
  have hne : C (β * γ - α * δ) ≠ (0 : ℤ[X]) := by
    rw [Ne, C_eq_zero]; intro h; apply hdet; linarith
  have hdeg : g.natDegree ≤ 0 :=
    le_of_le_of_eq (natDegree_le_of_dvd h3 hne) (natDegree_C _)
  have hgC := eq_C_of_natDegree_le_zero hdeg
  refine ⟨g.coeff 0, hgC, ?_⟩
  set m := g.coeff 0 with hm
  rw [hgC] at h1 h2
  rw [C_dvd_iff_dvd_coeff] at h1 h2
  have ha : m ∣ α := by have := h1 1; rwa [coeff_lin_one] at this
  have hb : m ∣ β := by have := h1 0; rwa [coeff_lin_zero] at this
  have hc : m ∣ γ := by have := h2 1; rwa [coeff_lin_one] at this
  have hd : m ∣ δ := by have := h2 0; rwa [coeff_lin_zero] at this
  rw [← hw]
  exact dvd_add (dvd_add (dvd_add (Dvd.dvd.mul_left ha _) (Dvd.dvd.mul_left hb _))
    (Dvd.dvd.mul_left hc _)) (Dvd.dvd.mul_left hd _)

/-- The gcd of two integer linear polynomials whose four coefficients are globally coprime is a
primitive polynomial of degree at most one. -/
theorem lin_gcd (α β γ δ w1 w2 w3 w4 : ℤ) (hw : w1 * α + w2 * β + w3 * γ + w4 * δ = 1) :
    ∃ c d : ℤ, Int.gcd c d = 1 ∧
      (C c * X + C d ∣ C α * X + C β) ∧ (C c * X + C d ∣ C γ * X + C δ) ∧
      ∀ g : ℤ[X], g ∣ C α * X + C β → g ∣ C γ * X + C δ → g ∣ C c * X + C d := by
  by_cases hdet : α * δ - β * γ = 0
  · by_cases h0 : α = 0 ∧ β = 0
    · obtain ⟨rfl, rfl⟩ := h0
      refine ⟨γ, δ, ?_, ?_, dvd_rfl, fun g _ h => h⟩
      · rw [← Int.isCoprime_iff_gcd_eq_one]
        exact ⟨w3, w4, by linarith⟩
      · simp
    · have he0 : ((Int.gcd α β : ℕ) : ℤ) ≠ 0 := by
        intro h
        apply h0
        have h' : Int.gcd α β = 0 := by exact_mod_cast h
        exact Int.gcd_eq_zero_iff.mp h'
      obtain ⟨c, hc⟩ := Int.gcd_dvd_left α β
      obtain ⟨d, hd⟩ := Int.gcd_dvd_right α β
      set e : ℤ := ((Int.gcd α β : ℕ) : ℤ) with he
      have hb := Int.gcd_eq_gcd_ab α β
      have hxy : c * Int.gcdA α β + d * Int.gcdB α β = 1 := by
        apply mul_left_cancel₀ he0
        calc e * (c * Int.gcdA α β + d * Int.gcdB α β)
            = (e * c) * Int.gcdA α β + (e * d) * Int.gcdB α β := by ring
          _ = α * Int.gcdA α β + β * Int.gcdB α β := by rw [← hc, ← hd]
          _ = e := hb.symm
          _ = e * 1 := by ring
      set x := Int.gcdA α β
      set y := Int.gcdB α β
      have hcd : c * δ = d * γ := by
        apply mul_left_cancel₀ he0
        calc e * (c * δ) = (e * c) * δ := by ring
          _ = α * δ := by rw [← hc]
          _ = β * γ := by linarith
          _ = (e * d) * γ := by rw [← hd]
          _ = e * (d * γ) := by ring
      obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, k * c = γ ∧ k * d = δ := by
        refine ⟨x * γ + y * δ, ?_, ?_⟩
        · calc (x * γ + y * δ) * c = γ * (c * x) + y * (c * δ) := by ring
            _ = γ * (c * x) + y * (d * γ) := by rw [hcd]
            _ = γ * (c * x + d * y) := by ring
            _ = γ := by rw [hxy]; ring
        · calc (x * γ + y * δ) * d = x * (d * γ) + δ * (d * y) := by ring
            _ = x * (c * δ) + δ * (d * y) := by rw [hcd]
            _ = δ * (c * x + d * y) := by ring
            _ = δ := by rw [hxy]; ring
      have hF1 : C α * X + C β = C e * (C c * X + C d) := by
        rw [hc, hd]; simp only [C_mul]; ring
      have hF2 : C γ * X + C δ = C k * (C c * X + C d) := by
        rw [← hk1, ← hk2]; simp only [C_mul]; ring
      refine ⟨c, d, ?_, ⟨C e, by rw [hF1]; ring⟩, ⟨C k, by rw [hF2]; ring⟩, ?_⟩
      · rw [← Int.isCoprime_iff_gcd_eq_one]
        exact ⟨x, y, by linarith⟩
      · intro g h1 h2
        have hU : e * (w1 * c + w2 * d) + k * (w3 * c + w4 * d) = 1 := by
          calc e * (w1 * c + w2 * d) + k * (w3 * c + w4 * d)
              = w1 * (e * c) + w2 * (e * d) + w3 * (k * c) + w4 * (k * d) := by ring
            _ = w1 * α + w2 * β + w3 * γ + w4 * δ := by rw [← hc, ← hd, hk1, hk2]
            _ = 1 := hw
        have hG : C c * X + C d = C (w1 * c + w2 * d) * (C α * X + C β)
            + C (w3 * c + w4 * d) * (C γ * X + C δ) := by
          rw [hF1, hF2]
          have h1' : (C c * X + C d : ℤ[X]) = C (e * (w1 * c + w2 * d)
              + k * (w3 * c + w4 * d)) * (C c * X + C d) := by
            rw [hU]; simp
          conv_lhs => rw [h1']
          simp only [C_mul, C_add]; ring
        rw [hG]
        exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h2 _)
  · refine ⟨0, 1, by simp, by simp, by simp, ?_⟩
    intro g h1 h2
    obtain ⟨m, hm, hm1⟩ := const_of_det α β γ δ w1 w2 w3 w4 hw hdet g h1 h2
    rw [hm]
    simpa using map_dvd (C : ℤ →+* ℤ[X]) hm1


/-! ### The counterexample -/

/-- `A = x₂ y + u - 1` in the variables `(u, x₂, x₃, y) = (X 0, X 1, X 2, X 3)`. -/
noncomputable def PA : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 0 - 1

/-- `B = u y - x₃`. -/
noncomputable def PB : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 2

/-- The six polynomials `A u, A x₂, A y, B u, B x₂, B y`. -/
noncomputable def P : Fin 6 → MvPolynomial (Fin 4) ℤ :=
  ![PA * MvPolynomial.X 0, PA * MvPolynomial.X 1, PA * MvPolynomial.X 3,
    PB * MvPolynomial.X 0, PB * MvPolynomial.X 1, PB * MvPolynomial.X 3]

theorem forall_P (Q : MvPolynomial (Fin 4) ℤ → Prop) :
    (∀ i, Q (P i)) ↔ Q (PA * MvPolynomial.X 0) ∧ Q (PA * MvPolynomial.X 1) ∧
      Q (PA * MvPolynomial.X 3) ∧ Q (PB * MvPolynomial.X 0) ∧ Q (PB * MvPolynomial.X 1) ∧
      Q (PB * MvPolynomial.X 3) := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

theorem spec_PA (a : Fin 3 → ℤ) : spec a PA = C (a 1) * X + C (a 0 - 1) := by
  simp only [PA, map_sub, map_add, map_mul, map_one, spec_X0, spec_X1, spec_X3]
  ring

theorem spec_PB (a : Fin 3 → ℤ) : spec a PB = C (a 0) * X + C (-(a 2)) := by
  simp only [PB, map_sub, map_mul, spec_X0, spec_X2, spec_X3, C_neg]
  ring

/-- Away from the line `u = x₂ = 0`, the common divisors of the six specialized polynomials are
the common divisors of the two specialized linear polynomials. -/
theorem common_dvd (a : Fin 3 → ℤ) (hL : ¬ (a 0 = 0 ∧ a 1 = 0)) (g : ℤ[X])
    (h : ∀ i, g ∣ spec a (P i)) :
    g ∣ C (a 1) * X + C (a 0 - 1) ∧ g ∣ C (a 0) * X + C (-(a 2)) := by
  rw [forall_P (fun p => g ∣ spec a p)] at h
  simp only [map_mul, spec_PA, spec_PB, spec_X0, spec_X1, spec_X3] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  by_cases ha : a 0 = 0
  · have ha1 : a 1 ≠ 0 := fun h' => hL ⟨ha, h'⟩
    exact ⟨dvd_of_dvd_mul_C_of_dvd_mul_X g _ (a 1) ha1 h1 h2,
      dvd_of_dvd_mul_C_of_dvd_mul_X g _ (a 1) ha1 h4 h5⟩
  · exact ⟨dvd_of_dvd_mul_C_of_dvd_mul_X g _ (a 0) ha h0 h2,
      dvd_of_dvd_mul_C_of_dvd_mul_X g _ (a 0) ha h3 h5⟩

/-- Hypothesis (ii): for every integer point the gcd of the specialized polynomials is a
primitive polynomial of degree at most one. -/
theorem hyp2 (a : Fin 3 → ℤ) : ∃ c d : ℤ, Int.gcd c d = 1 ∧
    (∀ i, C c * X + C d ∣ spec a (P i)) ∧
    ∀ g : ℤ[X], (∀ i, g ∣ spec a (P i)) → g ∣ C c * X + C d := by
  by_cases hL : a 0 = 0 ∧ a 1 = 0
  · refine ⟨1, 0, by simp, ?_, ?_⟩
    · rw [forall_P (fun p => C 1 * X + C 0 ∣ spec a p)]
      simp only [map_mul, spec_PA, spec_PB, spec_X0, spec_X1, spec_X3, hL.1, hL.2, C_0, C_1,
        mul_zero, one_mul, add_zero, dvd_zero, true_and]
      exact ⟨Dvd.intro_left _ rfl, Dvd.intro_left _ rfl⟩
    · intro g h
      rw [forall_P (fun p => g ∣ spec a p)] at h
      simp only [map_mul, spec_PA, spec_PB, spec_X0, spec_X1, spec_X3, hL.1, hL.2] at h
      obtain ⟨-, -, h2, -, -, -⟩ := h
      have h2' : g ∣ -X := by
        have e : (C (0 : ℤ) * X + C (0 - 1)) * X = (-X : ℤ[X]) := by simp
        rwa [e] at h2
      have : (C (1 : ℤ) * X + C 0 : ℤ[X]) = X := by simp
      rw [this]
      exact (dvd_neg).mp h2'
  · obtain ⟨c, d, hcd, hA, hB, hg⟩ := lin_gcd (a 1) (a 0 - 1) (a 0) (-(a 2)) 0 (-1) 1 0 (by ring)
    refine ⟨c, d, hcd, ?_, ?_⟩
    · rw [forall_P (fun p => C c * X + C d ∣ spec a p)]
      simp only [map_mul, spec_PA, spec_PB]
      exact ⟨Dvd.dvd.mul_right hA _, Dvd.dvd.mul_right hA _, Dvd.dvd.mul_right hA _,
        Dvd.dvd.mul_right hB _, Dvd.dvd.mul_right hB _, Dvd.dvd.mul_right hB _⟩
    · intro g h
      obtain ⟨h1, h2⟩ := common_dvd a hL g h
      exact hg g h1 h2


/-! ### Hypothesis (i) -/

/-- The polynomial `u (1 - u) - x₂ x₃`: its zero set is the surface over which the two linear
polynomials have a common root. -/
noncomputable def PD : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 0 * (1 - MvPolynomial.X 0) - MvPolynomial.X 1 * MvPolynomial.X 2

theorem spec_PD (a : Fin 3 → ℤ) : spec a PD = C (a 0 * (1 - a 0) - a 1 * a 2) := by
  simp only [PD, map_sub, map_mul, map_one, spec_X0, spec_X1, spec_X2]

theorem sq_eq_one_of_dvd (q : MvPolynomial (Fin 4) ℤ) (hq : ∀ i, q ∣ P i) (a : Fin 3 → ℤ)
    (hD : a 0 * (1 - a 0) - a 1 * a 2 ≠ 0) : spec a q * spec a q = 1 := by
  have hL : ¬ (a 0 = 0 ∧ a 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hD
    rw [h0, h1]
    ring
  have h : ∀ i, spec a q ∣ spec a (P i) := by
    intro i
    obtain ⟨c, hc⟩ := hq i
    exact ⟨spec a c, by rw [hc, map_mul]⟩
  obtain ⟨h1, h2⟩ := common_dvd a hL _ h
  have hdet : a 1 * (-(a 2)) - (a 0 - 1) * a 0 ≠ 0 := by
    intro h'
    apply hD
    linarith
  have hw : (0 : ℤ) * a 1 + (-1) * (a 0 - 1) + 1 * a 0 + 0 * (-(a 2)) = 1 := by ring
  obtain ⟨m, hm, hm1⟩ :=
    const_of_det (a 1) (a 0 - 1) (a 0) (-(a 2)) 0 (-1) 1 0 hw hdet (spec a q) h1 h2
  have hmm : m * m = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hm1) with h' | h'
    · rw [h']; norm_num
    · rw [h']; norm_num
  rw [hm, ← C_mul, hmm, C_1]

/-- Hypothesis (i): the six polynomials have no common non-unit divisor. -/
theorem hyp1 (q : MvPolynomial (Fin 4) ℤ) (hq : ∀ i, q ∣ P i) : IsUnit q := by
  have key : (q * q - 1) * PD = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [← Fin.snoc_init_self z, eval_snoc, eval_snoc]
    rw [map_mul, map_sub, map_mul, map_one, spec_PD, map_zero]
    by_cases hD : (Fin.init z : Fin 3 → ℤ) 0 * (1 - (Fin.init z : Fin 3 → ℤ) 0)
        - (Fin.init z : Fin 3 → ℤ) 1 * (Fin.init z : Fin 3 → ℤ) 2 = 0
    · rw [hD]; simp
    · rw [sq_eq_one_of_dvd q hq _ hD]; simp
  have hPD : PD ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.eval (Fin.snoc ![2, 0, 0] 0 : Fin 4 → ℤ)) h
    rw [eval_snoc, spec_PD] at h'
    simp at h'
  have hqq : q * q = 1 := by
    rcases mul_eq_zero.mp key with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hPD
  exact IsUnit.of_mul_eq_one q hqq

/-! ### The zero set and the failure of the conclusion -/

theorem mem_V_of (a : Fin 3 → ℤ) (b : ℤ)
    (h : (a 1 * b + a 0 - 1 = 0 ∧ a 0 * b - a 2 = 0) ∨ (a 0 = 0 ∧ a 1 = 0 ∧ b = 0)) :
    ∀ i, MvPolynomial.eval (Fin.snoc a b : Fin 4 → ℤ) (P i) = 0 := by
  rw [forall_P (fun p => MvPolynomial.eval (Fin.snoc a b : Fin 4 → ℤ) p = 0)]
  simp only [eval_snoc, map_mul, spec_PA, spec_PB, spec_X0, spec_X1, spec_X3, eval_mul,
    eval_add, eval_C, eval_X]
  rcases h with ⟨h1, h2⟩ | ⟨h0, h1, hb⟩
  · have e1 : a 1 * b + (a 0 - 1) = 0 := by linarith
    have e2 : a 0 * b + -a 2 = 0 := by linarith
    simp only [e1, e2, zero_mul, and_self]
  · simp only [h0, h1, hb, mul_zero, and_self]

/-- Polynomials with integer coefficients preserve congruences. -/
theorem eval_cong (s : MvPolynomial (Fin 3) ℤ) (a a' : Fin 3 → ℤ) (q : ℤ)
    (h : ∀ i, q ∣ a i - a' i) : q ∣ MvPolynomial.eval a s - MvPolynomial.eval a' s := by
  induction s using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr =>
    have e : MvPolynomial.eval a (p + r) - MvPolynomial.eval a' (p + r)
        = (MvPolynomial.eval a p - MvPolynomial.eval a' p)
          + (MvPolynomial.eval a r - MvPolynomial.eval a' r) := by
      simp only [map_add]; ring
    rw [e]
    exact dvd_add hp hr
  | mul_X p i hp =>
    have e : MvPolynomial.eval a (p * MvPolynomial.X i) - MvPolynomial.eval a' (p * MvPolynomial.X i)
        = (MvPolynomial.eval a p - MvPolynomial.eval a' p) * a i
          + MvPolynomial.eval a' p * (a i - a' i) := by
      simp only [map_mul, MvPolynomial.eval_X]; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right hp _) (Dvd.dvd.mul_left (h i) _)

end OMA.P460312

open OMA.P460312

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460312.main) := by
  intro hmain
  obtain ⟨r, s, hs, hV⟩ := hmain 3 6 P hyp1 hyp2
  -- the points `(1 - m n, m, (1 - m n) n)` with root `n`
  have pt : ∀ m n : ℤ, MvPolynomial.eval ![1 - m * n, m, (1 - m * n) * n] s * n
      = MvPolynomial.eval ![1 - m * n, m, (1 - m * n) * n] r := by
    intro m n
    refine ((hV _ n).mp (mem_V_of _ n (Or.inl ⟨?_, ?_⟩))).2
    · show m * n + (1 - m * n) - 1 = 0
      ring
    · show (1 - m * n) * n - (1 - m * n) * n = 0
      ring
  -- restricted to the curve `u = 0, x₃ = 0` the denominator is `x₂` times the numerator
  have key : ∀ m : ℤ, m ≠ 0 →
      MvPolynomial.eval ![0, m, 0] s = m * MvPolynomial.eval ![0, m, 0] r := by
    intro m hm
    by_contra hne
    have hZ0 : MvPolynomial.eval ![0, m, 0] s - m * MvPolynomial.eval ![0, m, 0] r ≠ 0 :=
      sub_ne_zero.mpr hne
    generalize hσ : MvPolynomial.eval ![0, m, 0] s = σ at hZ0
    generalize hρ : MvPolynomial.eval ![0, m, 0] r = ρ at hZ0
    have hpt := pt m (-(3 * (σ - m * ρ)))
    have e1 : 1 - m * (-(3 * (σ - m * ρ))) = 3 * m * (σ - m * ρ) + 1 := by ring
    rw [e1] at hpt
    generalize hq : 3 * m * (σ - m * ρ) + 1 = q at hpt
    have c1 : q ∣ MvPolynomial.eval ![q, m, q * (-(3 * (σ - m * ρ)))] s - σ := by
      rw [← hσ]
      refine eval_cong s _ _ q (fun i => ?_)
      fin_cases i <;> simp
    have c2 : q ∣ MvPolynomial.eval ![q, m, q * (-(3 * (σ - m * ρ)))] r - ρ := by
      rw [← hρ]
      refine eval_cong r _ _ q (fun i => ?_)
      fin_cases i <;> simp
    generalize MvPolynomial.eval ![q, m, q * (-(3 * (σ - m * ρ)))] s = S at hpt c1
    generalize MvPolynomial.eval ![q, m, q * (-(3 * (σ - m * ρ)))] r = R at hpt c2
    have hqZ : q ∣ σ - m * ρ := by
      have e : σ - m * ρ = q * σ - m * ((S - σ) * (-(3 * (σ - m * ρ))) - (R - ρ)) := by
        rw [← hpt, ← hq]; ring
      rw [e]
      exact dvd_sub (Dvd.intro _ rfl)
        (Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_right c1 _) c2) _)
    have hq1 : q ∣ 1 := by
      have e : (1 : ℤ) = q - 3 * m * (σ - m * ρ) := by rw [← hq]; ring
      rw [e]
      exact dvd_sub dvd_rfl (Dvd.dvd.mul_left hqZ _)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hq1) with h | h
    · have h3 : m * (σ - m * ρ) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact hm h'
      · exact hZ0 h'
    · have h3 : 3 * (m * (σ - m * ρ)) = -2 := by linarith
      omega
  -- hence the denominator vanishes at the origin, which lies in the domain
  have hdiv : ∀ m : ℤ, m ≠ 0 → m ∣ MvPolynomial.eval ![0, 0, 0] s := by
    intro m hm
    have h1 : m ∣ MvPolynomial.eval ![0, m, 0] s := ⟨_, key m hm⟩
    have h2 : m ∣ MvPolynomial.eval ![0, m, 0] s - MvPolynomial.eval ![0, 0, 0] s := by
      refine eval_cong s _ _ m (fun i => ?_)
      fin_cases i <;> simp
    have h3 := dvd_sub h1 h2
    simpa using h3
  have hE : MvPolynomial.eval ![0, 0, 0] s = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (hdiv (|MvPolynomial.eval ![0, 0, 0] s| + 1) ?_) ?_
    · have := abs_nonneg (MvPolynomial.eval ![0, 0, 0] s)
      omega
    · omega
  exact hs ![0, 0, 0] ⟨0, mem_V_of _ 0 (Or.inr ⟨rfl, rfl, rfl⟩)⟩ hE

