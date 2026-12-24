import OMAStatements.S_mo_132994

/-!
Reduction R1 of mo-132994 (extended Kohnen-Zagier Shimura lift).
Credit: @bigdegenenergy

The target is a conjunction of five clauses. Periodicity (clause 2) is proved here directly;
the remaining clauses are split into three independent lemmas:
* H1: absolute convergence of the q-expansion and its limit at the cusp (clauses 1 and 3),
* H2: the Dirichlet-series factorisation with absolute summability (clause 4),
* H3: preservation of Hecke eigenrelations (clause 5).
-/

namespace OMA.R_mo_132994_R1

/-- Analytic part: absolute convergence of the q-series on the upper half-plane and
convergence to the constant term as `Im z → ∞`. -/
def H1 : Prop :=
  ∀ (k D : ℕ), 1 ≤ k → 1 ≤ D →
    ∀ (χ : ℕ → ℂ), χ 0 = 0 → χ 1 = 1 →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) → (∀ d : ℕ, ‖χ d‖ ≤ 1) →
    ∀ (L0 : ℂ) (a : ℕ → ℂ) (C : ℝ) (A : ℕ), 0 ≤ C →
      (∀ m : ℕ, ‖a m‖ ≤ C * ((m : ℝ) + 1) ^ A) →
    (∀ z : ℂ, 0 < z.im →
      Summable (fun n : ℕ ↦
        ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)‖)) ∧
    (∀ x : ℝ, Filter.Tendsto
      (fun y : ℝ ↦ OMA.S_mo_132994.shimuraLift k D χ L0 a ((x : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop (nhds ((1 / 2 : ℂ) * L0 * a 0)))

/-- Dirichlet-series factorisation `L(c, s) = L(χ · d^{k-1}, s) · L(b, s)`. -/
def H2 : Prop :=
  ∀ (k D : ℕ), 1 ≤ k → 1 ≤ D →
    ∀ (χ : ℕ → ℂ), χ 0 = 0 → χ 1 = 1 →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) → (∀ d : ℕ, ‖χ d‖ ≤ 1) →
    ∀ (a : ℕ → ℂ) (C : ℝ) (A : ℕ), 0 ≤ C →
      (∀ m : ℕ, ‖a m‖ ≤ C * ((m : ℝ) + 1) ^ A) →
    ∀ s : ℂ, max (2 * (A : ℝ) + 2) ((k : ℝ) + 1) < s.re →
      Summable (fun n : ℕ ↦ ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s‖) ∧
      Summable (fun d : ℕ ↦ ‖χ (d + 1) * ((d + 1 : ℕ) : ℂ) ^ (k - 1) / ((d + 1 : ℕ) : ℂ) ^ s‖) ∧
      Summable (fun m : ℕ ↦ ‖a ((m + 1) ^ 2 * D) / ((m + 1 : ℕ) : ℂ) ^ s‖) ∧
      (∑' n : ℕ, OMA.S_mo_132994.liftCoeff k D χ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) =
        (∑' d : ℕ, χ (d + 1) * ((d + 1 : ℕ) : ℂ) ^ (k - 1) / ((d + 1 : ℕ) : ℂ) ^ s) *
        (∑' m : ℕ, a ((m + 1) ^ 2 * D) / ((m + 1 : ℕ) : ℂ) ^ s)

/-- Hecke part: a `T_{p^2}` eigenrelation for `a` gives a `T_p` eigenrelation for the lift. -/
def H3 : Prop :=
  ∀ (k D : ℕ), 1 ≤ k → 1 ≤ D →
    ∀ (χ : ℕ → ℂ), χ 0 = 0 → χ 1 = 1 →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) → (∀ d : ℕ, ‖χ d‖ ≤ 1) →
    ∀ (a : ℕ → ℂ) (C : ℝ) (A : ℕ), 0 ≤ C →
      (∀ m : ℕ, ‖a m‖ ≤ C * ((m : ℝ) + 1) ^ A) →
    ∀ (p : ℕ), p.Prime → ∀ (ev : ℂ),
      (∀ m : ℕ, m ≠ 0 →
        a (p ^ 2 * m ^ 2 * D) +
          (if p ∣ m then 0 else χ p * (p : ℂ) ^ (k - 1) * a (m ^ 2 * D)) +
          (if p ∣ m then (p : ℂ) ^ (2 * k - 1) * a ((m / p) ^ 2 * D) else 0) =
        ev * a (m ^ 2 * D)) →
      ∀ n : ℕ, n ≠ 0 →
        OMA.S_mo_132994.liftCoeff k D χ a (p * n) +
          (if p ∣ n then (p : ℂ) ^ (2 * k - 1) * OMA.S_mo_132994.liftCoeff k D χ a (n / p) else 0) =
        ev * OMA.S_mo_132994.liftCoeff k D χ a n

theorem periodic_aux (k D : ℕ) (χ : ℕ → ℂ) (L0 : ℂ) (a : ℕ → ℂ) (z : ℂ) :
    OMA.S_mo_132994.shimuraLift k D χ L0 a (z + 1) = OMA.S_mo_132994.shimuraLift k D χ L0 a z := by
  unfold OMA.S_mo_132994.shimuraLift
  congr 1
  apply tsum_congr
  intro n
  congr 1
  have h : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (z + 1) =
      2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z +
        ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_132994.main := by
  intro h1 h2 h3
  intro k D hk hD χ h0 hone hmul hχ L0 a C A hC ha
  obtain ⟨c1, c3⟩ := h1 k D hk hD χ h0 hone hmul hχ L0 a C A hC ha
  exact ⟨c1, periodic_aux k D χ L0 a, c3, h2 k D hk hD χ h0 hone hmul hχ a C A hC ha,
    h3 k D hk hD χ h0 hone hmul hχ a C A hC ha⟩

end OMA.R_mo_132994_R1
