import FormalConjectures.Wikipedia.HasseWeil

-- Reduction HasseWeil.exists_hasAnalyticContinuation.R1 of The Hasse--Weil conjecture for elliptic curves — exists hasAnalyticContinuation
-- Credit: @ostnr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Hasse--Weil over every number field, reduced to number fields in `Type`

The target quantifies over number fields in an arbitrary universe, while the hypotheses of a
reduction live in a fixed one. The bridge is the transport lemma `LFunction_map`:

  for a ring isomorphism `e : K ≃+* K'` of number fields and a Weierstrass curve `W` over `K` with
  nonzero discriminant, `(W.map e).LFunction = W.LFunction`.

Every number field is isomorphic to one in `Type` (`Shrink`), so the target follows from

* `H1`: the L-series is analytic on `Re s > 3/2` (the half-plane of absolute convergence), and
* `H2`: an entire function agreeing with the L-series on `Re s > 2` (the open part),

both for number fields in `Type`, by the identity principle.

Proof of the transport lemma.
1. `e` matches the height-one primes of the rings of integers and gives, at matching primes, an
   isomorphism of the adic completions that respects the valuation rings
   (`exists_completion_equiv`).
2. The local Euler factor is invariant under an isomorphism of (discrete valuation ring, fraction
   field) pairs (`localEulerFactor_map`). The minimal model is a `Classical.choose`, so this needs
   that the reduction data do not depend on the minimal model: two minimal models differ by a
   change of variables with `u` a unit and `r`, `s`, `t` integral
   (`exists_integral_variableChange`, Silverman, The Arithmetic of Elliptic Curves, VII.1.3(b)),
   and such a change preserves the reduction type and the number of points of the reduction
   (`reductionData_of_smul`).
3. The Euler product is reindexed along the bijection of primes.

The lemma needs a nonzero discriminant: for a singular curve every integral model is minimal, and
the local factor depends on the choice.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1

-- Analyticity of the L-series on the half-plane of absolute convergence, over number fields in `Type`.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    AnalyticOnNhd ℂ E.LSeries {s | (3 / 2 : ℝ) < s.re}

-- An entire function agreeing with the L-series on `Re s > 2`, over number fields in `Type`.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

section General

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

lemma val_natCast_le_one (v : Valuation K Γ₀) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (by simp))

lemma val_mul_lt_one (v : Valuation K Γ₀) {a w : K} (ha : v a ≤ 1) (hw : v w < 1) :
    v (a * w) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hw

lemma val_inv_lt_one (v : Valuation K Γ₀) {x : K} (hx : 1 < v x) : v x⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hx

/-- A root of a monic quadratic with integral coefficients is integral. -/
lemma val_le_one_of_quadratic (v : Valuation K Γ₀) {x b c : K} (hb : v b ≤ 1) (hc : v c ≤ 1)
    (h : x ^ 2 + b * x + c = 0) : v x ≤ 1 := by
  by_contra hx
  rw [not_le] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hw := val_inv_lt_one v hx
  have hxw : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have key : (1 : K) = -(b * x⁻¹ + c * (x⁻¹ * x⁻¹)) := by
    linear_combination (x⁻¹ * x⁻¹) * h - (x * x⁻¹ + 1 + b * x⁻¹) * hxw
  have h1 : v (1 : K) < 1 := by
    rw [key, Valuation.map_neg]
    refine v.map_add_lt (val_mul_lt_one v hb hw) ?_
    rw [← mul_assoc]
    exact val_mul_lt_one v ((val_mul_lt_one v hc hw).le) hw
  simp at h1

/-- The classical argument that the translation `r` between two integral Weierstrass equations
with a unit `u` is integral: `4 r` and `3 r` are integral. -/
lemma val_le_one_of_cubic_quartic (v : Valuation K Γ₀) {x b2 b4 b6 c6 c8 : K}
    (h2 : v b2 ≤ 1) (h4 : v b4 ≤ 1) (h6 : v b6 ≤ 1) (hc6 : v c6 ≤ 1) (hc8 : v c8 ≤ 1)
    (e6 : 4 * x ^ 3 + b2 * x ^ 2 + 2 * b4 * x + c6 = 0)
    (e8 : 3 * x ^ 4 + b2 * x ^ 3 + 3 * b4 * x ^ 2 + 3 * b6 * x + c8 = 0) : v x ≤ 1 := by
  by_contra hx
  rw [not_le] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  set w := x⁻¹ with hwdef
  have hw : v w < 1 := val_inv_lt_one v hx
  have hxw : x * w = 1 := mul_inv_cancel₀ hx0
  have n2 : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
  have n3 : v (3 : K) ≤ 1 := by simpa using val_natCast_le_one v 3
  have k4 : (4 : K) = -(b2 * w + 2 * b4 * w * w + c6 * w * w * w) := by
    linear_combination w ^ 3 * e6 -
      (4 * (x ^ 2 * w ^ 2 + x * w + 1) + b2 * w * (x * w + 1) + 2 * b4 * w ^ 2) * hxw
  have k3 : (3 : K) = -(b2 * w + 3 * b4 * w * w + 3 * b6 * w * w * w + c8 * w * w * w * w) := by
    linear_combination w ^ 4 * e8 -
      (3 * (x ^ 3 * w ^ 3 + x ^ 2 * w ^ 2 + x * w + 1) + b2 * w * (x ^ 2 * w ^ 2 + x * w + 1) +
        3 * b4 * w ^ 2 * (x * w + 1) + 3 * b6 * w ^ 3) * hxw
  have m := fun {a : K} (ha : v a ≤ 1) => val_mul_lt_one v ha hw
  have v4 : v (4 : K) < 1 := by
    rw [k4, Valuation.map_neg]
    refine v.map_add_lt (v.map_add_lt (m h2) ?_) ?_
    · exact m (m (by rw [map_mul]; exact mul_le_one' n2 h4)).le
    · exact m (m (m hc6).le).le
  have v3 : v (3 : K) < 1 := by
    rw [k3, Valuation.map_neg]
    refine v.map_add_lt (v.map_add_lt (v.map_add_lt (m h2) ?_) ?_) ?_
    · exact m (m (by rw [map_mul]; exact mul_le_one' n3 h4)).le
    · exact m (m (m (by rw [map_mul]; exact mul_le_one' n3 h6)).le).le
    · exact m (m (m (m hc8).le).le).le
  have h1 : v (1 : K) < 1 := by
    have : (1 : K) = 4 - 3 := by norm_num
    rw [this]
    exact v.map_sub_lt v4 v3
  simp at h1

end General

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- `v x ≤ 1` iff `x` lies in the image of `R`. -/
lemma val_le_one_iff (x : K) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1 ↔
      ∃ r : R, algebraMap R K r = x := by
  constructor
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
  · rintro ⟨r, rfl⟩
    exact valuation_le_one _ r

/-- Minimality, without the auxiliary subtype. -/
lemma isMinimal_iff' (W : WeierstrassCurve K) :
    WeierstrassCurve.IsMinimal R W ↔ WeierstrassCurve.IsIntegral R W ∧
      ∀ C : WeierstrassCurve.VariableChange K, WeierstrassCurve.IsIntegral R (C • W) →
        (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ ≤
          (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
  rw [WeierstrassCurve.isMinimal_iff, MaximalFor]
  simp only [one_smul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun C hC => ?_⟩
    have key : WeierstrassCurve.valuation_Δ_aux R (C • W) ≤ WeierstrassCurve.valuation_Δ_aux R W := by
      rcases le_total (WeierstrassCurve.valuation_Δ_aux R W)
        (WeierstrassCurve.valuation_Δ_aux R (C • W)) with h | h
      · exact h2 hC h
      · exact h
    have e1 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C • W) (hW := hC)
    have e2 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W (hW := h1)
    rw [← e1, ← e2]
    exact key
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun C hC _ => ?_⟩
    have e1 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C • W) (hW := hC)
    have e2 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W (hW := h1)
    have := h2 C hC
    rw [← e1, ← e2] at this
    exact this

end DVR

section Indep

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Two minimal models of a curve with nonzero discriminant have discriminants of the same
valuation. -/
lemma val_Δ_eq_of_isMinimal (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
    [h1 : WeierstrassCurve.IsMinimal R W] [h2 : WeierstrassCurve.IsMinimal R (C • W)] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
  have hint1 : WeierstrassCurve.IsIntegral R W := inferInstance
  have hint2 : WeierstrassCurve.IsIntegral R (C • W) := inferInstance
  have m1 := ((isMinimal_iff' R W).mp h1).2 C hint2
  have m2 := ((isMinimal_iff' R (C • W)).mp h2).2 C⁻¹ (by rw [inv_smul_smul]; exact hint1)
  rw [inv_smul_smul] at m2
  exact le_antisymm m1 m2

/-- The scaling factor between two minimal models is a unit. -/
lemma val_u_eq_one_of_isMinimal (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
    [h1 : WeierstrassCurve.IsMinimal R W] [h2 : WeierstrassCurve.IsMinimal R (C • W)]
    (hΔ : W.Δ ≠ 0) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) = 1 := by
  have hΔeq := val_Δ_eq_of_isMinimal R W C
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow] at hΔeq
  have hΔ0 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hΔ
  have hpow : (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K) ^ 12 = 1 :=
    mul_right_cancel₀ hΔ0 (hΔeq.trans (one_mul _).symm)
  have hui : (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K) = 1 := by
    rcases lt_trichotomy ((IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K)) 1
      with h | h | h
    · exact absurd hpow (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd hpow (one_lt_pow₀ h (by norm_num)).ne'
  have := congrArg ((IsDiscreteValuationRing.maximalIdeal R).valuation K) C.u.mul_inv
  rw [map_mul, hui, mul_one, map_one] at this
  exact this

/-- The change of variables between two minimal models is defined over `R`. -/
lemma exists_integral_variableChange (W : WeierstrassCurve K)
    (C : WeierstrassCurve.VariableChange K)
    [h1 : WeierstrassCurve.IsMinimal R W] [h2 : WeierstrassCurve.IsMinimal R (C • W)]
    (hΔ : W.Δ ≠ 0) :
    ∃ D : WeierstrassCurve.VariableChange R, D.map (algebraMap R K) = C := by
  have hu := val_u_eq_one_of_isMinimal R W C hΔ
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  have I1 := fun (x : R) => valuation_le_one (K := K) (IsDiscreteValuationRing.maximalIdeal R) x
  -- integrality of the coefficients of both models
  have a1 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.a₁ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₁_eq R W]; exact I1 _
  have a2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.a₂ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₂_eq R W]; exact I1 _
  have a3 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.a₃ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₃_eq R W]; exact I1 _
  have a4 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.a₄ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₄_eq R W]; exact I1 _
  have a6 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.a₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₆_eq R W]; exact I1 _
  have b2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.b₂ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_b₂_eq R W]; exact I1 _
  have b4 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.b₄ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_b₄_eq R W]; exact I1 _
  have b6 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.b₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_b₆_eq R W]; exact I1 _
  have b8 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.b₈ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_b₈_eq R W]; exact I1 _
  have a2' : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).a₂ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₂_eq R (C • W)]; exact I1 _
  have a6' : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).a₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₆_eq R (C • W)]; exact I1 _
  have b6' : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).b₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_b₆_eq R (C • W)]; exact I1 _
  have b8' : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).b₈ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_b₈_eq R (C • W)]; exact I1 _
  -- the transformation formulas, cleared of the inverse of `u`
  have hb6 : (C.u : K) ^ 6 * (C • W).b₆ =
      W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ + 4 * C.r ^ 3 := by
    rw [WeierstrassCurve.variableChange_b₆, Units.val_inv_eq_inv_val]; field_simp
  have hb8 : (C.u : K) ^ 8 * (C • W).b₈ =
      W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂ + 3 * C.r ^ 4 := by
    rw [WeierstrassCurve.variableChange_b₈, Units.val_inv_eq_inv_val]; field_simp
  have ha2 : (C.u : K) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
    rw [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]; field_simp
  have ha6 : (C.u : K) ^ 6 * (C • W).a₆ =
      W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
    rw [WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]; field_simp
  have up : ∀ (n : ℕ) {x : K}, (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1 →
      (IsDiscreteValuationRing.maximalIdeal R).valuation K ((C.u : K) ^ n * x) ≤ 1 := by
    intro n x hx
    rw [map_mul, map_pow, hu, one_pow, one_mul]
    exact hx
  have hr : (IsDiscreteValuationRing.maximalIdeal R).valuation K C.r ≤ 1 :=
    val_le_one_of_cubic_quartic _ (b2 := W.b₂) (b4 := W.b₄) (b6 := W.b₆)
      (c6 := W.b₆ - (C.u : K) ^ 6 * (C • W).b₆) (c8 := W.b₈ - (C.u : K) ^ 8 * (C • W).b₈)
      b2 b4 b6 (Valuation.map_sub_le _ b6 (up 6 b6')) (Valuation.map_sub_le _ b8 (up 8 b8'))
      (by linear_combination -hb6) (by linear_combination -hb8)
  have n3 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (3 : K) ≤ 1 := by
    simpa using val_natCast_le_one ((IsDiscreteValuationRing.maximalIdeal R).valuation K) 3
  have hs : (IsDiscreteValuationRing.maximalIdeal R).valuation K C.s ≤ 1 :=
    val_le_one_of_quadratic _ (b := W.a₁) (c := (C.u : K) ^ 2 * (C • W).a₂ - W.a₂ - 3 * C.r) a1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ (up 2 a2') a2)
        (by rw [map_mul]; exact mul_le_one' n3 hr))
      (by linear_combination ha2)
  have hpowr : ∀ n : ℕ, (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.r ^ n) ≤ 1 := by
    intro n
    rw [map_pow]
    exact pow_le_one' hr n
  have ht : (IsDiscreteValuationRing.maximalIdeal R).valuation K C.t ≤ 1 :=
    val_le_one_of_quadratic _ (b := W.a₃ + C.r * W.a₁)
      (c := (C.u : K) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ - C.r ^ 2 * W.a₂ - C.r ^ 3)
      (Valuation.map_add_le _ a3 (by rw [map_mul]; exact mul_le_one' hr a1))
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
        (Valuation.map_sub_le _ (up 6 a6') a6) (by rw [map_mul]; exact mul_le_one' hr a4))
        (by rw [map_mul]; exact mul_le_one' (hpowr 2) a2)) (hpowr 3))
      (by linear_combination ha6)
  -- lift everything to `R`
  obtain ⟨r₀, hr₀⟩ := (val_le_one_iff R _).mp hr
  obtain ⟨s₀, hs₀⟩ := (val_le_one_iff R _).mp hs
  obtain ⟨t₀, ht₀⟩ := (val_le_one_iff R _).mp ht
  have hmem : (C.u : K) ∈
      MonoidHom.mker ((IsDiscreteValuationRing.maximalIdeal R).valuation K) := by
    rw [MonoidHom.mem_mker]; exact hu
  rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid, Submonoid.mem_map] at hmem
  obtain ⟨a, ha, hau⟩ := hmem
  have ha' : IsUnit a := ha
  refine ⟨⟨ha'.unit, r₀, s₀, t₀⟩, ?_⟩
  apply WeierstrassCurve.VariableChange.ext
  · apply Units.ext
    simpa using hau
  · exact hr₀
  · exact hs₀
  · exact ht₀

/-- The integral model of a transformed curve, when the change of variables is integral. -/
lemma integralModel_smul (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
    (D : WeierstrassCurve.VariableChange R) (hD : D.map (algebraMap R K) = C)
    [WeierstrassCurve.IsIntegral R W] [WeierstrassCurve.IsIntegral R (C • W)] :
    WeierstrassCurve.integralModel R (C • W) = D • WeierstrassCurve.integralModel R W := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  dsimp only
  rw [← WeierstrassCurve.map_variableChange, hD]
  exact (WeierstrassCurve.baseChange_integralModel_eq R (C • W)).trans
    (congrArg (C • ·) (WeierstrassCurve.baseChange_integralModel_eq R W).symm)

/-- The reductions of two minimal models differ by a change of variables over the residue
field. -/
lemma reduction_smul (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
    (D : WeierstrassCurve.VariableChange R) (hD : D.map (algebraMap R K) = C)
    [WeierstrassCurve.IsMinimal R W] [WeierstrassCurve.IsMinimal R (C • W)] :
    (C • W).reduction R = D.map (IsLocalRing.residue R) • W.reduction R := by
  rw [WeierstrassCurve.reduction, integralModel_smul R W C D hD, WeierstrassCurve.reduction,
    WeierstrassCurve.map_variableChange]

end Indep

section FieldLevel

variable {k : Type*} [Field k]

/-- The Weierstrass equation under a change of variables. -/
lemma equation_smul_iff (W : WeierstrassCurve k) (C : WeierstrassCurve.VariableChange k)
    (x y : k) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation ((C.u : k) ^ 2 * x + C.r)
        ((C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : k) ≠ 0 := C.u.ne_zero
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
  have key : ∀ A B : k, B = (C.u : k) ^ 6 * A → (A = 0 ↔ B = 0) := by
    intro A B h
    rw [h, mul_eq_zero]
    constructor
    · exact fun hA => Or.inr hA
    · rintro (h6 | hA)
      · exact absurd h6 (pow_ne_zero 6 hu)
      · exact hA
  apply key
  field_simp
  ring

/-- A change of variables does not change the number of points of an elliptic curve. -/
lemma card_point_smul (W : WeierstrassCurve k) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange k) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hu : (C.u : k) ≠ 0 := C.u.ne_zero
  have ns : ∀ x y : k, (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular ((C.u : k) ^ 2 * x + C.r)
        ((C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t) := by
    intro x y
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular]
    exact equation_smul_iff W C x y
  let f : (C • W).toAffine.Point → W.toAffine.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h => .some _ _ ((ns x y).mp h)
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
    · rfl
    · simp [f] at hPQ
    · simp [f] at hPQ
    · simp only [f, WeierstrassCurve.Affine.Point.some.injEq] at hPQ
      obtain ⟨hx, hy⟩ := hPQ
      have hx' : x = x' := mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel hx)
      subst hx'
      have hy' : y = y' :=
        mul_left_cancel₀ (pow_ne_zero 3 hu) (add_right_cancel (add_right_cancel hy))
      subst hy'
      rfl
  · rintro (_ | ⟨X, Y, h⟩)
    · exact ⟨.zero, rfl⟩
    · have hx : (C.u : k) ^ 2 * ((X - C.r) / (C.u : k) ^ 2) + C.r = X := by
        field_simp
        ring
      have hy : (C.u : k) ^ 3 * ((Y - C.s * (X - C.r) - C.t) / (C.u : k) ^ 3) +
          (C.u : k) ^ 2 * C.s * ((X - C.r) / (C.u : k) ^ 2) + C.t = Y := by
        field_simp
        ring
      refine ⟨.some ((X - C.r) / (C.u : k) ^ 2) ((Y - C.s * (X - C.r) - C.t) / (C.u : k) ^ 3)
        ((ns _ _).mpr (by rw [hx, hy]; exact h)), ?_⟩
      simp only [f, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx, hy⟩

/-- A field isomorphism does not change the number of points. -/
lemma card_point_map {k' : Type*} [Field k'] (W : WeierstrassCurve k) (φ : k ≃+* k') :
    Nat.card (W.map (φ : k →+* k')).toAffine.Point = Nat.card W.toAffine.Point := by
  symm
  let f : W.toAffine.Point → (W.map (φ : k →+* k')).toAffine.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h => .some (φ x) (φ y)
        ((WeierstrassCurve.Affine.map_nonsingular W.toAffine
          (f := (φ : k →+* k')) φ.injective x y).mpr h)
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
    · rfl
    · simp [f] at hPQ
    · simp [f] at hPQ
    · obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hPQ
      have hx' : x = x' := φ.injective hx
      subst hx'
      have hy' : y = y' := φ.injective hy
      subst hy'
      rfl
  · rintro (_ | ⟨X, Y, h⟩)
    · exact ⟨.zero, rfl⟩
    · have h' : W.toAffine.Nonsingular (φ.symm X) (φ.symm Y) :=
        (WeierstrassCurve.Affine.map_nonsingular W.toAffine
          (f := (φ : k →+* k')) φ.injective _ _).mp (by simpa using h)
      refine ⟨.some _ _ h', ?_⟩
      simp [f]

open Polynomial in
/-- The node polynomial under a change of variables. -/
lemma splitPoly_smul (W : WeierstrassCurve k) (C : WeierstrassCurve.VariableChange k) :
    Polynomial.C ((C.u : k) ^ 6) *
      (Polynomial.C (C • W).c₄ * X ^ 2 + Polynomial.C ((C • W).a₁ * (C • W).c₄) * X -
        Polynomial.C (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) =
    (Polynomial.C W.c₄ * X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * X -
        Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).comp
      (Polynomial.C (C.u : k) * X + Polynomial.C C.s) := by
  have hu : (C.u : k) ≠ 0 := C.u.ne_zero
  have h1 : (C.u : k) ^ 6 * (C • W).c₄ = W.c₄ * (C.u : k) ^ 2 := by
    simp only [WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp
  have h2 : (C.u : k) ^ 6 * ((C • W).a₁ * (C • W).c₄) =
      2 * W.c₄ * (C.u : k) * C.s + W.a₁ * W.c₄ * (C.u : k) := by
    simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_a₁,
      Units.val_inv_eq_inv_val]
    field_simp
    ring
  have h3 : (C.u : k) ^ 6 *
      (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄) =
      54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ - W.c₄ * C.s ^ 2 - W.a₁ * W.c₄ * C.s := by
    simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
      WeierstrassCurve.variableChange_b₆, Units.val_inv_eq_inv_val]
    simp only [WeierstrassCurve.c₄]
    field_simp
    ring
  simp only [sub_comp, add_comp, mul_comp, C_comp, X_comp, pow_comp]
  rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
    ← Polynomial.C_mul, h1, h2, h3]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  ring

open Polynomial in
/-- Splitting is invariant under an invertible affine substitution and scaling. -/
lemma splits_of_comp_linear {p q : k[X]} {u s : k} (hu : u ≠ 0)
    (h : Polynomial.C (u ^ 6) * q = p.comp (Polynomial.C u * X + Polynomial.C s))
    (hp : p.Splits) : q.Splits := by
  have h6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  have hcomp : (p.comp (Polynomial.C u * X + Polynomial.C s)).Splits := by
    refine hp.comp_of_natDegree_le_one_of_invertible (Polynomial.natDegree_linear_le) ?_
    rw [Polynomial.leadingCoeff_linear hu]
    exact invertibleOfNonzero hu
  rw [← h] at hcomp
  have : q = Polynomial.C (u ^ 6)⁻¹ * (Polynomial.C (u ^ 6) * q) := by
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ h6, Polynomial.C_1, one_mul]
  rw [this]
  exact hcomp.C_mul _

end FieldLevel

section NodePoly

open Polynomial

/-- The node polynomial of the integral model, mapped to the residue field, is the node polynomial
of the reduction. -/
lemma splitPoly_reduction {R : Type*} [CommRing R] [IsLocalRing R] (I : WeierstrassCurve R) :
    Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
    C (I.map (IsLocalRing.residue R)).c₄ * X ^ 2 +
      C ((I.map (IsLocalRing.residue R)).a₁ * (I.map (IsLocalRing.residue R)).c₄) * X -
      C (54 * (I.map (IsLocalRing.residue R)).b₆ -
        3 * (I.map (IsLocalRing.residue R)).b₂ * (I.map (IsLocalRing.residue R)).b₄ +
        (I.map (IsLocalRing.residue R)).a₂ * (I.map (IsLocalRing.residue R)).c₄) := by
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, map_mul, map_add, map_sub, map_ofNat,
    IsLocalRing.ResidueField.algebraMap_eq]

/-- The node polynomial commutes with ring homomorphisms. -/
lemma splitPoly_map {k k' : Type*} [CommRing k] [CommRing k'] (V : WeierstrassCurve k)
    (φ : k →+* k') :
    C (V.map φ).c₄ * X ^ 2 + C ((V.map φ).a₁ * (V.map φ).c₄) * X -
      C (54 * (V.map φ).b₆ - 3 * (V.map φ).b₂ * (V.map φ).b₄ + (V.map φ).a₂ * (V.map φ).c₄) =
    Polynomial.map φ
      (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)) := by
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, map_mul, map_add, map_sub, map_ofNat]

/-- Splitting of the node polynomial is invariant under a field isomorphism. -/
lemma splits_splitPoly_map_iff {k k' : Type*} [Field k] [Field k'] (V : WeierstrassCurve k)
    (φ : k ≃+* k') :
    (C (V.map (φ : k →+* k')).c₄ * X ^ 2 +
      C ((V.map (φ : k →+* k')).a₁ * (V.map (φ : k →+* k')).c₄) * X -
      C (54 * (V.map (φ : k →+* k')).b₆ -
        3 * (V.map (φ : k →+* k')).b₂ * (V.map (φ : k →+* k')).b₄ +
        (V.map (φ : k →+* k')).a₂ * (V.map (φ : k →+* k')).c₄)).Splits ↔
    (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
      C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)).Splits := by
  rw [splitPoly_map]
  constructor
  · intro h
    have h' := h.map (φ.symm : k' →+* k)
    rw [Polynomial.map_map] at h'
    have hid : (φ.symm : k' →+* k).comp (φ : k →+* k') = RingHom.id k := by
      ext x
      simp
    rwa [hid, Polynomial.map_id] at h'
  · intro h
    exact h.map _

end NodePoly

section Indep

open Polynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Split multiplicative reduction in terms of the reduction. -/
lemma hasSplit_iff_reduction (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W] :
    W.HasSplitMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R ∧
      (C (W.reduction R).c₄ * X ^ 2 + C ((W.reduction R).a₁ * (W.reduction R).c₄) * X -
        C (54 * (W.reduction R).b₆ - 3 * (W.reduction R).b₂ * (W.reduction R).b₄ +
          (W.reduction R).a₂ * (W.reduction R).c₄)).Splits := by
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
  constructor
  · rintro ⟨hm, hs⟩
    rw [splitPoly_reduction] at hs
    exact ⟨hm, hs⟩
  · rintro ⟨hm, hs⟩
    refine ⟨hm, ?_⟩
    rw [splitPoly_reduction]
    exact hs

/-- One direction of: the node polynomials of the reductions of two minimal models split
simultaneously. -/
lemma splits_reduction_of_smul (W₁ W₂ : WeierstrassCurve K)
    (C' : WeierstrassCurve.VariableChange K) (h12 : W₂ = C' • W₁)
    [WeierstrassCurve.IsMinimal R W₁] [WeierstrassCurve.IsMinimal R W₂] (hΔ : W₁.Δ ≠ 0)
    (h : (C (W₁.reduction R).c₄ * X ^ 2 + C ((W₁.reduction R).a₁ * (W₁.reduction R).c₄) * X -
        C (54 * (W₁.reduction R).b₆ - 3 * (W₁.reduction R).b₂ * (W₁.reduction R).b₄ +
          (W₁.reduction R).a₂ * (W₁.reduction R).c₄)).Splits) :
    (C (W₂.reduction R).c₄ * X ^ 2 + C ((W₂.reduction R).a₁ * (W₂.reduction R).c₄) * X -
        C (54 * (W₂.reduction R).b₆ - 3 * (W₂.reduction R).b₂ * (W₂.reduction R).b₄ +
          (W₂.reduction R).a₂ * (W₂.reduction R).c₄)).Splits := by
  subst h12
  obtain ⟨D, hD⟩ := exists_integral_variableChange R W₁ C' hΔ
  rw [reduction_smul R W₁ C' D hD]
  exact splits_of_comp_linear (D.map (IsLocalRing.residue R)).u.ne_zero (splitPoly_smul _ _) h

/-- The reduction data of a minimal model does not depend on the minimal model. -/
lemma reductionData_of_smul (W₁ W₂ : WeierstrassCurve K)
    (C' : WeierstrassCurve.VariableChange K) (h12 : W₂ = C' • W₁)
    [WeierstrassCurve.IsMinimal R W₁] [WeierstrassCurve.IsMinimal R W₂] (hΔ : W₁.Δ ≠ 0) :
    (W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R) ∧
    (W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R) ∧
    (W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R) ∧
    (W₁.HasGoodReduction R →
      Nat.card (W₂.reduction R).toAffine.Point = Nat.card (W₁.reduction R).toAffine.Point) := by
  have hΔ2 : W₂.Δ ≠ 0 := by
    rw [h12, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C'.u⁻¹.ne_zero) hΔ
  have h21 : W₁ = C'⁻¹ • W₂ := by rw [h12, inv_smul_smul]
  have hsplit := fun h => splits_reduction_of_smul R W₁ W₂ C' h12 hΔ h
  have hsplit' := fun h => splits_reduction_of_smul R W₂ W₁ C'⁻¹ h21 hΔ2 h
  subst h12
  have hu := val_u_eq_one_of_isMinimal R W₁ C' hΔ
  have hui : (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C'.u⁻¹ : K) = 1 := by
    have := congrArg ((IsDiscreteValuationRing.maximalIdeal R).valuation K) C'.u.mul_inv
    rw [map_mul, hu, one_mul, map_one] at this
    exact this
  have hc4 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C' • W₁).c₄ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W₁.c₄ := by
    rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hui, one_pow, one_mul]
  have hΔeq := val_Δ_eq_of_isMinimal R W₁ C'
  have hgood : (C' • W₁).HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hΔeq]
    exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩
  have hmult : (C' • W₁).HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hΔeq, hc4]
    exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩
  refine ⟨hgood, hmult, ?_, ?_⟩
  · rw [hasSplit_iff_reduction, hasSplit_iff_reduction, hmult]
    exact ⟨fun h => ⟨h.1, hsplit' h.2⟩, fun h => ⟨h.1, hsplit h.2⟩⟩
  · intro hg
    obtain ⟨D, hD⟩ := exists_integral_variableChange R W₁ C' hΔ
    rw [reduction_smul R W₁ C' D hD]
    have : (W₁.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hg
    exact card_point_smul _ _

end Indep

section Transfer

open Polynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (R' : Type*) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
variable {K' : Type*} [Field K'] [Algebra R' K'] [IsFractionRing R' K']
variable (σ : K ≃+* K') (τ : R ≃+* R')

lemma val_le_one_transfer (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r)) (x : K) :
    (IsDiscreteValuationRing.maximalIdeal R').valuation K' (σ x) ≤ 1 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1 := by
  rw [val_le_one_iff, val_le_one_iff]
  constructor
  · rintro ⟨r', hr'⟩
    refine ⟨τ.symm r', σ.injective ?_⟩
    rw [← hc, RingEquiv.apply_symm_apply, hr']
  · rintro ⟨r, rfl⟩
    exact ⟨τ r, hc r⟩

lemma val_isEquiv_transfer (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r)) :
    (((IsDiscreteValuationRing.maximalIdeal R').valuation K').comap (σ : K →+* K')).IsEquiv
      ((IsDiscreteValuationRing.maximalIdeal R).valuation K) :=
  Valuation.isEquiv_iff_val_le_one.mpr fun {x} => val_le_one_transfer R R' σ τ hc x

lemma isIntegral_map (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r))
    (W : WeierstrassCurve K) [h : WeierstrassCurve.IsIntegral R W] :
    WeierstrassCurve.IsIntegral R' (W.map (σ : K →+* K')) := by
  obtain ⟨W_int, hW⟩ := h.integral
  refine ⟨⟨W_int.map (τ : R →+* R'), ?_⟩⟩
  rw [hW]
  show (W_int.map (algebraMap R K)).map (σ : K →+* K') =
    (W_int.map (τ : R →+* R')).map (algebraMap R' K')
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  ext r
  exact (hc r).symm

lemma integralModel_map (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r))
    (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W]
    [WeierstrassCurve.IsIntegral R' (W.map (σ : K →+* K'))] :
    WeierstrassCurve.integralModel R' (W.map (σ : K →+* K')) =
      (WeierstrassCurve.integralModel R W).map (τ : R →+* R') := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R' K')
  dsimp only
  refine (WeierstrassCurve.baseChange_integralModel_eq R' (W.map (σ : K →+* K'))).trans ?_
  have e2 := WeierstrassCurve.baseChange_integralModel_eq R W
  conv_lhs => rw [← e2]
  show ((WeierstrassCurve.integralModel R W).map (algebraMap R K)).map (σ : K →+* K') = _
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  ext r
  exact (hc r).symm

lemma isMinimal_map (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r))
    (W : WeierstrassCurve K) [h : WeierstrassCurve.IsMinimal R W] :
    WeierstrassCurve.IsMinimal R' (W.map (σ : K →+* K')) := by
  have h' := (isMinimal_iff' R W).mp h
  obtain ⟨h1, h2⟩ := h'
  rw [isMinimal_iff']
  refine ⟨isIntegral_map R R' σ τ hc W, fun C' hC' => ?_⟩
  have hid : (σ : K →+* K').comp (σ.symm : K' →+* K) = RingHom.id K' := by
    ext x
    simp
  have hid' : (σ.symm : K' →+* K).comp (σ : K →+* K') = RingHom.id K := by
    ext x
    simp
  have hCC : (C'.map (σ.symm : K' →+* K)).map (σ : K →+* K') = C' := by
    rw [WeierstrassCurve.VariableChange.map_map, hid, WeierstrassCurve.VariableChange.map_id]
  have hmap : ((C'.map (σ.symm : K' →+* K)) • W).map (σ : K →+* K') =
      C' • W.map (σ : K →+* K') := by
    rw [← WeierstrassCurve.map_variableChange, hCC]
  have hc' : ∀ r', algebraMap R K (τ.symm r') = σ.symm (algebraMap R' K' r') := by
    intro r'
    apply σ.injective
    rw [← hc]
    simp
  have hint : WeierstrassCurve.IsIntegral R ((C'.map (σ.symm : K' →+* K)) • W) := by
    have : WeierstrassCurve.IsIntegral R'
        (((C'.map (σ.symm : K' →+* K)) • W).map (σ : K →+* K')) := by
      rw [hmap]
      exact hC'
    have := isIntegral_map R' R σ.symm τ.symm hc'
      (((C'.map (σ.symm : K' →+* K)) • W).map (σ : K →+* K'))
    rwa [WeierstrassCurve.map_map, hid', WeierstrassCurve.map_id] at this
  have key := h2 _ hint
  rw [← hmap, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
  exact ((val_isEquiv_transfer R R' σ τ hc) _ _).mpr key

lemma reduction_map (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r))
    (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]
    [WeierstrassCurve.IsMinimal R' (W.map (σ : K →+* K'))] :
    (W.map (σ : K →+* K')).reduction R' =
      (W.reduction R).map
        (IsLocalRing.ResidueField.mapEquiv τ :
          IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField R') := by
  rw [WeierstrassCurve.reduction, WeierstrassCurve.reduction, integralModel_map R R' σ τ hc W,
    WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1

/-- The reduction data of a minimal model is transported by an isomorphism of pairs. -/
lemma reductionData_map (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r))
    (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]
    [WeierstrassCurve.IsMinimal R' (W.map (σ : K →+* K'))] :
    ((W.map (σ : K →+* K')).HasGoodReduction R' ↔ W.HasGoodReduction R) ∧
    ((W.map (σ : K →+* K')).HasMultiplicativeReduction R' ↔ W.HasMultiplicativeReduction R) ∧
    ((W.map (σ : K →+* K')).HasSplitMultiplicativeReduction R' ↔
      W.HasSplitMultiplicativeReduction R) ∧
    Nat.card ((W.map (σ : K →+* K')).reduction R').toAffine.Point =
      Nat.card (W.reduction R).toAffine.Point := by
  have hE := val_isEquiv_transfer R R' σ τ hc
  have e1 : ∀ x : K, (IsDiscreteValuationRing.maximalIdeal R').valuation K' (σ x) = 1 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K x = 1 :=
    fun x => Valuation.isEquiv_iff_val_eq_one.mp hE
  have e2 : ∀ x : K, (IsDiscreteValuationRing.maximalIdeal R').valuation K' (σ x) < 1 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K x < 1 :=
    fun x => Valuation.isEquiv_iff_val_lt_one.mp hE
  have hgood : (W.map (σ : K →+* K')).HasGoodReduction R' ↔ W.HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff,
      WeierstrassCurve.map_Δ]
    exact ⟨fun h => ⟨inferInstance, (e1 _).mp h.2⟩, fun h => ⟨inferInstance, (e1 _).mpr h.2⟩⟩
  have hmult : (W.map (σ : K →+* K')).HasMultiplicativeReduction R' ↔
      W.HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, WeierstrassCurve.map_Δ,
      WeierstrassCurve.map_c₄]
    exact ⟨fun h => ⟨inferInstance, (e2 _).mp h.2.1, (e1 _).mp h.2.2⟩,
      fun h => ⟨inferInstance, (e2 _).mpr h.2.1, (e1 _).mpr h.2.2⟩⟩
  refine ⟨hgood, hmult, ?_, ?_⟩
  · rw [hasSplit_iff_reduction, hasSplit_iff_reduction, hmult, reduction_map R R' σ τ hc W,
      splits_splitPoly_map_iff]
  · rw [reduction_map R R' σ τ hc W]
    exact card_point_map _ _

end Transfer

section Assembly

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (R' : Type*) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
variable {K' : Type*} [Field K'] [Algebra R' K'] [IsFractionRing R' K']
variable (σ : K ≃+* K') (τ : R ≃+* R')

lemma localPolynomial_map (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r))
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    (W.map (σ : K →+* K')).localPolynomial R' = W.localPolynomial R := by
  have hV : W.minimal R = (W.exists_isMinimal R).choose • W := rfl
  have hm : WeierstrassCurve.IsMinimal R' ((W.minimal R).map (σ : K →+* K')) :=
    isMinimal_map R R' σ τ hc (W.minimal R)
  have hVΔ : (W.minimal R).Δ ≠ 0 := by
    rw [hV, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hVσΔ : ((W.minimal R).map (σ : K →+* K')).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (σ : K →+* K').injective).mpr hVΔ
  have hrel : (W.map (σ : K →+* K')).minimal R' =
      (((W.map (σ : K →+* K')).exists_isMinimal R').choose *
        (((W.exists_isMinimal R).choose).map (σ : K →+* K'))⁻¹) •
          (W.minimal R).map (σ : K →+* K') := by
    rw [hV, ← WeierstrassCurve.map_variableChange, mul_smul, inv_smul_smul]
    rfl
  obtain ⟨g1, m1, s1, c1⟩ := reductionData_of_smul R' ((W.minimal R).map (σ : K →+* K'))
    ((W.map (σ : K →+* K')).minimal R') _ hrel hVσΔ
  obtain ⟨g2, m2, s2, c2⟩ := reductionData_map R R' σ τ hc (W.minimal R)
  have hq : Nat.card (IsLocalRing.ResidueField R') = Nat.card (IsLocalRing.ResidueField R) :=
    Nat.card_congr (IsLocalRing.ResidueField.mapEquiv τ).toEquiv.symm
  unfold WeierstrassCurve.localPolynomial
  by_cases hg : (W.minimal R).HasGoodReduction R
  · have hg' : ((W.map (σ : K →+* K')).minimal R').HasGoodReduction R' := g1.mpr (g2.mpr hg)
    rw [if_pos hg, if_pos hg', hq, c1 (g2.mpr hg), c2]
  · have hg' : ¬ ((W.map (σ : K →+* K')).minimal R').HasGoodReduction R' :=
      fun h => hg (g2.mp (g1.mp h))
    rw [if_neg hg, if_neg hg']
    by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
    · rw [if_pos hs, if_pos (s1.mpr (s2.mpr hs))]
    · rw [if_neg hs, if_neg (fun h => hs (s2.mp (s1.mp h)))]
      by_cases hmu : (W.minimal R).HasMultiplicativeReduction R
      · rw [if_pos hmu, if_pos (m1.mpr (m2.mpr hmu))]
      · rw [if_neg hmu, if_neg (fun h => hmu (m2.mp (m1.mp h)))]

lemma localEulerFactor_map (hc : ∀ r, algebraMap R' K' (τ r) = σ (algebraMap R K r))
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    (W.map (σ : K →+* K')).localEulerFactor R' = W.localEulerFactor R := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [localPolynomial_map R R' σ τ hc W hΔ,
    Nat.card_congr (IsLocalRing.ResidueField.mapEquiv τ).toEquiv.symm]

end Assembly

section Completion

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {K : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K]
variable {A' : Type*} [CommRing A'] [IsDedekindDomain A'] {K' : Type*} [Field K'] [Algebra A' K']
  [IsFractionRing A' K']

/-- One direction of the comparison of the valuations at corresponding primes. -/
lemma val_le_one_of_equiv (e : K ≃+* K') (eA : A ≃+* A')
    (hA : ∀ a, algebraMap A' K' (eA a) = e (algebraMap A K a))
    (p : HeightOneSpectrum A) (p' : HeightOneSpectrum A')
    (hp : ∀ a, eA a ∈ p'.asIdeal ↔ a ∈ p.asIdeal) {x : K}
    (hx : p.valuation K x ≤ 1) : p'.valuation K' (e x) ≤ 1 := by
  obtain ⟨n, d, h⟩ := exists_primeCompl_mul_eq_of_integer p x hx
  have h' : e x * algebraMap A' K' (eA d) = algebraMap A' K' (eA n) := by
    rw [hA, hA, ← map_mul, h]
  have hd : p'.valuation K' (algebraMap A' K' (eA d)) = 1 := by
    rw [valuation_eq_one_iff_notMem, hp]
    exact Ideal.mem_primeCompl_iff.mp d.2
  have h2 := congrArg (p'.valuation K') h'
  rw [map_mul, hd, mul_one] at h2
  rw [h2]
  exact valuation_le_one p' _

/-- The valuations at corresponding primes are equivalent. -/
lemma valuation_isEquiv_comap (e : K ≃+* K') (eA : A ≃+* A')
    (hA : ∀ a, algebraMap A' K' (eA a) = e (algebraMap A K a))
    (p : HeightOneSpectrum A) (p' : HeightOneSpectrum A')
    (hp : ∀ a, eA a ∈ p'.asIdeal ↔ a ∈ p.asIdeal) :
    (p.valuation K).IsEquiv ((p'.valuation K').comap (e : K →+* K')) := by
  refine Valuation.isEquiv_iff_val_le_one.mpr fun {x} =>
    ⟨fun hx => val_le_one_of_equiv e eA hA p p' hp hx, fun hx => ?_⟩
  have hA' : ∀ a', algebraMap A K (eA.symm a') = e.symm (algebraMap A' K' a') := by
    intro a'
    apply e.injective
    rw [← hA]
    simp
  have hp' : ∀ a', eA.symm a' ∈ p.asIdeal ↔ a' ∈ p'.asIdeal := by
    intro a'
    rw [← hp]
    simp
  have h3 := val_le_one_of_equiv e.symm eA.symm hA' p' p hp' (x := e x) hx
  simpa using h3

/-- A ring isomorphism compatible with two valuations is continuous for the valuation
topologies. -/
lemma continuous_withVal_congr {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {L L' : Type*} [Field L] [Field L'] (v₁ : Valuation L Γ₀) (v₂ : Valuation L' Γ₀)
    (g : L ≃+* L') (hg : ∀ x, v₂ (g x) = v₁ x) :
    Continuous (WithVal.congr v₁ v₂ g) := by
  have hval : ∀ x : WithVal v₁, (Valued.v : Valuation (WithVal v₂) Γ₀) (WithVal.congr v₁ v₂ g x) =
      (Valued.v : Valuation (WithVal v₁) Γ₀) x := fun x => hg x.ofVal
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨r, hr⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
    (.ofClass (Valued.v : Valuation (WithVal v₂) Γ₀)) γ.1
  have hr' : (Valued.v : Valuation (WithVal v₂) Γ₀).restrict r = γ.1 := hr
  have hpos : 0 < (Valued.v : Valuation (WithVal v₂) Γ₀) r := by
    rw [← Valuation.restrict_pos_iff, hr']
    exact zero_lt_iff.mpr (Units.ne_zero γ)
  have hsymm : (Valued.v : Valuation (WithVal v₁) Γ₀) ((WithVal.congr v₁ v₂ g).symm r) =
      (Valued.v : Valuation (WithVal v₂) Γ₀) r := by
    rw [← hval, RingEquiv.apply_symm_apply]
  refine ⟨Units.mk0 ((Valued.v : Valuation (WithVal v₁) Γ₀).restrict
    ((WithVal.congr v₁ v₂ g).symm r)) ?_, trivial, fun x hx => ?_⟩
  · rw [Ne, Valuation.restrict_eq_zero_iff, hsymm]
    exact hpos.ne'
  · have hx' : (Valued.v : Valuation (WithVal v₁) Γ₀).restrict x <
        (Valued.v : Valuation (WithVal v₁) Γ₀).restrict ((WithVal.congr v₁ v₂ g).symm r) := hx
    rw [Valuation.restrict_lt_iff, hsymm, ← hval] at hx'
    show (Valued.v : Valuation (WithVal v₂) Γ₀).restrict (WithVal.congr v₁ v₂ g x) < γ.1
    rw [← hr', Valuation.restrict_lt_iff]
    exact hx'

/-- The isomorphism of completions at corresponding primes. -/
lemma exists_completion_equiv (e : K ≃+* K') (eA : A ≃+* A')
    (hA : ∀ a, algebraMap A' K' (eA a) = e (algebraMap A K a))
    (p : HeightOneSpectrum A) (p' : HeightOneSpectrum A')
    (hp : ∀ a, eA a ∈ p'.asIdeal ↔ a ∈ p.asIdeal) :
    ∃ (σ : p.adicCompletion K ≃+* p'.adicCompletion K')
      (τ : p.adicCompletionIntegers K ≃+* p'.adicCompletionIntegers K'),
      (∀ r, algebraMap (p'.adicCompletionIntegers K') (p'.adicCompletion K') (τ r) =
        σ (algebraMap (p.adicCompletionIntegers K) (p.adicCompletion K) r)) ∧
      (∀ x : K, σ (algebraMap K (p.adicCompletion K) x) =
        algebraMap K' (p'.adicCompletion K') (e x)) := by
  have h := valuation_isEquiv_comap e eA hA p p' hp
  have c1 : Continuous (WithVal.congr (p.valuation K)
      ((p'.valuation K').comap (e : K →+* K')) (RingEquiv.refl K)) :=
    h.uniformContinuous_congr.continuous
  have c1' : Continuous (WithVal.congr ((p'.valuation K').comap (e : K →+* K'))
      (p.valuation K) (RingEquiv.refl K)) :=
    h.symm.uniformContinuous_congr.continuous
  have c2 : Continuous (WithVal.congr ((p'.valuation K').comap (e : K →+* K'))
      (p'.valuation K') e) :=
    continuous_withVal_congr _ _ e (fun x => rfl)
  have c2' : Continuous (WithVal.congr (p'.valuation K')
      ((p'.valuation K').comap (e : K →+* K')) e.symm) :=
    continuous_withVal_congr _ _ e.symm (fun y => by simp)
  have hf : Continuous (WithVal.congr (p.valuation K) (p'.valuation K') e) := c2.comp c1
  have hf' : Continuous (WithVal.congr (p.valuation K) (p'.valuation K') e).symm := c1'.comp c2'
  let S₀ := UniformSpace.Completion.mapRingEquiv
    (WithVal.congr (p.valuation K) (p'.valuation K') e) hf hf'
  let σ : p.adicCompletion K ≃+* p'.adicCompletion K' :=
    (adicCompletion.equiv K p).trans (S₀.trans (adicCompletion.equiv K' p').symm)
  have hσ : ∀ x : K, σ (algebraMap K (p.adicCompletion K) x) =
      algebraMap K' (p'.adicCompletion K') (e x) := by
    intro x
    apply adicCompletion.ext
    have e1 : (σ (algebraMap K (p.adicCompletion K) x)).toCompletion =
        S₀ ((algebraMap K (p.adicCompletion K) x).toCompletion) := rfl
    rw [e1, algebraMap_adicCompletion_toCompletion, algebraMap_adicCompletion_toCompletion]
    have e2 : algebraMap K (p.valuation K).Completion x =
        ((WithVal.toVal (p.valuation K) x : WithVal (p.valuation K)) :
          (p.valuation K).Completion) := rfl
    have e3 : algebraMap K' (p'.valuation K').Completion (e x) =
        ((WithVal.toVal (p'.valuation K') (e x) : WithVal (p'.valuation K')) :
          (p'.valuation K').Completion) := rfl
    rw [e2, e3]
    have e4 : S₀ ((WithVal.toVal (p.valuation K) x : WithVal (p.valuation K)) :
          (p.valuation K).Completion) =
        UniformSpace.Completion.mapRingHom
          (WithVal.congr (p.valuation K) (p'.valuation K') e).toRingHom hf
          ((WithVal.toVal (p.valuation K) x : WithVal (p.valuation K)) :
            (p.valuation K).Completion) := rfl
    rw [e4]
    exact UniformSpace.Completion.mapRingHom_coe
      (f := (WithVal.congr (p.valuation K) (p'.valuation K') e).toRingHom) hf
      (WithVal.toVal (p.valuation K) x)
  have hσc : Continuous σ := by
    have hfun : (σ : p.adicCompletion K → p'.adicCompletion K') =
        (adicCompletion.ofCompletion ∘
          UniformSpace.Completion.map (WithVal.congr (p.valuation K) (p'.valuation K') e)) ∘
            adicCompletion.toCompletion := rfl
    rw [hfun]
    exact ((adicCompletion.continuous_ofCompletion K' p').comp
      UniformSpace.Completion.continuous_map).comp (adicCompletion.continuous_toCompletion K p)
  have hval : ∀ y : p.adicCompletion K, Valued.v (σ y) ≤ 1 ↔ Valued.v y ≤ 1 := by
    intro y
    have hA1 : IsClopen {y : p.adicCompletion K | Valued.v y ≤ 1} :=
      Valued.isClopen_valuationSubring (p.adicCompletion K)
    have hB1 : IsClopen {y : p.adicCompletion K | Valued.v (σ y) ≤ 1} :=
      (Valued.isClopen_valuationSubring (p'.adicCompletion K')).preimage hσc
    refine (denseRange_algebraMap K p).induction_on y ?_ ?_
    · have hset : {y : p.adicCompletion K | Valued.v (σ y) ≤ 1 ↔ Valued.v y ≤ 1} =
          ({y | Valued.v (σ y) ≤ 1} ∩ {y | Valued.v y ≤ 1}) ∪
            ({y | Valued.v (σ y) ≤ 1}ᶜ ∩ {y | Valued.v y ≤ 1}ᶜ) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        tauto
      rw [hset]
      exact ((hB1.inter hA1).union (hB1.compl.inter hA1.compl)).isClosed
    · intro x
      rw [hσ]
      have v1 : Valued.v (algebraMap K (p.adicCompletion K) x) = p.valuation K x :=
        valuedAdicCompletion_eq_valuation' p x
      have v2 : Valued.v (algebraMap K' (p'.adicCompletion K') (e x)) = p'.valuation K' (e x) :=
        valuedAdicCompletion_eq_valuation' p' (e x)
      rw [v1, v2]
      exact (Valuation.isEquiv_iff_val_le_one.mp h).symm
  refine ⟨σ,
    { toFun := fun a => ⟨σ a.1, (hval a.1).mpr a.2⟩
      invFun := fun b => ⟨σ.symm b.1, (hval (σ.symm b.1)).mp (by
        rw [RingEquiv.apply_symm_apply]
        exact b.2)⟩
      left_inv := fun a => Subtype.ext (σ.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (σ.apply_symm_apply b.1)
      map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1) },
    fun r => rfl, hσ⟩

end Completion

section NumberFieldLevel

open NumberField

lemma comap_ne_bot_of_equiv {A A' : Type*} [CommRing A] [CommRing A'] (g : A' ≃+* A)
    (I : Ideal A) (hI : I ≠ ⊥) : I.comap (g : A' →+* A) ≠ ⊥ := by
  intro h
  apply hI
  rw [eq_bot_iff]
  intro x hx
  have hmem : g.symm x ∈ I.comap (g : A' →+* A) := by
    rw [Ideal.mem_comap]
    simpa using hx
  rw [h, Ideal.mem_bot] at hmem
  have h2 := congrArg g hmem
  simpa using h2

variable {K : Type*} [Field K] [NumberField K] {K' : Type*} [Field K'] [NumberField K']

/-- The primes of two isomorphic number fields correspond, with equal local Euler factors. -/
lemma exists_primes_equiv (e : K ≃+* K') (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    ∃ φ : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K'), ∀ p,
      ((W.map (e : K →+* K')).baseChange ((φ p).adicCompletion K')).localEulerFactor
          ((φ p).adicCompletionIntegers K') =
        (W.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) := by
  have hA : ∀ a : 𝓞 K, algebraMap (𝓞 K') K' (RingOfIntegers.mapRingEquiv e a) =
      e (algebraMap (𝓞 K) K a) := fun a => RingOfIntegers.mapRingEquiv_apply e a
  let φ : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K') :=
    { toFun := fun p =>
        ⟨p.asIdeal.comap ((RingOfIntegers.mapRingEquiv e).symm : 𝓞 K' →+* 𝓞 K),
          by have := p.isPrime; infer_instance, comap_ne_bot_of_equiv _ _ p.ne_bot⟩
      invFun := fun p' =>
        ⟨p'.asIdeal.comap ((RingOfIntegers.mapRingEquiv e) : 𝓞 K →+* 𝓞 K'),
          by have := p'.isPrime; infer_instance, comap_ne_bot_of_equiv _ _ p'.ne_bot⟩
      left_inv := fun p => by
        apply HeightOneSpectrum.ext
        ext x
        show (RingOfIntegers.mapRingEquiv e).symm (RingOfIntegers.mapRingEquiv e x) ∈ p.asIdeal ↔
          x ∈ p.asIdeal
        rw [RingEquiv.symm_apply_apply]
      right_inv := fun p' => by
        apply HeightOneSpectrum.ext
        ext x
        show RingOfIntegers.mapRingEquiv e ((RingOfIntegers.mapRingEquiv e).symm x) ∈ p'.asIdeal ↔
          x ∈ p'.asIdeal
        rw [RingEquiv.apply_symm_apply] }
  refine ⟨φ, fun p => ?_⟩
  have hp : ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv e a ∈ (φ p).asIdeal ↔ a ∈ p.asIdeal := by
    intro a
    show RingOfIntegers.mapRingEquiv e a ∈
      p.asIdeal.comap ((RingOfIntegers.mapRingEquiv e).symm : 𝓞 K' →+* 𝓞 K) ↔ _
    rw [Ideal.mem_comap]
    simp
  obtain ⟨σ, τ, hc, hσ⟩ :=
    exists_completion_equiv e (RingOfIntegers.mapRingEquiv e) hA p (φ p) hp
  have hΔ' : (W.baseChange (p.adicCompletion K)).Δ ≠ 0 := by
    show (W.map (algebraMap K (p.adicCompletion K))).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K (p.adicCompletion K)).injective).mpr hΔ
  rw [← localEulerFactor_map (p.adicCompletionIntegers K) ((φ p).adicCompletionIntegers K') σ τ hc
    (W.baseChange (p.adicCompletion K)) hΔ']
  congr 1
  show (W.map (e : K →+* K')).map (algebraMap K' ((φ p).adicCompletion K')) =
    (W.map (algebraMap K (p.adicCompletion K))).map (σ : _ →+* _)
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  refine RingHom.ext fun x => ?_
  exact (hσ x).symm

/-- **Transport lemma.** The L-function of a Weierstrass curve with nonzero discriminant is
invariant under an isomorphism of number fields. -/
lemma LFunction_map (e : K ≃+* K') (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    (W.map (e : K →+* K')).LFunction = W.LFunction := by
  obtain ⟨φ, hφ⟩ := exists_primes_equiv e W hΔ
  unfold WeierstrassCurve.LFunction ArithmeticFunction.eulerProduct
  letI : TopologicalSpace (ArithmeticFunction ℤ) :=
    ArithmeticFunction.uniformSpace.toTopologicalSpace
  exact (Equiv.tprod_eq φ _).symm.trans (tprod_congr hφ)

end NumberFieldLevel

section Main

open scoped Topology

theorem main : H1 → H2 → type_of% @HasseWeil.exists_hasAnalyticContinuation := by
  intro h1 h2 K _ _ E _
  have : Small.{0} K := Small.mk' (Module.finBasis ℚ K).equivFun.toEquiv
  have : NumberField (Shrink.{0} K) := NumberField.of_ringEquiv _ _ (Shrink.ringEquiv K).symm
  have hL : (E.map ((Shrink.ringEquiv K).symm : K →+* Shrink.{0} K)).LSeries = E.LSeries := by
    funext s
    show LSeries _ s = LSeries _ s
    rw [LFunction_map (Shrink.ringEquiv K).symm E E.isUnit_Δ.ne_zero]
  have a := h1 (Shrink.{0} K) (E.map ((Shrink.ringEquiv K).symm : K →+* Shrink.{0} K))
  obtain ⟨L, hLa, hLe⟩ :=
    h2 (Shrink.{0} K) (E.map ((Shrink.ringEquiv K).symm : K →+* Shrink.{0} K))
  rw [hL] at a hLe
  refine ⟨L, hLa, fun s hs => ?_⟩
  have hLn : AnalyticOnNhd ℂ L {z | (3 / 2 : ℝ) < z.re} := fun z _ => hLa z
  have hnear : L =ᶠ[𝓝 (3 : ℂ)] E.LSeries := by
    have hmem : (3 : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} := by norm_num
    exact ((isOpen_lt continuous_const Complex.continuous_re).eventually_mem hmem).mono
      fun z hz => hLe z hz
  exact hLn.eqOn_of_preconnected_of_eventuallyEq a
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 : ℂ) ∈ {z : ℂ | (3 / 2 : ℝ) < z.re} by norm_num) hnear hs

end Main

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1
