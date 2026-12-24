import OMAStatements.S_mo_349688

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace OMA.S_mo_349688

universe u

private theorem AlgConnection.ext {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {c₁ c₂ : AlgConnection R S} (h : ∀ X Y a, c₁.cov X Y a = c₂.cov X Y a) : c₁ = c₂ := by
  rcases c₁ with ⟨cov₁, _, _, _, _⟩
  rcases c₂ with ⟨cov₂, _, _, _, _⟩
  obtain rfl : cov₁ = cov₂ := funext fun X => funext fun Y => Derivation.ext (h X Y)
  rfl

private theorem RelativeDerivation.ext {X B : Scheme.{u}} {f : X ⟶ B} {U : X.Opens}
    {D₁ D₂ : RelativeDerivation f U}
    (h : ∀ W hWU a, D₁.val W hWU a = D₂.val W hWU a) : D₁ = D₂ := by
  rcases D₁ with ⟨v₁, _, _, _⟩
  rcases D₂ with ⟨v₂, _, _, _⟩
  obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (h W hWU)
  rfl

private theorem SheafLinearFunctional.ext {X B : Scheme.{u}} {f : X ⟶ B} {U : X.Opens}
    {α₁ α₂ : SheafLinearFunctional f U}
    (h : ∀ W hWU Z, α₁.app W hWU Z = α₂.app W hWU Z) : α₁ = α₂ := by
  rcases α₁ with ⟨a₁, _⟩
  rcases α₂ with ⟨a₂, _⟩
  obtain rfl : a₁ = a₂ := funext fun W => funext fun hWU => LinearMap.ext (h W hWU)
  rfl

private theorem SchemeConnection.ext {X B : Scheme.{u}} {f : X ⟶ B}
    {c₁ c₂ : SchemeConnection f}
    (h : ∀ U D E W hWU a, (c₁.cov U D E).val W hWU a = (c₂.cov U D E).val W hWU a) :
    c₁ = c₂ := by
  rcases c₁ with ⟨cov₁, _, _, _, _, _⟩
  rcases c₂ with ⟨cov₂, _, _, _, _, _⟩
  obtain rfl : cov₁ = cov₂ := funext fun U => funext fun D => funext fun E =>
    RelativeDerivation.ext (h U D E)
  rfl

section AlgebraicHelpers

private theorem alg_finite_derivation (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] [IsNoetherianRing S] :
    Module.Finite S (Derivation R S S) := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType R S›.out
  let eval : Derivation R S S →ₗ[S] (s → S) :=
    { toFun := fun D x => D x.1
      map_add' := fun D₁ D₂ => by ext x; simp
      map_smul' := fun r D => by ext x; simp }
  have hinj : Function.Injective eval := by
    intro D₁ D₂ h
    apply Derivation.ext
    intro a
    have ha : a ∈ Algebra.adjoin R (s : Set S) := hs.symm ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      exact congrFun h ⟨x, hx⟩
    | algebraMap r =>
      simp
    | add x y _ _ hx hy =>
      simp [map_add, hx, hy]
    | mul x y _ _ hx hy =>
      simp [Derivation.leibniz, hx, hy]
  have : IsNoetherian S (s → S) := isNoetherian_pi
  have : Module.Finite S (LinearMap.range eval) := inferInstance
  exact Module.Finite.equiv (LinearEquiv.ofInjective eval hinj).symm

private lemma deriv_lie_smul_right {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (X Z : Derivation R S S) (f : S) :
    ⁅X, f • Z⁆ = X f • Z + f • ⁅X, Z⁆ := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.add_apply, Derivation.smul_apply,
    smul_eq_mul, Derivation.leibniz]
  ring

private lemma deriv_lie_smul_left {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (X Y : Derivation R S S) (f : S) :
    ⁅f • X, Y⁆ = -(Y f • X) + f • ⁅X, Y⁆ := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.add_apply, Derivation.neg_apply,
    Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

private lemma half_cancel_add {S : Type u} [CommRing S] (half : S)
    (h2 : half * (2 : S) = 1) (a b c : S) :
    half * (2 * a + c * b) = a + c * (half * b) := by
  calc
    half * (2 * a + c * b) = (half * 2) * a + c * (half * b) := by ring
    _ = a + c * (half * b) := by rw [h2, one_mul]

private lemma half_cancel_one {S : Type u} [CommRing S] (half : S)
    (h2 : half * (2 : S) = 1) (a : S) :
    half * (2 * a) = a := by
  calc
    half * (2 * a) = (half * 2) * a := by ring
    _ = a := by rw [h2, one_mul]

private noncomputable def algKoszulForm {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (g : AlgMetric R S) (half : S) (X Y : Derivation R S S) :
    Derivation R S S →ₗ[S] S where
  toFun Z := half * (X (g.toBilin Y Z) + Y (g.toBilin Z X) - Z (g.toBilin X Y) +
    g.toBilin ⁅X, Y⁆ Z - g.toBilin ⁅X, Z⁆ Y - g.toBilin ⁅Y, Z⁆ X)
  map_add' Z₁ Z₂ := by
    simp only [map_add, Derivation.add_apply, LinearMap.add_apply, lie_add]
    ring
  map_smul' f Z := by
    simp only [map_smul, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
      deriv_lie_smul_right, map_add, LinearMap.add_apply, LinearMap.smul_apply, RingHom.id_apply]
    rw [g.symm Y Z, g.symm Z X]
    ring

private theorem alg_levi_civita (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (h2 : IsUnit (2 : S)) (g : AlgMetric R S) (hg : g.IsNonDegenerate) :
    ∃! conn : AlgConnection R S, AlgIsTorsionFree conn ∧ AlgIsMetricCompatible conn g := by
  let half : S := ↑h2.unit⁻¹
  have half_2 : half * (2 : S) = 1 := by
    simp [half]
  let e : Derivation R S S ≃ₗ[S] (Derivation R S S →ₗ[S] S) := LinearEquiv.ofBijective g.toBilin hg
  let cov : Derivation R S S → Derivation R S S → Derivation R S S :=
    fun X Y => e.symm (algKoszulForm g half X Y)
  have hcov_spec : ∀ X Y Z, g.toBilin (cov X Y) Z = algKoszulForm g half X Y Z := by
    intro X Y Z
    exact congrArg (fun φ : Derivation R S S →ₗ[S] S => φ Z) (e.apply_symm_apply _)
  let conn : AlgConnection R S :=
    { cov := cov
      add_left := fun X₁ X₂ Y => e.injective <| LinearMap.ext fun Z => by
        change g.toBilin (cov (X₁ + X₂) Y) Z = g.toBilin (cov X₁ Y + cov X₂ Y) Z
        simp only [map_add, LinearMap.add_apply, hcov_spec, algKoszulForm, LinearMap.coe_mk,
          AddHom.coe_mk, Derivation.add_apply, add_lie]
        ring
      smul_left := fun f X Y => e.injective <| LinearMap.ext fun Z => by
        change g.toBilin (cov (f • X) Y) Z = g.toBilin (f • cov X Y) Z
        simp only [map_smul, LinearMap.smul_apply, hcov_spec, algKoszulForm, LinearMap.coe_mk,
          AddHom.coe_mk, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
          deriv_lie_smul_left, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
        rw [g.symm X Z, g.symm Z X]
        ring
      add_right := fun X Y₁ Y₂ => e.injective <| LinearMap.ext fun Z => by
        change g.toBilin (cov X (Y₁ + Y₂)) Z = g.toBilin (cov X Y₁ + cov X Y₂) Z
        simp only [map_add, LinearMap.add_apply, hcov_spec, algKoszulForm, LinearMap.coe_mk,
          AddHom.coe_mk, Derivation.add_apply, lie_add, add_lie]
        ring
      leibniz_right := fun X f Y => e.injective <| LinearMap.ext fun Z => by
        change g.toBilin (cov X (f • Y)) Z = g.toBilin (X f • Y + f • cov X Y) Z
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcov_spec,
          algKoszulForm, LinearMap.coe_mk, AddHom.coe_mk, Derivation.smul_apply, smul_eq_mul,
          Derivation.leibniz, deriv_lie_smul_right, deriv_lie_smul_left, map_neg,
          LinearMap.neg_apply]
        calc
          half * (f * X (g.toBilin Y Z) + g.toBilin Y Z * X f + f * Y (g.toBilin Z X) -
              (f * Z (g.toBilin X Y) + g.toBilin X Y * Z f) +
              (X f * g.toBilin Y Z + f * g.toBilin ⁅X, Y⁆ Z) - f * g.toBilin ⁅X, Z⁆ Y -
              (-(Z f * g.toBilin Y X) + f * g.toBilin ⁅Y, Z⁆ X))
            = half * (2 * (X f * g.toBilin Y Z) + f * (X (g.toBilin Y Z) + Y (g.toBilin Z X) -
                Z (g.toBilin X Y) + g.toBilin ⁅X, Y⁆ Z - g.toBilin ⁅X, Z⁆ Y -
                g.toBilin ⁅Y, Z⁆ X)) := by
              rw [g.symm Y X, g.symm X Y]
              ring
          _ = X f * g.toBilin Y Z + f * (half * (X (g.toBilin Y Z) + Y (g.toBilin Z X) -
                Z (g.toBilin X Y) + g.toBilin ⁅X, Y⁆ Z - g.toBilin ⁅X, Z⁆ Y -
                g.toBilin ⁅Y, Z⁆ X)) := half_cancel_add half half_2 _ _ _ }
  refine ⟨conn, ⟨?_, ?_⟩, ?_⟩
  · intro X Y
    apply e.injective
    apply LinearMap.ext
    intro Z
    change g.toBilin (cov X Y - cov Y X) Z = g.toBilin ⁅X, Y⁆ Z
    simp only [map_sub, LinearMap.sub_apply, hcov_spec, algKoszulForm, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hskew : ⁅Y, X⁆ = -⁅X, Y⁆ := by rw [← lie_skew X Y, neg_neg]
    rw [hskew, map_neg, LinearMap.neg_apply]
    calc
      half * (X (g.toBilin Y Z) + Y (g.toBilin Z X) - Z (g.toBilin X Y) +
          g.toBilin ⁅X, Y⁆ Z - g.toBilin ⁅X, Z⁆ Y - g.toBilin ⁅Y, Z⁆ X) -
        half * (Y (g.toBilin X Z) + X (g.toBilin Z Y) - Z (g.toBilin Y X) +
          -g.toBilin ⁅X, Y⁆ Z - g.toBilin ⁅Y, Z⁆ X - g.toBilin ⁅X, Z⁆ Y)
        = half * (2 * g.toBilin ⁅X, Y⁆ Z) := by
          rw [g.symm X Z, g.symm Z X, g.symm Z Y, g.symm Y X]
          ring
      _ = g.toBilin ⁅X, Y⁆ Z := half_cancel_one half half_2 _
  · intro X Y Z
    change X (g.toBilin Y Z) = g.toBilin (cov X Y) Z + g.toBilin Y (cov X Z)
    rw [hcov_spec, g.symm Y (cov X Z), hcov_spec]
    simp only [algKoszulForm, LinearMap.coe_mk, AddHom.coe_mk]
    have hskew : ⁅Z, Y⁆ = -⁅Y, Z⁆ := by rw [← lie_skew Y Z, neg_neg]
    rw [hskew, map_neg, LinearMap.neg_apply]
    calc
      X (g.toBilin Y Z) = half * (2 * X (g.toBilin Y Z)) := (half_cancel_one half half_2 _).symm
      _ = half * (X (g.toBilin Y Z) + Y (g.toBilin Z X) - Z (g.toBilin X Y) +
            g.toBilin ⁅X, Y⁆ Z - g.toBilin ⁅X, Z⁆ Y - g.toBilin ⁅Y, Z⁆ X) +
          half * (X (g.toBilin Z Y) + Z (g.toBilin Y X) - Y (g.toBilin X Z) +
            g.toBilin ⁅X, Z⁆ Y - g.toBilin ⁅X, Y⁆ Z - -g.toBilin ⁅Y, Z⁆ X) := by
          rw [g.symm Z Y, g.symm Y X, g.symm Z X]
          ring
  · rintro conn' ⟨htf, hmc⟩
    refine AlgConnection.ext fun X Y a => ?_
    have hcov_eq : conn'.cov X Y = cov X Y := by
      apply e.injective
      apply LinearMap.ext
      intro Z
      change g.toBilin (conn'.cov X Y) Z = g.toBilin (cov X Y) Z
      rw [hcov_spec]
      have h1 := hmc X Y Z
      have h2' := hmc Y Z X
      have h3 := hmc Z X Y
      have ht1 : conn'.cov Y X = conn'.cov X Y - ⁅X, Y⁆ := by
        rw [← htf X Y]; abel
      have ht2 : conn'.cov Z X = conn'.cov X Z - ⁅X, Z⁆ := by
        rw [← htf X Z]; abel
      have ht3 : conn'.cov Z Y = conn'.cov Y Z - ⁅Y, Z⁆ := by
        rw [← htf Y Z]; abel
      have h2g :
          X (g.toBilin Y Z) + Y (g.toBilin Z X) - Z (g.toBilin X Y) +
            g.toBilin ⁅X, Y⁆ Z - g.toBilin ⁅X, Z⁆ Y - g.toBilin ⁅Y, Z⁆ X =
          2 * g.toBilin (conn'.cov X Y) Z := by
        rw [h1, h2', h3, ht1, ht2, ht3]
        simp only [map_sub, LinearMap.sub_apply]
        rw [g.symm Y (conn'.cov X Z), g.symm Z (conn'.cov X Y), g.symm X (conn'.cov Y Z),
          g.symm (conn'.cov X Z) Y, g.symm (conn'.cov Y Z) X,
          g.symm Z ⁅X, Y⁆, g.symm X ⁅Y, Z⁆]
        ring
      change g.toBilin (conn'.cov X Y) Z =
        half * (X (g.toBilin Y Z) + Y (g.toBilin Z X) - Z (g.toBilin X Y) +
          g.toBilin ⁅X, Y⁆ Z - g.toBilin ⁅X, Z⁆ Y - g.toBilin ⁅Y, Z⁆ X)
      rw [h2g, half_cancel_one half half_2]
    rw [hcov_eq]

private lemma mvPoly2_deriv_ext {k : Type*} [CommRing k]
    {D₁ D₂ : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)}
    (h0 : D₁ (MvPolynomial.X 0) = D₂ (MvPolynomial.X 0))
    (h1 : D₁ (MvPolynomial.X 1) = D₂ (MvPolynomial.X 1)) : D₁ = D₂ := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma mvPoly2_deriv_decomp {k : Type*} [CommRing k]
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    D = D (MvPolynomial.X 0) • MvPolynomial.mkDerivation k (fun j : Fin 2 => if (0 : Fin 2) = j then 1 else 0) +
        D (MvPolynomial.X 1) • MvPolynomial.mkDerivation k (fun j : Fin 2 => if (1 : Fin 2) = j then 1 else 0) := by
  apply mvPoly2_deriv_ext <;> simp [MvPolynomial.mkDerivation_X]

private abbrev MvPoly2Q := MvPolynomial (Fin 2) ℚ

private theorem curved_poly_example :
    curvedPolyMetric.IsNonDegenerate ∧
      ∃ conn : AlgConnection ℚ MvPoly2Q,
        AlgIsTorsionFree conn ∧ AlgIsMetricCompatible conn curvedPolyMetric ∧
        conn.cov (polyDeriv 1) (polyDeriv 1) ≠ 0 := by
  let x : MvPoly2Q := MvPolynomial.X 0
  let y : MvPoly2Q := MvPolynomial.X 1
  have hdx0 : polyDeriv 0 x = 1 := by simp [polyDeriv, MvPolynomial.mkDerivation_X, x]
  have hdx1 : polyDeriv 0 y = 0 := by simp [polyDeriv, MvPolynomial.mkDerivation_X, y]
  have hdy0 : polyDeriv 1 x = 0 := by simp [polyDeriv, MvPolynomial.mkDerivation_X, x]
  have hdy1 : polyDeriv 1 y = 1 := by simp [polyDeriv, MvPolynomial.mkDerivation_X, y]
  have hnondeg : curvedPolyMetric.IsNonDegenerate := by
    constructor
    · intro X₁ X₂ h
      have h0 := congrArg (fun φ : Derivation ℚ MvPoly2Q MvPoly2Q →ₗ[MvPoly2Q] MvPoly2Q => φ (polyDeriv 0)) h
      have h1 := congrArg (fun φ : Derivation ℚ MvPoly2Q MvPoly2Q →ₗ[MvPoly2Q] MvPoly2Q => φ (polyDeriv 1)) h
      simp only [curvedPolyMetric, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1
      change X₁ x * polyDeriv 0 x + x * (X₁ x * polyDeriv 0 y + X₁ y * polyDeriv 0 x) +
          (1 + x ^ 2) * (X₁ y * polyDeriv 0 y) =
        X₂ x * polyDeriv 0 x + x * (X₂ x * polyDeriv 0 y + X₂ y * polyDeriv 0 x) +
          (1 + x ^ 2) * (X₂ y * polyDeriv 0 y) at h0
      change X₁ x * polyDeriv 1 x + x * (X₁ x * polyDeriv 1 y + X₁ y * polyDeriv 1 x) +
          (1 + x ^ 2) * (X₁ y * polyDeriv 1 y) =
        X₂ x * polyDeriv 1 x + x * (X₂ x * polyDeriv 1 y + X₂ y * polyDeriv 1 x) +
          (1 + x ^ 2) * (X₂ y * polyDeriv 1 y) at h1
      rw [hdx0, hdx1] at h0
      rw [hdy0, hdy1] at h1
      have hx : X₁ x = X₂ x := by linear_combination (1 + x ^ 2) * h0 - x * h1
      have hy : X₁ y = X₂ y := by linear_combination -x * h0 + h1
      exact mvPoly2_deriv_ext hx hy
    · intro φ
      let α := φ (polyDeriv 0)
      let β := φ (polyDeriv 1)
      let X : Derivation ℚ MvPoly2Q MvPoly2Q :=
        MvPolynomial.mkDerivation ℚ (fun i : Fin 2 => if i = 0 then (1 + x ^ 2) * α - x * β else -x * α + β)
      have hXx : X x = (1 + x ^ 2) * α - x * β := by simp [X, x]
      have hXy : X y = -x * α + β := by simp [X, y]
      refine ⟨X, LinearMap.ext fun Z => ?_⟩
      have hZ := mvPoly2_deriv_decomp Z
      change curvedPolyMetric.toBilin X Z = φ Z
      conv_lhs => rw [hZ]
      conv_rhs => rw [hZ]
      simp only [map_add, map_smul, smul_eq_mul, curvedPolyMetric, LinearMap.coe_mk, AddHom.coe_mk]
      change Z x * (X x * polyDeriv 0 x + x * (X x * polyDeriv 0 y + X y * polyDeriv 0 x) +
          (1 + x ^ 2) * (X y * polyDeriv 0 y)) +
        Z y * (X x * polyDeriv 1 x + x * (X x * polyDeriv 1 y + X y * polyDeriv 1 x) +
          (1 + x ^ 2) * (X y * polyDeriv 1 y)) = Z x * α + Z y * β
      rw [hdx0, hdx1, hdy0, hdy1, hXx, hXy]
      ring
  have h2S : IsUnit (2 : MvPoly2Q) := by
    have h := (by norm_num : IsUnit (2 : ℚ)).map (MvPolynomial.C : ℚ →+* MvPoly2Q)
    simpa [map_ofNat] using h
  obtain ⟨conn, ⟨htf, hmc⟩, _⟩ := alg_levi_civita ℚ MvPoly2Q h2S curvedPolyMetric hnondeg
  refine ⟨hnondeg, conn, htf, hmc, ?_⟩
  intro hzero
  have hm1 := hmc (polyDeriv 1) (polyDeriv 1) (polyDeriv 0)
  have hm2 := hmc (polyDeriv 0) (polyDeriv 1) (polyDeriv 1)
  have ht10 := htf (polyDeriv 1) (polyDeriv 0)
  have hbr : ⁅polyDeriv 1, polyDeriv 0⁆ = 0 := by
    apply mvPoly2_deriv_ext
    · change polyDeriv 1 (polyDeriv 0 x) - polyDeriv 0 (polyDeriv 1 x) = 0
      rw [hdx0, hdy0, Derivation.map_one_eq_zero, map_zero, sub_self]
    · change polyDeriv 1 (polyDeriv 0 y) - polyDeriv 0 (polyDeriv 1 y) = 0
      rw [hdx1, hdy1, map_zero, Derivation.map_one_eq_zero, sub_self]
  rw [hbr, sub_eq_zero] at ht10
  have h10_val : curvedPolyMetric.toBilin (polyDeriv 1) (polyDeriv 0) = x := by
    change polyDeriv 1 x * polyDeriv 0 x + x * (polyDeriv 1 x * polyDeriv 0 y + polyDeriv 1 y * polyDeriv 0 x) +
      (1 + x ^ 2) * (polyDeriv 1 y * polyDeriv 0 y) = x
    rw [hdx0, hdx1, hdy0, hdy1]
    ring
  have h11_val : curvedPolyMetric.toBilin (polyDeriv 1) (polyDeriv 1) = 1 + x ^ 2 := by
    change polyDeriv 1 x * polyDeriv 1 x + x * (polyDeriv 1 x * polyDeriv 1 y + polyDeriv 1 y * polyDeriv 1 x) +
      (1 + x ^ 2) * (polyDeriv 1 y * polyDeriv 1 y) = 1 + x ^ 2
    rw [hdy0, hdy1]
    ring
  rw [h10_val, hzero, map_zero, LinearMap.zero_apply, zero_add, hdy0] at hm1
  have h01 : curvedPolyMetric.toBilin (polyDeriv 1) (conn.cov (polyDeriv 1) (polyDeriv 0)) = 0 :=
    hm1.symm
  rw [ht10] at h01
  have h01' : curvedPolyMetric.toBilin (conn.cov (polyDeriv 0) (polyDeriv 1)) (polyDeriv 1) = 0 := by
    rw [curvedPolyMetric.symm]
    exact h01
  have hdxx : polyDeriv 0 (1 + x ^ 2) = 2 * x := by
    rw [map_add, Derivation.map_one_eq_zero, zero_add, sq x, Derivation.leibniz, hdx0]
    ring
  rw [h11_val, hdxx, h01, h01', add_zero] at hm2
  have hx_eval := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))) hm2
  simp [x] at hx_eval

private abbrev DualQ := TrivSqZeroExt ℚ ℚ

private theorem syzygy_obstruction_example :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℚ S),
      Algebra.FiniteType ℚ S ∧ IsNoetherianRing S ∧
      ∃ D : Derivation ℚ S S,
        Submodule.span S ({D} : Set (Derivation ℚ S S)) = ⊤ ∧
        ¬ ∃ g : AlgMetric ℚ S, g.toBilin D D = 1 := by
  let ε : DualQ := ⟨0, 1⟩
  have hdecomp : ∀ z : DualQ, z = z.fst • (1 : DualQ) + z.snd • ε := by
    intro z
    apply TrivSqZeroExt.ext
    · change z.fst = z.fst * 1 + z.snd * 0
      ring
    · change z.snd = z.fst * 0 + z.snd * 1
      ring
  have hFT : Algebra.FiniteType ℚ DualQ := by
    refine ⟨⟨{ε}, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    rw [hdecomp z]
    refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) z.fst)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self ε))) z.snd)
  have hFin : Module.Finite ℚ DualQ := by
    let e : DualQ ≃ₗ[ℚ] (ℚ × ℚ) :=
      { toFun := fun z => (z.fst, z.snd)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun z => by cases z; rfl
        right_inv := fun p => by cases p; rfl
        map_add' := fun a b => rfl
        map_smul' := fun r a => rfl }
    exact Module.Finite.equiv e.symm
  have hNoeth : IsNoetherianRing DualQ := by
    have : Module.Finite ℚ DualQ := hFin
    have : IsNoetherian ℚ DualQ := inferInstance
    exact isNoetherianRing_iff.mpr (isNoetherian_of_tower ℚ inferInstance)
  let f₀ : DualQ → DualQ := fun z => ⟨0, z.snd⟩
  have hf0_fst : ∀ x : DualQ, (f₀ x).fst = 0 := fun _ => rfl
  have hf0_snd : ∀ x : DualQ, (f₀ x).snd = x.snd := fun _ => rfl
  let D₀ : Derivation ℚ DualQ DualQ :=
    { toFun := f₀
      map_add' := fun _ _ => by
        apply TrivSqZeroExt.ext
        · change (0 : ℚ) = 0 + 0
          ring
        · rfl
      map_smul' := fun r _ => by
        apply TrivSqZeroExt.ext
        · change (0 : ℚ) = r * 0
          ring
        · rfl
      map_one_eq_zero' := rfl
      leibniz' := fun a b => by
        change f₀ (a * b) = a • f₀ b + b • f₀ a
        rw [smul_eq_mul, smul_eq_mul]
        apply TrivSqZeroExt.ext
        · simp [hf0_fst]
        · simp [hf0_fst, hf0_snd]; ring }
  have hD0_fst : ∀ x : DualQ, (D₀ x).fst = 0 := fun _ => rfl
  have hD0_snd : ∀ x : DualQ, (D₀ x).snd = x.snd := fun _ => rfl
  have hε_fst : ε.fst = 0 := rfl
  have hε_snd : ε.snd = 1 := rfl
  refine ⟨DualQ, inferInstance, inferInstance, hFT, hNoeth, D₀, ?_, ?_⟩
  · rw [eq_top_iff]
    intro D _
    have hε2 : ε * ε = 0 := by apply TrivSqZeroExt.ext <;> simp [hε_fst, hε_snd]
    have hDε : D ε * ε + ε * D ε = 0 := by
      have := congrArg D hε2
      simpa [Derivation.leibniz, mul_comm] using this
    have hfst : (D ε).fst = 0 := by
      have hsnd := congrArg TrivSqZeroExt.snd hDε
      simp [hε_fst, hε_snd] at hsnd
      linarith
    have hDε_eq : D ε = (D ε).snd • ε := by
      apply TrivSqZeroExt.ext
      · rw [hfst]
        change (0 : ℚ) = (D ε).snd * 0
        ring
      · change (D ε).snd = (D ε).snd * 1
        ring
    have hD_eq : D = (algebraMap ℚ DualQ (D ε).snd) • D₀ := by
      apply Derivation.ext
      intro z
      have hD0ε : D₀ ε = ε := rfl
      have hsmul : ∀ (D' : Derivation ℚ DualQ DualQ) (r : ℚ) (x : DualQ),
          D' (r • x) = r • D' x := fun D' r x => D'.map_smul' r x
      calc D z = D (z.fst • (1 : DualQ) + z.snd • ε) := by rw [← hdecomp z]
      _ = z.fst • D 1 + z.snd • D ε := by rw [map_add, hsmul, hsmul]
      _ = z.snd • D ε := by rw [Derivation.map_one_eq_zero, smul_zero, zero_add]
      _ = z.snd • ((D ε).snd • ε) := by nth_rw 1 [hDε_eq]
      _ = (D ε).snd • (z.snd • ε) := smul_comm _ _ _
      _ = (D ε).snd • (z.fst • D₀ 1 + z.snd • D₀ ε) := by
        rw [Derivation.map_one_eq_zero, smul_zero, zero_add, hD0ε]
      _ = (D ε).snd • D₀ (z.fst • (1 : DualQ) + z.snd • ε) := by
        rw [map_add, hsmul, hsmul]
      _ = (D ε).snd • D₀ z := by rw [← hdecomp z]
      _ = algebraMap ℚ DualQ (D ε).snd • D₀ z := by
        rw [smul_eq_mul, ← Algebra.smul_def]
    rw [hD_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton D₀))
  · rintro ⟨g, hg⟩
    have hεD : ε • D₀ = 0 := by
      apply Derivation.ext
      intro z
      change ε • D₀ z = 0
      rw [smul_eq_mul]
      apply TrivSqZeroExt.ext <;> simp [hε_fst, hε_snd, hD0_fst, hD0_snd]
    have hzero : ε * g.toBilin D₀ D₀ = 0 := by
      calc ε * g.toBilin D₀ D₀ = g.toBilin (ε • D₀) D₀ := (LinearMap.map_smul₂ g.toBilin ε D₀ D₀).symm
      _ = 0 := by rw [hεD, map_zero, LinearMap.zero_apply]
    rw [hg, mul_one] at hzero
    have := congrArg TrivSqZeroExt.snd hzero
    change (1 : ℚ) = 0 at this
    norm_num at this

private noncomputable def poly1Deriv (k : Type*) [CommRing k] :
    Derivation k (Polynomial k) (Polynomial k) where
  toFun := Polynomial.derivative
  map_add' := fun _ _ => Polynomial.derivative_add
  map_smul' := fun r a => Polynomial.derivative_smul r a
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' := fun a b => by
    change Polynomial.derivative (a * b) = a • Polynomial.derivative b + b • Polynomial.derivative a
    rw [Polynomial.derivative_mul]
    simp only [smul_eq_mul]
    ring

private theorem poly1_deriv_ext {k : Type*} [CommRing k]
    {D₁ D₂ : Derivation k (Polynomial k) (Polynomial k)}
    (h : D₁ Polynomial.X = D₂ Polynomial.X) : D₁ = D₂ := by
  apply Polynomial.derivation_ext
  exact h

private theorem poly1_deriv_decomp {k : Type*} [CommRing k]
    (D : Derivation k (Polynomial k) (Polynomial k)) :
    D = D Polynomial.X • poly1Deriv k := by
  apply poly1_deriv_ext
  simp [poly1Deriv]

private lemma poly1_lie_apply {k : Type*} [CommRing k]
    (D E : Derivation k (Polynomial k) (Polynomial k)) :
    ⁅D, E⁆ Polynomial.X = D (E Polynomial.X) - E (D Polynomial.X) := by
  rw [Derivation.commutator_apply]

private abbrev PolyQ := Polynomial ℚ
private abbrev MvPoly2Z2 := MvPolynomial (Fin 2) (ZMod 2)
private abbrev PolyZ2 := Polynomial (ZMod 2)

private theorem degenerate_counterexamples :
    (∃ g : AlgMetric ℚ MvPoly2Q,
        ¬ ∃ conn : AlgConnection ℚ MvPoly2Q, AlgIsMetricCompatible conn g) ∧
     (∃ (g : AlgMetric ℚ PolyQ) (conn₁ conn₂ : AlgConnection ℚ PolyQ),
        AlgIsTorsionFree conn₁ ∧ AlgIsMetricCompatible conn₁ g ∧
        AlgIsTorsionFree conn₂ ∧ AlgIsMetricCompatible conn₂ g ∧ conn₁ ≠ conn₂) := by
  constructor
  · let x : MvPoly2Q := MvPolynomial.X 0
    let y : MvPoly2Q := MvPolynomial.X 1
    let g : AlgMetric ℚ MvPoly2Q :=
      { toBilin :=
          { toFun := fun X =>
              { toFun := fun Y => X y * Y y * x
                map_add' := fun Y₁ Y₂ => by simp only [Derivation.add_apply]; ring
                map_smul' := fun s Y => by simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
            map_add' := fun X₁ X₂ => LinearMap.ext fun Y => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Derivation.add_apply]; ring
            map_smul' := fun s X => LinearMap.ext fun Y => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Derivation.smul_apply,
                smul_eq_mul, RingHom.id_apply]; ring }
        symm := fun X Y => by simp only [LinearMap.coe_mk, AddHom.coe_mk]; ring }
    refine ⟨g, ?_⟩
    rintro ⟨conn, hmc⟩
    have h := hmc (polyDeriv 0) (polyDeriv 1) (polyDeriv 1)
    have hdy1 : polyDeriv 1 y = 1 := by simp [polyDeriv, MvPolynomial.mkDerivation_X, y]
    have hdx0 : polyDeriv 0 x = 1 := by simp [polyDeriv, MvPolynomial.mkDerivation_X, x]
    have h11 : g.toBilin (polyDeriv 1) (polyDeriv 1) = x := by
      change polyDeriv 1 y * polyDeriv 1 y * x = x
      rw [hdy1]
      ring
    have hlhs : (polyDeriv 0) (g.toBilin (polyDeriv 1) (polyDeriv 1)) = 1 := by
      rw [h11, hdx0]
    have hrhs : MvPolynomial.eval 0
        (g.toBilin (conn.cov (polyDeriv 0) (polyDeriv 1)) (polyDeriv 1) +
         g.toBilin (polyDeriv 1) (conn.cov (polyDeriv 0) (polyDeriv 1))) = 0 := by
      simp [g, x]
    rw [← h, hlhs, map_one] at hrhs
    norm_num at hrhs
  · let dX : Derivation ℚ PolyQ PolyQ := poly1Deriv ℚ
    have hdX : dX Polynomial.X = 1 := by simp [dX, poly1Deriv]
    let g : AlgMetric ℚ PolyQ :=
      { toBilin := 0
        symm := fun _ _ => rfl }
    let conn₁ : AlgConnection ℚ PolyQ :=
      { cov := fun D E => D (E Polynomial.X) • dX
        add_left := fun D₁ D₂ E => by simp [add_smul]
        smul_left := fun f D E => by simp [mul_smul]
        add_right := fun D E₁ E₂ => by simp [map_add, add_smul]
        leibniz_right := fun D f E => by
          have hEX : (f • E) Polynomial.X = f * E Polynomial.X := rfl
          rw [hEX, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, add_smul]
          congr 1
          · apply poly1_deriv_ext
            simp [hdX, mul_comm]
          · rw [mul_smul] }
    let conn₂ : AlgConnection ℚ PolyQ :=
      { cov := fun D E => (D (E Polynomial.X) + D Polynomial.X * E Polynomial.X) • dX
        add_left := fun D₁ D₂ E => by
          simp only [Derivation.add_apply]
          rw [show D₁ (E Polynomial.X) + D₂ (E Polynomial.X) + (D₁ Polynomial.X + D₂ Polynomial.X) * E Polynomial.X =
            (D₁ (E Polynomial.X) + D₁ Polynomial.X * E Polynomial.X) +
            (D₂ (E Polynomial.X) + D₂ Polynomial.X * E Polynomial.X) by ring, add_smul]
        smul_left := fun f D E => by
          simp only [Derivation.smul_apply, smul_eq_mul]
          rw [show f * D (E Polynomial.X) + f * D Polynomial.X * E Polynomial.X =
            f * (D (E Polynomial.X) + D Polynomial.X * E Polynomial.X) by ring, mul_smul]
        add_right := fun D E₁ E₂ => by
          simp only [Derivation.add_apply, map_add]
          rw [show D (E₁ Polynomial.X) + D (E₂ Polynomial.X) + D Polynomial.X * (E₁ Polynomial.X + E₂ Polynomial.X) =
            (D (E₁ Polynomial.X) + D Polynomial.X * E₁ Polynomial.X) +
            (D (E₂ Polynomial.X) + D Polynomial.X * E₂ Polynomial.X) by ring, add_smul]
        leibniz_right := fun D f E => by
          have hEX : (f • E) Polynomial.X = f * E Polynomial.X := rfl
          rw [hEX, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          rw [show f * D (E Polynomial.X) + E Polynomial.X * D f + D Polynomial.X * (f * E Polynomial.X) =
            D f * E Polynomial.X + f * (D (E Polynomial.X) + D Polynomial.X * E Polynomial.X) by ring,
            add_smul]
          congr 1
          · apply poly1_deriv_ext
            simp [hdX, mul_comm]
          · rw [mul_smul] }
    refine ⟨g, conn₁, conn₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro D E
      apply poly1_deriv_ext
      simp [conn₁, hdX, poly1_lie_apply]
    · intro D E Z
      simp [g]
    · intro D E
      apply poly1_deriv_ext
      simp only [Derivation.sub_apply, conn₂, Derivation.smul_apply, smul_eq_mul, hdX, mul_one,
        poly1_lie_apply]
      ring
    · intro D E Z
      simp [g]
    · intro h
      have h0 := congrArg (fun c : AlgConnection ℚ PolyQ => (c.cov dX dX) Polynomial.X) h
      simp [conn₁, conn₂, hdX] at h0

private theorem char2_counterexamples :
    (∃ g : AlgMetric (ZMod 2) MvPoly2Z2,
        g.IsNonDegenerate ∧
        ¬ ∃ conn : AlgConnection (ZMod 2) MvPoly2Z2,
          AlgIsMetricCompatible conn g) ∧
     (∃ (g : AlgMetric (ZMod 2) PolyZ2)
        (conn₁ conn₂ : AlgConnection (ZMod 2) PolyZ2),
        g.IsNonDegenerate ∧
        AlgIsTorsionFree conn₁ ∧ AlgIsMetricCompatible conn₁ g ∧
        AlgIsTorsionFree conn₂ ∧ AlgIsMetricCompatible conn₂ g ∧ conn₁ ≠ conn₂) := by
  constructor
  · let x : MvPoly2Z2 := MvPolynomial.X 0
    let y : MvPoly2Z2 := MvPolynomial.X 1
    let dx : Derivation (ZMod 2) MvPoly2Z2 MvPoly2Z2 :=
      MvPolynomial.mkDerivation (ZMod 2) (fun j : Fin 2 => if (0 : Fin 2) = j then 1 else 0)
    let dy : Derivation (ZMod 2) MvPoly2Z2 MvPoly2Z2 :=
      MvPolynomial.mkDerivation (ZMod 2) (fun j : Fin 2 => if (1 : Fin 2) = j then 1 else 0)
    have hdx0 : dx x = 1 := by simp [dx, x]
    have hdx1 : dx y = 0 := by simp [dx, y]
    have hdy0 : dy x = 0 := by simp [dy, x]
    have hdy1 : dy y = 1 := by simp [dy, y]
    let g : AlgMetric (ZMod 2) MvPoly2Z2 :=
      { toBilin :=
          { toFun := fun X =>
              { toFun := fun Y => x * X x * Y x + X x * Y y + X y * Y x
                map_add' := fun Y₁ Y₂ => by simp only [Derivation.add_apply]; ring
                map_smul' := fun s Y => by simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
            map_add' := fun X₁ X₂ => LinearMap.ext fun Y => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Derivation.add_apply]; ring
            map_smul' := fun s X => LinearMap.ext fun Y => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Derivation.smul_apply,
                smul_eq_mul, RingHom.id_apply]; ring }
        symm := fun X Y => by simp only [LinearMap.coe_mk, AddHom.coe_mk]; ring }
    refine ⟨g, ?_, ?_⟩
    · constructor
      · intro X₁ X₂ h
        have h0 := congrArg (fun φ : Derivation (ZMod 2) MvPoly2Z2 MvPoly2Z2 →ₗ[MvPoly2Z2] MvPoly2Z2 => φ dx) h
        have h1 := congrArg (fun φ : Derivation (ZMod 2) MvPoly2Z2 MvPoly2Z2 →ₗ[MvPoly2Z2] MvPoly2Z2 => φ dy) h
        simp only [g, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1
        change x * X₁ x * dx x + X₁ x * dx y + X₁ y * dx x =
          x * X₂ x * dx x + X₂ x * dx y + X₂ y * dx x at h0
        change x * X₁ x * dy x + X₁ x * dy y + X₁ y * dy x =
          x * X₂ x * dy x + X₂ x * dy y + X₂ y * dy x at h1
        rw [hdx0, hdx1] at h0
        rw [hdy0, hdy1] at h1
        have hx : X₁ x = X₂ x := by linear_combination h1
        have hy : X₁ y = X₂ y := by linear_combination h0 - x * hx
        exact mvPoly2_deriv_ext hx hy
      · intro φ
        let α := φ dx
        let β := φ dy
        let X : Derivation (ZMod 2) MvPoly2Z2 MvPoly2Z2 :=
          MvPolynomial.mkDerivation (ZMod 2) (fun i : Fin 2 => if i = 0 then β else α - x * β)
        have hXx : X x = β := by simp [X, x]
        have hXy : X y = α - x * β := by simp [X, y]
        refine ⟨X, LinearMap.ext fun Z => ?_⟩
        have hZ := mvPoly2_deriv_decomp Z
        change g.toBilin X Z = φ Z
        conv_lhs => rw [hZ]
        conv_rhs => rw [hZ]
        simp only [map_add, map_smul, smul_eq_mul, g, LinearMap.coe_mk, AddHom.coe_mk]
        change Z x * (x * X x * dx x + X x * dx y + X y * dx x) +
          Z y * (x * X x * dy x + X x * dy y + X y * dy x) = Z x * α + Z y * β
        rw [hdx0, hdx1, hdy0, hdy1, hXx, hXy]
        ring
    · rintro ⟨conn, hmc⟩
      have h := hmc dx dx dx
      have hdx : g.toBilin dx dx = x := by
        change x * dx x * dx x + dx x * dx y + dx y * dx x = x
        rw [hdx0, hdx1]
        ring
      have hlhs : dx (g.toBilin dx dx) = 1 := by
        rw [hdx, hdx0]
      have htwo : (2 : MvPoly2Z2) = 0 := by
        change MvPolynomial.C (2 : ZMod 2) = 0
        rw [show (2 : ZMod 2) = 0 by decide, map_zero]
      have hrhs : g.toBilin (conn.cov dx dx) dx + g.toBilin dx (conn.cov dx dx) = 0 := by
        rw [g.symm dx (conn.cov dx dx), ← two_mul, htwo, zero_mul]
      rw [hlhs, hrhs] at h
      exact one_ne_zero h
  · let dX : Derivation (ZMod 2) PolyZ2 PolyZ2 := poly1Deriv (ZMod 2)
    have hdX : dX Polynomial.X = 1 := by simp [dX, poly1Deriv]
    let g : AlgMetric (ZMod 2) PolyZ2 :=
      { toBilin :=
          { toFun := fun D =>
              { toFun := fun E => D Polynomial.X * E Polynomial.X
                map_add' := fun E₁ E₂ => by simp only [Derivation.add_apply]; ring
                map_smul' := fun s E => by simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
            map_add' := fun D₁ D₂ => LinearMap.ext fun E => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Derivation.add_apply]; ring
            map_smul' := fun s D => LinearMap.ext fun E => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Derivation.smul_apply,
                smul_eq_mul, RingHom.id_apply]; ring }
        symm := fun D E => by simp only [LinearMap.coe_mk, AddHom.coe_mk]; ring }
    have hg : g.IsNonDegenerate := by
      constructor
      · intro D₁ D₂ h
        have h0 := congrArg (fun φ : Derivation (ZMod 2) PolyZ2 PolyZ2 →ₗ[PolyZ2] PolyZ2 => φ dX) h
        simp only [g, LinearMap.coe_mk, AddHom.coe_mk, hdX, mul_one] at h0
        exact poly1_deriv_ext h0
      · intro φ
        refine ⟨φ dX • dX, LinearMap.ext fun E => ?_⟩
        have hE := poly1_deriv_decomp E
        change g.toBilin (φ dX • dX) E = φ E
        conv_rhs => rw [hE]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, g, LinearMap.coe_mk,
          AddHom.coe_mk, hdX]
        ring
    let conn₁ : AlgConnection (ZMod 2) PolyZ2 :=
      { cov := fun D E => D (E Polynomial.X) • dX
        add_left := fun D₁ D₂ E => by simp [add_smul]
        smul_left := fun f D E => by simp [mul_smul]
        add_right := fun D E₁ E₂ => by simp [map_add, add_smul]
        leibniz_right := fun D f E => by
          have hEX : (f • E) Polynomial.X = f * E Polynomial.X := rfl
          rw [hEX, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, add_smul]
          congr 1
          · apply poly1_deriv_ext
            simp [hdX, mul_comm]
          · rw [mul_smul] }
    let conn₂ : AlgConnection (ZMod 2) PolyZ2 :=
      { cov := fun D E => (D (E Polynomial.X) + D Polynomial.X * E Polynomial.X) • dX
        add_left := fun D₁ D₂ E => by
          simp only [Derivation.add_apply]
          rw [show D₁ (E Polynomial.X) + D₂ (E Polynomial.X) + (D₁ Polynomial.X + D₂ Polynomial.X) * E Polynomial.X =
            (D₁ (E Polynomial.X) + D₁ Polynomial.X * E Polynomial.X) +
            (D₂ (E Polynomial.X) + D₂ Polynomial.X * E Polynomial.X) by ring, add_smul]
        smul_left := fun f D E => by
          simp only [Derivation.smul_apply, smul_eq_mul]
          rw [show f * D (E Polynomial.X) + f * D Polynomial.X * E Polynomial.X =
            f * (D (E Polynomial.X) + D Polynomial.X * E Polynomial.X) by ring, mul_smul]
        add_right := fun D E₁ E₂ => by
          simp only [Derivation.add_apply, map_add]
          rw [show D (E₁ Polynomial.X) + D (E₂ Polynomial.X) + D Polynomial.X * (E₁ Polynomial.X + E₂ Polynomial.X) =
            (D (E₁ Polynomial.X) + D Polynomial.X * E₁ Polynomial.X) +
            (D (E₂ Polynomial.X) + D Polynomial.X * E₂ Polynomial.X) by ring, add_smul]
        leibniz_right := fun D f E => by
          have hEX : (f • E) Polynomial.X = f * E Polynomial.X := rfl
          rw [hEX, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          rw [show f * D (E Polynomial.X) + E Polynomial.X * D f + D Polynomial.X * (f * E Polynomial.X) =
            D f * E Polynomial.X + f * (D (E Polynomial.X) + D Polynomial.X * E Polynomial.X) by ring,
            add_smul]
          congr 1
          · apply poly1_deriv_ext
            simp [hdX, mul_comm]
          · rw [mul_smul] }
    have htwo : (2 : PolyZ2) = 0 := by
      change Polynomial.C (2 : ZMod 2) = 0
      rw [show (2 : ZMod 2) = 0 by decide, map_zero]
    refine ⟨g, conn₁, conn₂, hg, ?_, ?_, ?_, ?_, ?_⟩
    · intro D E
      apply poly1_deriv_ext
      simp [conn₁, hdX, poly1_lie_apply]
    · intro D E Z
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, conn₁,
        Derivation.smul_apply, hdX, mul_one]
      ring
    · intro D E
      apply poly1_deriv_ext
      simp only [Derivation.sub_apply, conn₂, Derivation.smul_apply, smul_eq_mul, hdX, mul_one,
        poly1_lie_apply]
      ring
    · intro D E Z
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, conn₂,
        Derivation.smul_apply, hdX, mul_one]
      have h2x : D Polynomial.X * E Polynomial.X * Z Polynomial.X +
          E Polynomial.X * (D Polynomial.X * Z Polynomial.X) = 0 := by
        calc _ = 2 * (D Polynomial.X * E Polynomial.X * Z Polynomial.X) := by ring
        _ = 0 := by rw [htwo, zero_mul]
      calc E Polynomial.X * D (Z Polynomial.X) + Z Polynomial.X * D (E Polynomial.X)
        _ = D (E Polynomial.X) * Z Polynomial.X + E Polynomial.X * D (Z Polynomial.X) + 0 := by ring
        _ = D (E Polynomial.X) * Z Polynomial.X + E Polynomial.X * D (Z Polynomial.X) +
              (D Polynomial.X * E Polynomial.X * Z Polynomial.X +
                E Polynomial.X * (D Polynomial.X * Z Polynomial.X)) := by rw [h2x]
        _ = (D (E Polynomial.X) + D Polynomial.X * E Polynomial.X) * Z Polynomial.X +
              E Polynomial.X * (D (Z Polynomial.X) + D Polynomial.X * Z Polynomial.X) := by ring
    · intro h
      have h0 := congrArg (fun c : AlgConnection (ZMod 2) PolyZ2 => (c.cov dX dX) Polynomial.X) h
      simp [conn₁, conn₂, hdX] at h0

end AlgebraicHelpers

section SchemeHelpers

private lemma relative_bracket_smul_right {X B : Scheme.{u}} {f : X ⟶ B} {U : X.Opens}
    (D₁ D₂ : RelativeDerivation f U) (s : Γ(X, U)) :
    D₁.bracket (s • D₂) = (D₁.val U le_rfl s) • D₂ + s • (D₁.bracket D₂) := by
  refine RelativeDerivation.ext fun W hWU a => ?_
  change D₁.val W hWU ((X.presheaf.map (homOfLE hWU).op).hom s * D₂.val W hWU a) -
      (X.presheaf.map (homOfLE hWU).op).hom s * D₂.val W hWU (D₁.val W hWU a) =
    (X.presheaf.map (homOfLE hWU).op).hom (D₁.val U le_rfl s) * D₂.val W hWU a +
      (X.presheaf.map (homOfLE hWU).op).hom s *
        (D₁.val W hWU (D₂.val W hWU a) - D₂.val W hWU (D₁.val W hWU a))
  rw [D₁.leibniz, D₁.naturality W U hWU le_rfl s]
  ring

private lemma relative_bracket_skew {X B : Scheme.{u}} {f : X ⟶ B} {U : X.Opens}
    (D₁ D₂ : RelativeDerivation f U) : D₁.bracket D₂ = -(D₂.bracket D₁) := by
  refine RelativeDerivation.ext fun W hWU a => ?_
  change D₁.val W hWU (D₂.val W hWU a) - D₂.val W hWU (D₁.val W hWU a) =
    -(D₂.val W hWU (D₁.val W hWU a) - D₁.val W hWU (D₂.val W hWU a))
  ring

private lemma relative_bracket_smul_left {X B : Scheme.{u}} {f : X ⟶ B} {U : X.Opens}
    (D₁ D₂ : RelativeDerivation f U) (s : Γ(X, U)) :
    (s • D₁).bracket D₂ = -(D₂.val U le_rfl s) • D₁ + s • (D₁.bracket D₂) := by
  rw [relative_bracket_skew, relative_bracket_smul_right, neg_add, ← neg_smul,
    relative_bracket_skew D₂ D₁, smul_neg, neg_neg]

private lemma relative_bracket_add_left {X B : Scheme.{u}} {f : X ⟶ B} {U : X.Opens}
    (D₁ D₂ E : RelativeDerivation f U) :
    (D₁ + D₂).bracket E = D₁.bracket E + D₂.bracket E := by
  refine RelativeDerivation.ext fun W hWU a => ?_
  change (D₁.val W hWU (E.val W hWU a) + D₂.val W hWU (E.val W hWU a)) -
      E.val W hWU (D₁.val W hWU a + D₂.val W hWU a) =
    (D₁.val W hWU (E.val W hWU a) - E.val W hWU (D₁.val W hWU a)) +
      (D₂.val W hWU (E.val W hWU a) - E.val W hWU (D₂.val W hWU a))
  rw [map_add]
  ring

private lemma relative_bracket_add_right {X B : Scheme.{u}} {f : X ⟶ B} {U : X.Opens}
    (D E₁ E₂ : RelativeDerivation f U) :
    D.bracket (E₁ + E₂) = D.bracket E₁ + D.bracket E₂ := by
  refine RelativeDerivation.ext fun W hWU a => ?_
  change D.val W hWU (E₁.val W hWU a + E₂.val W hWU a) -
      (E₁.val W hWU (D.val W hWU a) + E₂.val W hWU (D.val W hWU a)) =
    (D.val W hWU (E₁.val W hWU a) - E₁.val W hWU (D.val W hWU a)) +
      (D.val W hWU (E₂.val W hWU a) - E₂.val W hWU (D.val W hWU a))
  rw [map_add]
  ring

private lemma relative_restrict_bracket {X B : Scheme.{u}} {f : X ⟶ B} {U U' : X.Opens}
    (h : U' ≤ U) (D₁ D₂ : RelativeDerivation f U) :
    (D₁.bracket D₂).restrict h = (D₁.restrict h).bracket (D₂.restrict h) := rfl

private lemma relative_restrict_add {X B : Scheme.{u}} {f : X ⟶ B} {U U' : X.Opens}
    (h : U' ≤ U) (D₁ D₂ : RelativeDerivation f U) :
    (D₁ + D₂).restrict h = D₁.restrict h + D₂.restrict h := rfl

private lemma relative_restrict_sub {X B : Scheme.{u}} {f : X ⟶ B} {U U' : X.Opens}
    (h : U' ≤ U) (D₁ D₂ : RelativeDerivation f U) :
    (D₁ - D₂).restrict h = D₁.restrict h - D₂.restrict h := rfl

private lemma relative_restrict_smul {X B : Scheme.{u}} {f : X ⟶ B} {U U' : X.Opens}
    (h : U' ≤ U) (s : Γ(X, U)) (D : RelativeDerivation f U) :
    (s • D).restrict h = (X.presheaf.map (homOfLE h).op).hom s • D.restrict h := by
  refine RelativeDerivation.ext fun W hWU' a => ?_
  change (X.presheaf.map (homOfLE (hWU'.trans h)).op).hom s * D.val W (hWU'.trans h) a =
    (X.presheaf.map (homOfLE hWU').op).hom ((X.presheaf.map (homOfLE h).op).hom s) *
      D.val W (hWU'.trans h) a
  congr 1
  change _ = (X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE hWU').op).hom s
  rw [← Functor.map_comp]
  rfl

private lemma relative_restrict_trans {X B : Scheme.{u}} {f : X ⟶ B} {W' W U : X.Opens}
    (h₁ : W' ≤ W) (h₂ : W ≤ U) (D : RelativeDerivation f U) :
    (D.restrict h₂).restrict h₁ = D.restrict (h₁.trans h₂) := rfl

private lemma relative_smul_val_self {X B : Scheme.{u}} {f : X ⟶ B} {W : X.Opens}
    (s : Γ(X, W)) (D : RelativeDerivation f W) (a : Γ(X, W)) :
    (s • D).val W le_rfl a = s * D.val W le_rfl a := by
  change (X.presheaf.map (homOfLE (le_rfl : W ≤ W)).op).hom s * D.val W le_rfl a = _
  change (X.presheaf.map (𝟙 (op W))).hom s * _ = _
  simp

private lemma presheaf_map_comp_apply {X : Scheme.{u}} {W' W U : X.Opens}
    (h₁ : W' ≤ W) (h₂ : W ≤ U) (s : Γ(X, U)) :
    (X.presheaf.map (homOfLE h₁).op).hom ((X.presheaf.map (homOfLE h₂).op).hom s) =
      (X.presheaf.map (homOfLE (h₁.trans h₂)).op).hom s := by
  change (X.presheaf.map (homOfLE h₂).op ≫ X.presheaf.map (homOfLE h₁).op).hom s = _
  rw [← Functor.map_comp]
  rfl

private def schemeKoszulFunctional {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f)
    (half : Γ(X, ⊤)) (U : X.Opens) (D E : RelativeDerivation f U) :
    SheafLinearFunctional f U where
  app W hWU :=
    let resHalf : Γ(X, W) := (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half
    let DW := D.restrict hWU
    let EW := E.restrict hWU
    { toFun := fun Z =>
        resHalf * (DW.val W le_rfl (g.pair W EW Z) + EW.val W le_rfl (g.pair W Z DW) -
          Z.val W le_rfl (g.pair W DW EW) + g.pair W (DW.bracket EW) Z -
          g.pair W (DW.bracket Z) EW - g.pair W (EW.bracket Z) DW)
      map_add' := fun Z₁ Z₂ => by
        have hadd : (Z₁ + Z₂).val W le_rfl = Z₁.val W le_rfl + Z₂.val W le_rfl := rfl
        simp only [map_add, LinearMap.add_apply, relative_bracket_add_right, hadd,
          AddMonoidHom.add_apply]
        ring
      map_smul' := fun s Z => by
        have h1 : g.pair W (s • Z) DW = s * g.pair W Z DW := by
          rw [g.symm W (s • Z) DW, map_smul, smul_eq_mul, g.symm W DW Z]
        have h2 : (s • Z).val W le_rfl (g.pair W DW EW) = s * Z.val W le_rfl (g.pair W DW EW) :=
          relative_smul_val_self s Z (g.pair W DW EW)
        rw [h1, h2]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          relative_bracket_smul_right, map_add, LinearMap.add_apply]
        rw [DW.leibniz, EW.leibniz, g.symm W Z EW]
        ring }
  natural W' W hW'W hWU Z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_sub, map_add]
    rw [presheaf_map_comp_apply hW'W le_top half]
    have hD : (D.restrict hWU).val W le_rfl = D.val W hWU := rfl
    have hE : (E.restrict hWU).val W le_rfl = E.val W hWU := rfl
    have hD' : (D.restrict (hW'W.trans hWU)).val W' le_rfl = D.val W' (hW'W.trans hWU) := rfl
    have hE' : (E.restrict (hW'W.trans hWU)).val W' le_rfl = E.val W' (hW'W.trans hWU) := rfl
    have hZ' : (Z.restrict hW'W).val W' le_rfl = Z.val W' hW'W := rfl
    rw [hD, hE, hD', hE', hZ', D.naturality W' W hW'W hWU, E.naturality W' W hW'W hWU,
      Z.naturality W' W hW'W le_rfl]
    simp only [g.natural hW'W, relative_restrict_bracket, relative_restrict_trans]

private lemma scheme_koszul_add_left_aux {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f)
    (half : Γ(X, ⊤)) (U : X.Opens) (D₁ D₂ E : RelativeDerivation f U)
    (W : X.Opens) (hWU : W ≤ U) (Z : RelativeDerivation f W) :
    (schemeKoszulFunctional g half U (D₁ + D₂) E).app W hWU Z =
      (schemeKoszulFunctional g half U D₁ E).app W hWU Z +
        (schemeKoszulFunctional g half U D₂ E).app W hWU Z := by
  simp only [schemeKoszulFunctional, LinearMap.coe_mk, AddHom.coe_mk, relative_restrict_add,
    map_add, LinearMap.add_apply, relative_bracket_add_left]
  have hd : (D₁.restrict hWU + D₂.restrict hWU).val W le_rfl =
      (D₁.restrict hWU).val W le_rfl + (D₂.restrict hWU).val W le_rfl := rfl
  rw [hd]
  simp only [AddMonoidHom.add_apply]
  ring

private lemma scheme_koszul_smul_left_aux {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f)
    (half : Γ(X, ⊤)) (U : X.Opens) (s : Γ(X, U)) (D E : RelativeDerivation f U)
    (W : X.Opens) (hWU : W ≤ U) (Z : RelativeDerivation f W) :
    (schemeKoszulFunctional g half U (s • D) E).app W hWU Z =
      (X.presheaf.map (homOfLE hWU).op).hom s *
        (schemeKoszulFunctional g half U D E).app W hWU Z := by
  simp only [schemeKoszulFunctional, LinearMap.coe_mk, AddHom.coe_mk, relative_restrict_smul]
  set sW := (X.presheaf.map (homOfLE hWU).op).hom s
  set DW := D.restrict hWU
  set EW := E.restrict hWU
  have hsm1 : (sW • DW).val W le_rfl (g.pair W EW Z) = sW * DW.val W le_rfl (g.pair W EW Z) :=
    relative_smul_val_self sW DW (g.pair W EW Z)
  have hsm2 : g.pair W Z (sW • DW) = sW * g.pair W Z DW := by
    rw [g.symm W Z (sW • DW), map_smul, LinearMap.smul_apply, smul_eq_mul, g.symm W DW Z]
  have hsm3 : g.pair W (sW • DW) EW = sW * g.pair W DW EW := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hsm4 : (sW • DW).bracket Z = -(Z.val W le_rfl sW • DW) + sW • (DW.bracket Z) := by
    rw [relative_bracket_smul_left DW Z sW, neg_smul]
  have hsm5 : g.pair W (EW.bracket Z) (sW • DW) = sW * g.pair W (EW.bracket Z) DW := by
    rw [g.symm W (EW.bracket Z) (sW • DW), map_smul, LinearMap.smul_apply, smul_eq_mul,
      g.symm W DW (EW.bracket Z)]
  have hsm6 : (sW • DW).bracket EW = -(EW.val W le_rfl sW • DW) + sW • (DW.bracket EW) := by
    rw [relative_bracket_smul_left DW EW sW, neg_smul]
  rw [hsm1, hsm2, hsm3, hsm4, hsm5, hsm6, EW.leibniz, Z.leibniz]
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [g.symm W DW Z, g.symm W Z DW, g.symm W DW EW]
  ring

private lemma scheme_koszul_add_right_aux {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f)
    (half : Γ(X, ⊤)) (U : X.Opens) (D E₁ E₂ : RelativeDerivation f U)
    (W : X.Opens) (hWU : W ≤ U) (Z : RelativeDerivation f W) :
    (schemeKoszulFunctional g half U D (E₁ + E₂)).app W hWU Z =
      (schemeKoszulFunctional g half U D E₁).app W hWU Z +
        (schemeKoszulFunctional g half U D E₂).app W hWU Z := by
  simp only [schemeKoszulFunctional, LinearMap.coe_mk, AddHom.coe_mk, relative_restrict_add,
    map_add, LinearMap.add_apply, relative_bracket_add_right, relative_bracket_add_left]
  have he : (E₁.restrict hWU + E₂.restrict hWU).val W le_rfl =
      (E₁.restrict hWU).val W le_rfl + (E₂.restrict hWU).val W le_rfl := rfl
  rw [he]
  simp only [AddMonoidHom.add_apply]
  ring

private lemma scheme_koszul_leibniz_right_aux {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f)
    (half : Γ(X, ⊤)) (half_2_W : ∀ W : X.Opens,
      (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half * (2 : Γ(X, W)) = 1)
    (U : X.Opens) (D : RelativeDerivation f U) (s : Γ(X, U)) (E : RelativeDerivation f U)
    (W : X.Opens) (hWU : W ≤ U) (Z : RelativeDerivation f W) :
    (schemeKoszulFunctional g half U D (s • E)).app W hWU Z =
      (X.presheaf.map (homOfLE hWU).op).hom (D.val U le_rfl s) *
        g.pair W (E.restrict hWU) Z +
      (X.presheaf.map (homOfLE hWU).op).hom s *
        (schemeKoszulFunctional g half U D E).app W hWU Z := by
  simp only [schemeKoszulFunctional, LinearMap.coe_mk, AddHom.coe_mk, relative_restrict_smul]
  set sW := (X.presheaf.map (homOfLE hWU).op).hom s
  set DW := D.restrict hWU
  set EW := E.restrict hWU
  have hsD : (X.presheaf.map (homOfLE hWU).op).hom (D.val U le_rfl s) = DW.val W le_rfl sW :=
    D.naturality W U hWU le_rfl s
  rw [hsD]
  have hsm1 : g.pair W (sW • EW) Z = sW * g.pair W EW Z := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hsm2 : (sW • EW).val W le_rfl (g.pair W Z DW) = sW * EW.val W le_rfl (g.pair W Z DW) :=
    relative_smul_val_self sW EW (g.pair W Z DW)
  have hsm3 : g.pair W DW (sW • EW) = sW * g.pair W DW EW := by
    rw [g.symm W DW (sW • EW), map_smul, LinearMap.smul_apply, smul_eq_mul, g.symm W EW DW]
  have hsm4 : DW.bracket (sW • EW) = (DW.val W le_rfl sW) • EW + sW • (DW.bracket EW) :=
    relative_bracket_smul_right DW EW sW
  have hsm5 : g.pair W (DW.bracket Z) (sW • EW) = sW * g.pair W (DW.bracket Z) EW := by
    rw [g.symm W (DW.bracket Z) (sW • EW), map_smul, LinearMap.smul_apply, smul_eq_mul,
      g.symm W EW (DW.bracket Z)]
  have hsm6 : (sW • EW).bracket Z = -(Z.val W le_rfl sW • EW) + sW • (EW.bracket Z) := by
    rw [relative_bracket_smul_left EW Z sW, neg_smul]
  rw [hsm1, hsm2, hsm3, hsm4, hsm5, hsm6, DW.leibniz, Z.leibniz]
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [g.symm W EW DW, g.symm W DW EW]
  calc
    (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half *
        (sW * DW.val W le_rfl (g.pair W EW Z) + DW.val W le_rfl sW * g.pair W EW Z +
         sW * EW.val W le_rfl (g.pair W Z DW) -
         (sW * Z.val W le_rfl (g.pair W EW DW) + Z.val W le_rfl sW * g.pair W EW DW) +
         (DW.val W le_rfl sW * g.pair W EW Z + sW * g.pair W (DW.bracket EW) Z) -
         sW * g.pair W (DW.bracket Z) EW -
         (-(Z.val W le_rfl sW * g.pair W EW DW) + sW * g.pair W (EW.bracket Z) DW))
      = (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half *
          (2 * (DW.val W le_rfl sW * g.pair W EW Z) +
           sW * (DW.val W le_rfl (g.pair W EW Z) + EW.val W le_rfl (g.pair W Z DW) -
             Z.val W le_rfl (g.pair W EW DW) + g.pair W (DW.bracket EW) Z -
             g.pair W (DW.bracket Z) EW - g.pair W (EW.bracket Z) DW)) := by ring
    _ = DW.val W le_rfl sW * g.pair W EW Z +
          sW * ((X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half *
            (DW.val W le_rfl (g.pair W EW Z) + EW.val W le_rfl (g.pair W Z DW) -
             Z.val W le_rfl (g.pair W EW DW) + g.pair W (DW.bracket EW) Z -
             g.pair W (DW.bracket Z) EW - g.pair W (EW.bracket Z) DW)) :=
        half_cancel_add _ (half_2_W W) _ _ _

private lemma scheme_koszul_tf_aux {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f)
    (half : Γ(X, ⊤)) (half_2_W : ∀ W : X.Opens,
      (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half * (2 : Γ(X, W)) = 1)
    (U : X.Opens) (D E : RelativeDerivation f U)
    (W : X.Opens) (hWU : W ≤ U) (Z : RelativeDerivation f W) :
    (schemeKoszulFunctional g half U D E).app W hWU Z -
        (schemeKoszulFunctional g half U E D).app W hWU Z =
      g.pair W ((D.bracket E).restrict hWU) Z := by
  simp only [schemeKoszulFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  rw [relative_restrict_bracket, relative_bracket_skew (E.restrict hWU) (D.restrict hWU),
    map_neg, LinearMap.neg_apply]
  calc
    (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half *
          ((D.restrict hWU).val W le_rfl (g.pair W (E.restrict hWU) Z) +
           (E.restrict hWU).val W le_rfl (g.pair W Z (D.restrict hWU)) -
           Z.val W le_rfl (g.pair W (D.restrict hWU) (E.restrict hWU)) +
           g.pair W ((D.restrict hWU).bracket (E.restrict hWU)) Z -
           g.pair W ((D.restrict hWU).bracket Z) (E.restrict hWU) -
           g.pair W ((E.restrict hWU).bracket Z) (D.restrict hWU)) -
        (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half *
          ((E.restrict hWU).val W le_rfl (g.pair W (D.restrict hWU) Z) +
           (D.restrict hWU).val W le_rfl (g.pair W Z (E.restrict hWU)) -
           Z.val W le_rfl (g.pair W (E.restrict hWU) (D.restrict hWU)) +
           -g.pair W ((D.restrict hWU).bracket (E.restrict hWU)) Z -
           g.pair W ((E.restrict hWU).bracket Z) (D.restrict hWU) -
           g.pair W ((D.restrict hWU).bracket Z) (E.restrict hWU))
      = (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half *
          (2 * g.pair W ((D.restrict hWU).bracket (E.restrict hWU)) Z) := by
        rw [g.symm W Z (E.restrict hWU), g.symm W (E.restrict hWU) Z,
          g.symm W (D.restrict hWU) Z, g.symm W Z (D.restrict hWU),
          g.symm W (E.restrict hWU) (D.restrict hWU)]
        ring
    _ = g.pair W ((D.restrict hWU).bracket (E.restrict hWU)) Z :=
        half_cancel_one _ (half_2_W W) _

private lemma scheme_koszul_mc_aux {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f)
    (half : Γ(X, ⊤)) (half_2_W : ∀ W : X.Opens,
      (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half * (2 : Γ(X, W)) = 1)
    (U : X.Opens) (D E Z : RelativeDerivation f U) :
    D.val U le_rfl (g.pair U E Z) =
      (schemeKoszulFunctional g half U D E).app U le_rfl Z +
        (schemeKoszulFunctional g half U D Z).app U le_rfl E := by
  simp only [schemeKoszulFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  have hD : D.restrict (le_rfl : U ≤ U) = D := rfl
  have hE : E.restrict (le_rfl : U ≤ U) = E := rfl
  have hZ : Z.restrict (le_rfl : U ≤ U) = Z := rfl
  rw [hD, hE, hZ, relative_bracket_skew Z E, map_neg, LinearMap.neg_apply]
  calc
    D.val U le_rfl (g.pair U E Z)
      = (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom half *
          (2 * D.val U le_rfl (g.pair U E Z)) := (half_cancel_one _ (half_2_W U) _).symm
    _ = (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom half *
          (D.val U le_rfl (g.pair U E Z) + E.val U le_rfl (g.pair U Z D) -
           Z.val U le_rfl (g.pair U D E) + g.pair U (D.bracket E) Z -
           g.pair U (D.bracket Z) E - g.pair U (E.bracket Z) D) +
        (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom half *
          (D.val U le_rfl (g.pair U Z E) + Z.val U le_rfl (g.pair U E D) -
           E.val U le_rfl (g.pair U D Z) + g.pair U (D.bracket Z) E -
           g.pair U (D.bracket E) Z - -g.pair U (E.bracket Z) D) := by
        rw [g.symm U Z E, g.symm U E D, g.symm U Z D]
        ring

private lemma scheme_koszul_unique_aux {X B : Scheme.{u}} {f : X ⟶ B}
    (conn' : SchemeConnection f) (g : SchemeMetric f)
    (htf : SchemeIsTorsionFree conn') (hmc : SchemeIsMetricCompatible conn' g)
    (half : Γ(X, ⊤)) (half_2_W : ∀ W : X.Opens,
      (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half * (2 : Γ(X, W)) = 1)
    (U W : X.Opens) (hWU : W ≤ U) (D E : RelativeDerivation f U) (Z : RelativeDerivation f W) :
    g.pair W (conn'.cov W (D.restrict hWU) (E.restrict hWU)) Z =
      (schemeKoszulFunctional g half U D E).app W hWU Z := by
  set DW := D.restrict hWU
  set EW := E.restrict hWU
  have h1 := hmc W DW EW Z
  have h2 := hmc W EW Z DW
  have h3 := hmc W Z DW EW
  have ht1 : conn'.cov W EW DW = conn'.cov W DW EW - DW.bracket EW := by rw [← htf W DW EW]; abel
  have ht2 : conn'.cov W Z DW = conn'.cov W DW Z - DW.bracket Z := by rw [← htf W DW Z]; abel
  have ht3 : conn'.cov W Z EW = conn'.cov W EW Z - EW.bracket Z := by rw [← htf W EW Z]; abel
  have h2g :
      DW.val W le_rfl (g.pair W EW Z) + EW.val W le_rfl (g.pair W Z DW) -
        Z.val W le_rfl (g.pair W DW EW) + g.pair W (DW.bracket EW) Z -
        g.pair W (DW.bracket Z) EW - g.pair W (EW.bracket Z) DW =
      2 * g.pair W (conn'.cov W DW EW) Z := by
    rw [h1, h2, h3, ht1, ht2, ht3]
    simp only [map_sub, LinearMap.sub_apply]
    rw [g.symm W EW (conn'.cov W DW Z), g.symm W Z (conn'.cov W DW EW),
      g.symm W DW (conn'.cov W EW Z), g.symm W (conn'.cov W DW Z) EW,
      g.symm W (conn'.cov W EW Z) DW, g.symm W Z (DW.bracket EW), g.symm W DW (EW.bracket Z)]
    ring
  change g.pair W (conn'.cov W DW EW) Z =
    (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half *
      (DW.val W le_rfl (g.pair W EW Z) + EW.val W le_rfl (g.pair W Z DW) -
        Z.val W le_rfl (g.pair W DW EW) + g.pair W (DW.bracket EW) Z -
        g.pair W (DW.bracket Z) EW - g.pair W (EW.bracket Z) DW)
  rw [h2g, half_cancel_one _ (half_2_W W)]

private theorem scheme_levi_civita {X B : Scheme.{u}} (f : X ⟶ B) (g : SchemeMetric f)
    (h2 : IsUnit (2 : Γ(X, ⊤))) (hg : g.IsNonDegenerate) :
    ∃! conn : SchemeConnection f, SchemeIsTorsionFree conn ∧ SchemeIsMetricCompatible conn g := by
  let half : Γ(X, ⊤) := ↑h2.unit⁻¹
  have half_2 : half * (2 : Γ(X, ⊤)) = 1 := by
    simp [half]
  have half_2_W : ∀ W : X.Opens,
      (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom half * (2 : Γ(X, W)) = 1 := by
    intro W
    have := congrArg (fun z : Γ(X, ⊤) => (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom z) half_2
    simpa [map_mul, map_ofNat] using this
  let inv : ∀ U : X.Opens, SheafLinearFunctional f U → RelativeDerivation f U :=
    fun U => Function.surjInv (hg U).2
  have h_right_inv : ∀ U α, g.musical U (inv U α) = α :=
    fun U => Function.surjInv_eq (hg U).2
  have h_inj : ∀ U, Function.Injective (g.musical U) := fun U => (hg U).1
  let cov : ∀ U : X.Opens, RelativeDerivation f U → RelativeDerivation f U → RelativeDerivation f U :=
    fun U D E => inv U (schemeKoszulFunctional g half U D E)
  have hcov_spec : ∀ U (D E : RelativeDerivation f U) (W : X.Opens) (hWU : W ≤ U)
      (Z : RelativeDerivation f W),
      g.pair W ((cov U D E).restrict hWU) Z = (schemeKoszulFunctional g half U D E).app W hWU Z := by
    intro U D E W hWU Z
    exact congrArg (fun α : SheafLinearFunctional f U => α.app W hWU Z)
      (h_right_inv U (schemeKoszulFunctional g half U D E))
  let conn : SchemeConnection f :=
    { cov := cov
      add_left := fun U D₁ D₂ E => by
        apply h_inj U
        refine SheafLinearFunctional.ext fun W hWU Z => ?_
        change g.pair W ((cov U (D₁ + D₂) E).restrict hWU) Z =
          g.pair W ((cov U D₁ E + cov U D₂ E).restrict hWU) Z
        rw [relative_restrict_add, map_add, LinearMap.add_apply, hcov_spec, hcov_spec, hcov_spec]
        exact scheme_koszul_add_left_aux g half U D₁ D₂ E W hWU Z
      smul_left := fun U s D E => by
        apply h_inj U
        refine SheafLinearFunctional.ext fun W hWU Z => ?_
        change g.pair W ((cov U (s • D) E).restrict hWU) Z =
          g.pair W ((s • cov U D E).restrict hWU) Z
        rw [relative_restrict_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hcov_spec, hcov_spec]
        exact scheme_koszul_smul_left_aux g half U s D E W hWU Z
      add_right := fun U D E₁ E₂ => by
        apply h_inj U
        refine SheafLinearFunctional.ext fun W hWU Z => ?_
        change g.pair W ((cov U D (E₁ + E₂)).restrict hWU) Z =
          g.pair W ((cov U D E₁ + cov U D E₂).restrict hWU) Z
        rw [relative_restrict_add, map_add, LinearMap.add_apply, hcov_spec, hcov_spec, hcov_spec]
        exact scheme_koszul_add_right_aux g half U D E₁ E₂ W hWU Z
      leibniz_right := fun U D s E => by
        apply h_inj U
        refine SheafLinearFunctional.ext fun W hWU Z => ?_
        change g.pair W ((cov U D (s • E)).restrict hWU) Z =
          g.pair W (((D.val U le_rfl s • E) + s • cov U D E).restrict hWU) Z
        rw [relative_restrict_add, relative_restrict_smul, relative_restrict_smul,
          map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hcov_spec, hcov_spec]
        exact scheme_koszul_leibniz_right_aux g half half_2_W U D s E W hWU Z
      natural := fun {U' U} h D E => by
        apply h_inj U'
        refine SheafLinearFunctional.ext fun W hWU' Z => ?_
        change g.pair W (((cov U D E).restrict h).restrict hWU') Z =
          g.pair W ((cov U' (D.restrict h) (E.restrict h)).restrict hWU') Z
        rw [relative_restrict_trans, hcov_spec, hcov_spec]
        rfl }
  refine ⟨conn, ⟨?_, ?_⟩, ?_⟩
  · intro U D E
    apply h_inj U
    refine SheafLinearFunctional.ext fun W hWU Z => ?_
    change g.pair W ((cov U D E - cov U E D).restrict hWU) Z = g.pair W ((D.bracket E).restrict hWU) Z
    rw [relative_restrict_sub, map_sub, LinearMap.sub_apply, hcov_spec, hcov_spec]
    exact scheme_koszul_tf_aux g half half_2_W U D E W hWU Z
  · intro U D E Z
    change D.val U le_rfl (g.pair U E Z) = g.pair U (cov U D E) Z + g.pair U E (cov U D Z)
    have hE : cov U D E = (cov U D E).restrict (le_rfl : U ≤ U) := rfl
    have hZ : cov U D Z = (cov U D Z).restrict (le_rfl : U ≤ U) := rfl
    rw [hE, hZ, g.symm U E ((cov U D Z).restrict le_rfl), hcov_spec, hcov_spec]
    exact scheme_koszul_mc_aux g half half_2_W U D E Z
  · rintro conn' ⟨htf, hmc⟩
    refine SchemeConnection.ext fun U D E W hWU a => ?_
    have h_eq : conn'.cov U D E = cov U D E := by
      apply h_inj U
      refine SheafLinearFunctional.ext fun W' hW'U Z => ?_
      change g.pair W' ((conn'.cov U D E).restrict hW'U) Z =
        g.pair W' ((cov U D E).restrict hW'U) Z
      rw [conn'.natural hW'U D E, hcov_spec]
      exact scheme_koszul_unique_aux conn' g htf hmc half half_2_W U W' hW'U D E Z
    rw [h_eq]

private theorem field_scheme_isUnit_two (k : Type u) [Field k] (hk : (2 : k) ≠ 0)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) : IsUnit (2 : Γ(X, ⊤)) := by
  have hu : IsUnit (2 : k) := Ne.isUnit hk
  have hu' : IsUnit (2 : Γ(Spec (CommRingCat.of k), ⊤)) := by
    have h := hu.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    simpa [map_ofNat] using h
  have h := hu'.map f.appTop.hom
  simpa [map_ofNat] using h

private lemma sheaf_type_isSheaf (X : Scheme.{u}) :
    Presieve.IsSheaf (Opens.grothendieckTopology X) (X.presheaf ⋙ forget CommRingCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget CommRingCat) X.sheaf.property)

private def coverSieve {X : Scheme.{u}} {ι : Type u} (W : X.Opens) (V : ι → X.Opens) : Sieve W where
  arrows T _ := ∃ i, T ≤ V i
  downward_closed := fun ⟨i, hi⟩ g => ⟨i, g.le.trans hi⟩

private lemma cover_sieve_mem {X : Scheme.{u}} {ι : Type u} {W : X.Opens} (V : ι → X.Opens)
    (hcov : W ≤ ⨆ i, V i) :
    coverSieve W V ∈ Opens.grothendieckTopology X W := by
  intro x hx
  have hx' : x ∈ ⨆ i, V i := hcov hx
  rw [Opens.mem_iSup] at hx'
  obtain ⟨i, hi⟩ := hx'
  exact ⟨W ⊓ V i, homOfLE inf_le_left, ⟨i, inf_le_right⟩, ⟨hx, hi⟩⟩

private lemma sheaf_sep_opens {X : Scheme.{u}} {ι : Type u} {W : X.Opens} (V : ι → X.Opens)
    (hVW : ∀ i, V i ≤ W) (hcov : W ≤ ⨆ i, V i) {a b : Γ(X, W)}
    (hab : ∀ i, (X.presheaf.map (homOfLE (hVW i)).op).hom a =
      (X.presheaf.map (homOfLE (hVW i)).op).hom b) : a = b := by
  have hS := (sheaf_type_isSheaf X (coverSieve W V) (cover_sieve_mem V hcov)).isSeparatedFor
  apply hS.ext
  rintro T f ⟨i, hi⟩
  have hfa : f = homOfLE hi ≫ homOfLE (hVW i) := rfl
  change (X.presheaf.map f.op).hom a = (X.presheaf.map f.op).hom b
  rw [hfa, op_comp, Functor.map_comp]
  change (X.presheaf.map (homOfLE hi).op).hom ((X.presheaf.map (homOfLE (hVW i)).op).hom a) =
    (X.presheaf.map (homOfLE hi).op).hom ((X.presheaf.map (homOfLE (hVW i)).op).hom b)
  rw [hab i]

private lemma sheaf_glue_opens {X : Scheme.{u}} {ι : Type u} {W : X.Opens} (V : ι → X.Opens)
    (hVW : ∀ i, V i ≤ W) (hcov : W ≤ ⨆ i, V i) (s : ∀ i, Γ(X, V i))
    (hs : ∀ i j,
      (X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op).hom (s i) =
      (X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op).hom (s j)) :
    ∃ a : Γ(X, W), ∀ i, (X.presheaf.map (homOfLE (hVW i)).op).hom a = s i := by
  classical
  let P := X.presheaf ⋙ forget CommRingCat
  let S := coverSieve W V
  have hS := sheaf_type_isSheaf X S (cover_sieve_mem V hcov)
  let fam : S.arrows.FamilyOfElements P := fun _ _ hf =>
    (X.presheaf.map (homOfLE hf.choose_spec).op).hom (s hf.choose)
  have hcompat : fam.Compatible := by
    intro T₁ T₂ T g₁ g₂ f₁ f₂ hf₁ hf₂ _
    let i₁ := hf₁.choose
    let hi₁ : T₁ ≤ V i₁ := hf₁.choose_spec
    let i₂ := hf₂.choose
    let hi₂ : T₂ ≤ V i₂ := hf₂.choose_spec
    have hT12 : T ≤ V i₁ ⊓ V i₂ := le_inf (g₁.le.trans hi₁) (g₂.le.trans hi₂)
    change (X.presheaf.map (homOfLE g₁.le).op).hom ((X.presheaf.map (homOfLE hi₁).op).hom (s i₁)) =
      (X.presheaf.map (homOfLE g₂.le).op).hom ((X.presheaf.map (homOfLE hi₂).op).hom (s i₂))
    rw [presheaf_map_comp_apply g₁.le hi₁, presheaf_map_comp_apply g₂.le hi₂]
    have hl : (X.presheaf.map (homOfLE (g₁.le.trans hi₁)).op).hom (s i₁) =
        (X.presheaf.map (homOfLE hT12).op).hom
          ((X.presheaf.map (homOfLE (inf_le_left : V i₁ ⊓ V i₂ ≤ V i₁)).op).hom (s i₁)) :=
      (presheaf_map_comp_apply hT12 inf_le_left (s i₁)).symm
    have hr : (X.presheaf.map (homOfLE (g₂.le.trans hi₂)).op).hom (s i₂) =
        (X.presheaf.map (homOfLE hT12).op).hom
          ((X.presheaf.map (homOfLE (inf_le_right : V i₁ ⊓ V i₂ ≤ V i₂)).op).hom (s i₂)) :=
      (presheaf_map_comp_apply hT12 inf_le_right (s i₂)).symm
    rw [hl, hr, hs i₁ i₂]
  refine ⟨hS.amalgamate fam hcompat, fun i => ?_⟩
  have hg := hS.valid_glue hcompat (homOfLE (hVW i)) ⟨i, le_rfl⟩
  let j := (⟨i, le_rfl⟩ : ∃ j, V i ≤ V j).choose
  let hj : V i ≤ V j := (⟨i, le_rfl⟩ : ∃ j, V i ≤ V j).choose_spec
  have hji : V i ≤ V j ⊓ V i := le_inf hj le_rfl
  change (X.presheaf.map (homOfLE (hVW i)).op).hom (hS.amalgamate fam hcompat) =
    (X.presheaf.map (homOfLE hj).op).hom (s j) at hg
  rw [hg]
  have hl : (X.presheaf.map (homOfLE hj).op).hom (s j) =
      (X.presheaf.map (homOfLE hji).op).hom
        ((X.presheaf.map (homOfLE (inf_le_left : V j ⊓ V i ≤ V j)).op).hom (s j)) :=
    (presheaf_map_comp_apply hji inf_le_left (s j)).symm
  have hr : s i = (X.presheaf.map (homOfLE hji).op).hom
      ((X.presheaf.map (homOfLE (inf_le_right : V j ⊓ V i ≤ V i)).op).hom (s i)) := by
    rw [presheaf_map_comp_apply]
    change s i = (X.presheaf.map (𝟙 (op (V i)))).hom (s i)
    simp
  rw [hl, hr, hs j i]

private lemma opens_inf_cover {X : Scheme.{u}} {ι : Type u} (W : X.Opens) (U : ι → X.Opens)
    (hcov : ⨆ i, U i = ⊤) : W ≤ ⨆ i, W ⊓ U i := by
  intro x hx
  have hx' : x ∈ ⨆ i, U i := hcov ▸ Set.mem_univ x
  rw [Opens.mem_iSup] at hx'
  obtain ⟨i, hi⟩ := hx'
  rw [Opens.mem_iSup]
  exact ⟨i, hx, hi⟩

private lemma glue_relative_derivation {X B : Scheme.{u}} {f : X ⟶ B} {ι : Type u}
    {W : X.Opens} (V : ι → X.Opens) (hVW : ∀ i, V i ≤ W) (hcov : W ≤ ⨆ i, V i)
    (D : ∀ i, RelativeDerivation f (V i))
    (hD : ∀ i j,
      (D i).restrict (inf_le_left : V i ⊓ V j ≤ V i) =
      (D j).restrict (inf_le_right : V i ⊓ V j ≤ V j)) :
    ∃ D₀ : RelativeDerivation f W, ∀ i, D₀.restrict (hVW i) = D i := by
  classical
  have h_sub_cov : ∀ T : X.Opens, T ≤ W → T ≤ ⨆ i, T ⊓ V i := by
    intro T hTW x hx
    have hx' : x ∈ ⨆ i, V i := hcov (hTW hx)
    rw [Opens.mem_iSup] at hx'
    obtain ⟨i, hi⟩ := hx'
    rw [Opens.mem_iSup]
    exact ⟨i, hx, hi⟩
  have glue_val : ∀ (T : X.Opens) (hTW : T ≤ W) (a : Γ(X, T)),
      ∃ b : Γ(X, T), ∀ i,
        (X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom b =
          (D i).val (T ⊓ V i) inf_le_right ((X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom a) := by
    intro T hTW a
    refine sheaf_glue_opens (fun i => T ⊓ V i) (fun _ => inf_le_left) (h_sub_cov T hTW)
      (fun i => (D i).val (T ⊓ V i) inf_le_right
        ((X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom a)) ?_
    intro i j
    have hij_le : (T ⊓ V i) ⊓ (T ⊓ V j) ≤ V i ⊓ V j :=
      le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    have hl : (X.presheaf.map (homOfLE (inf_le_left : (T ⊓ V i) ⊓ (T ⊓ V j) ≤ T ⊓ V i)).op).hom
        ((D i).val (T ⊓ V i) inf_le_right
          ((X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom a)) =
      ((D i).restrict (inf_le_left : V i ⊓ V j ≤ V i)).val ((T ⊓ V i) ⊓ (T ⊓ V j)) hij_le
        ((X.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : (T ⊓ V i) ⊓ (T ⊓ V j) ≤ T)).op).hom a) := by
      rw [(D i).naturality, presheaf_map_comp_apply]
      rfl
    have hr : (X.presheaf.map (homOfLE (inf_le_right : (T ⊓ V i) ⊓ (T ⊓ V j) ≤ T ⊓ V j)).op).hom
        ((D j).val (T ⊓ V j) inf_le_right
          ((X.presheaf.map (homOfLE (inf_le_left : T ⊓ V j ≤ T)).op).hom a)) =
      ((D j).restrict (inf_le_right : V i ⊓ V j ≤ V j)).val ((T ⊓ V i) ⊓ (T ⊓ V j)) hij_le
        ((X.presheaf.map (homOfLE (inf_le_right.trans inf_le_left : (T ⊓ V i) ⊓ (T ⊓ V j) ≤ T)).op).hom a) := by
      rw [(D j).naturality, presheaf_map_comp_apply]
      rfl
    rw [hl, hr, hD i j]
  let valFun : ∀ (T : X.Opens) (hTW : T ≤ W), Γ(X, T) → Γ(X, T) :=
    fun T hTW a => (glue_val T hTW a).choose
  have hvalFun : ∀ (T : X.Opens) (hTW : T ≤ W) (a : Γ(X, T)) (i : ι),
      (X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom (valFun T hTW a) =
        (D i).val (T ⊓ V i) inf_le_right ((X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom a) :=
    fun T hTW a => (glue_val T hTW a).choose_spec
  let D₀ : RelativeDerivation f W :=
    { val := fun T hTW =>
        { toFun := valFun T hTW
          map_zero' := by
            apply sheaf_sep_opens (fun i => T ⊓ V i) (fun _ => inf_le_left) (h_sub_cov T hTW)
            intro i
            simp only [hvalFun T hTW, map_zero]
          map_add' := fun a b => by
            apply sheaf_sep_opens (fun i => T ⊓ V i) (fun _ => inf_le_left) (h_sub_cov T hTW)
            intro i
            simp only [hvalFun T hTW, map_add] }
      leibniz := fun T hTW a b => by
        apply sheaf_sep_opens (fun i => T ⊓ V i) (fun _ => inf_le_left) (h_sub_cov T hTW)
        intro i
        change (X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom (valFun T hTW (a * b)) =
          (X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom
            (a * valFun T hTW b + valFun T hTW a * b)
        simp only [hvalFun T hTW, map_mul, map_add, (D i).leibniz]
      base_kill := fun T hTW V₀ hTV r => by
        apply sheaf_sep_opens (fun i => T ⊓ V i) (fun _ => inf_le_left) (h_sub_cov T hTW)
        intro i
        change (X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom
          (valFun T hTW ((f.appLE V₀ T hTV).hom r)) = _
        rw [hvalFun T hTW, map_zero]
        have hcomp : (X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom
            ((f.appLE V₀ T hTV).hom r) =
            (f.appLE V₀ (T ⊓ V i) (inf_le_left.trans hTV)).hom r := by
          simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
          exact presheaf_map_comp_apply inf_le_left hTV _
        rw [hcomp, (D i).base_kill]
      naturality := fun T' T hT'T hTW a => by
        apply sheaf_sep_opens (fun i => T' ⊓ V i) (fun _ => inf_le_left) (h_sub_cov T' (hT'T.trans hTW))
        intro i
        change (X.presheaf.map (homOfLE (inf_le_left : T' ⊓ V i ≤ T')).op).hom
            ((X.presheaf.map (homOfLE hT'T).op).hom (valFun T hTW a)) =
          (X.presheaf.map (homOfLE (inf_le_left : T' ⊓ V i ≤ T')).op).hom
            (valFun T' (hT'T.trans hTW) ((X.presheaf.map (homOfLE hT'T).op).hom a))
        rw [hvalFun T' (hT'T.trans hTW), presheaf_map_comp_apply (inf_le_left : T' ⊓ V i ≤ T') hT'T]
        have hinc : T' ⊓ V i ≤ T ⊓ V i := le_inf (inf_le_left.trans hT'T) inf_le_right
        rw [← presheaf_map_comp_apply hinc (inf_le_left : T ⊓ V i ≤ T) (valFun T hTW a),
          hvalFun T hTW, (D i).naturality, presheaf_map_comp_apply, presheaf_map_comp_apply] }
  refine ⟨D₀, fun i => ?_⟩
  refine RelativeDerivation.ext fun T hTV a => ?_
  have hT_eq : T ⊓ V i = T := inf_eq_left.mpr hTV
  have h := hvalFun T (hTV.trans (hVW i)) a i
  have hres : ∀ x : Γ(X, T), (X.presheaf.map (homOfLE (le_of_eq hT_eq.symm)).op).hom
      ((X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom x) = x := by
    intro x
    rw [presheaf_map_comp_apply]
    change (X.presheaf.map (𝟙 (op T))).hom x = x
    simp
  have hl := congrArg (fun z => (X.presheaf.map (homOfLE (le_of_eq hT_eq.symm)).op).hom z) h
  rw [hres, (D i).naturality, presheaf_map_comp_apply] at hl
  have hres2 : (X.presheaf.map (homOfLE ((le_of_eq hT_eq.symm).trans inf_le_left)).op).hom a = a := by
    change (X.presheaf.map (𝟙 (op T))).hom a = a
    simp
  rw [hres2] at hl
  exact hl

private theorem local_to_global_scheme_levi_civita {X B : Scheme.{u}} (f : X ⟶ B)
    (g : SchemeMetric f) (hloc : g.IsLocallyNonDegenerateWithHalf) :
    IsUnit (2 : Γ(X, ⊤)) ∧ g.IsNonDegenerate ∧
      ∃! conn : SchemeConnection f, SchemeIsTorsionFree conn ∧ SchemeIsMetricCompatible conn g := by
  obtain ⟨ι, U, hcov, h2_loc, hg_loc⟩ := hloc
  have h2_glob : IsUnit (2 : Γ(X, ⊤)) := by
    let invs : ∀ i, Γ(X, U i) := fun i => ↑(h2_loc i).unit⁻¹
    have hinvs : ∀ i j,
        (X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op).hom (invs i) =
        (X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op).hom (invs j) := by
      intro i j
      set a := (X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op).hom (invs i)
      set b := (X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op).hom (invs j)
      have ha_loc : invs i * (2 : Γ(X, U i)) = 1 := by
        simp [invs]
      have ha : a * 2 = 1 := by
        have h := congrArg (fun z => (X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op).hom z) ha_loc
        simpa [a, map_mul, map_ofNat, map_one] using h
      have hb_loc : (2 : Γ(X, U j)) * invs j = 1 := by
        simp [invs]
      have hb : 2 * b = 1 := by
        have h := congrArg (fun z => (X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op).hom z) hb_loc
        simpa [b, map_mul, map_ofNat, map_one] using h
      calc a = a * (2 * b) := by rw [hb, mul_one]
      _ = (a * 2) * b := by rw [mul_assoc]
      _ = b := by rw [ha, one_mul]
    obtain ⟨inv_glob, hinv_glob⟩ := sheaf_glue_opens U (fun _ => le_top) hcov.symm.le invs hinvs
    refine isUnit_iff_exists_inv.mpr ⟨inv_glob, ?_⟩
    apply sheaf_sep_opens U (fun _ => le_top) hcov.symm.le
    intro i
    rw [map_mul, map_ofNat, map_one, hinv_glob i]
    simp [invs]
  have hg_glob : g.IsNonDegenerate := by
    intro W
    let V : ι → X.Opens := fun i => W ⊓ U i
    have hVW : ∀ i, V i ≤ W := fun _ => inf_le_left
    have hVcov : W ≤ ⨆ i, V i := opens_inf_cover W U hcov
    have h_sep_D : ∀ D₁ D₂ : RelativeDerivation f W,
        (∀ i, D₁.restrict (hVW i) = D₂.restrict (hVW i)) → D₁ = D₂ := by
      intro D₁ D₂ hD
      refine RelativeDerivation.ext fun T hTW a => ?_
      apply sheaf_sep_opens (fun i => T ⊓ V i) (fun _ => inf_le_left)
      · intro x hx
        have hx' := hVcov (hTW hx)
        rw [Opens.mem_iSup] at hx'
        obtain ⟨i, hi⟩ := hx'
        rw [Opens.mem_iSup]
        exact ⟨i, hx, hi⟩
      · intro i
        rw [D₁.naturality (T ⊓ V i) T inf_le_left hTW a,
          D₂.naturality (T ⊓ V i) T inf_le_left hTW a]
        have hi := congrArg (fun D : RelativeDerivation f (V i) => D.val (T ⊓ V i) inf_le_right
          ((X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom a)) (hD i)
        exact hi
    constructor
    · intro D₁ D₂ h
      apply h_sep_D D₁ D₂
      intro i
      apply (hg_loc i (V i) inf_le_right).1
      refine SheafLinearFunctional.ext fun T hTV Z => ?_
      exact congrArg (fun α : SheafLinearFunctional f W => α.app T (hTV.trans (hVW i)) Z) h
    · intro α
      let α_res : ∀ i, SheafLinearFunctional f (V i) := fun i =>
        { app := fun T hTV => α.app T (hTV.trans (hVW i))
          natural := fun T' T hT'T hTV Z => α.natural T' T hT'T (hTV.trans (hVW i)) Z }
      let D_loc : ∀ i, RelativeDerivation f (V i) := fun i =>
        Function.surjInv (hg_loc i (V i) inf_le_right).2 (α_res i)
      have hD_spec : ∀ i, g.musical (V i) (D_loc i) = α_res i := fun i =>
        Function.surjInv_eq (hg_loc i (V i) inf_le_right).2 (α_res i)
      have hD_compat : ∀ i j,
          (D_loc i).restrict (inf_le_left : V i ⊓ V j ≤ V i) =
          (D_loc j).restrict (inf_le_right : V i ⊓ V j ≤ V j) := by
        intro i j
        apply (hg_loc i (V i ⊓ V j) (inf_le_left.trans inf_le_right)).1
        refine SheafLinearFunctional.ext fun T hT Z => ?_
        have hl := congrArg (fun β : SheafLinearFunctional f (V i) =>
          β.app T (hT.trans inf_le_left) Z) (hD_spec i)
        have hr := congrArg (fun β : SheafLinearFunctional f (V j) =>
          β.app T (hT.trans inf_le_right) Z) (hD_spec j)
        exact hl.trans hr.symm
      obtain ⟨D₀, hD₀⟩ := glue_relative_derivation V hVW hVcov D_loc hD_compat
      refine ⟨D₀, ?_⟩
      refine SheafLinearFunctional.ext fun T hTW Z => ?_
      apply sheaf_sep_opens (fun i => T ⊓ V i) (fun _ => inf_le_left)
      · intro x hx
        have hx' := hVcov (hTW hx)
        rw [Opens.mem_iSup] at hx'
        obtain ⟨i, hi⟩ := hx'
        rw [Opens.mem_iSup]
        exact ⟨i, hx, hi⟩
      · intro i
        change (X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom
            (g.pair T (D₀.restrict hTW) Z) =
          (X.presheaf.map (homOfLE (inf_le_left : T ⊓ V i ≤ T)).op).hom (α.app T hTW Z)
        rw [g.natural, α.natural]
        have hi := congrArg (fun β : SheafLinearFunctional f (V i) =>
          β.app (T ⊓ V i) inf_le_right (Z.restrict inf_le_left)) (hD_spec i)
        change g.pair (T ⊓ V i) ((D_loc i).restrict inf_le_right) (Z.restrict inf_le_left) =
          α.app (T ⊓ V i) (inf_le_right.trans (hVW i)) (Z.restrict inf_le_left) at hi
        rw [← hD₀ i] at hi
        exact hi
  exact ⟨h2_glob, hg_glob, scheme_levi_civita f g h2_glob hg_glob⟩

end SchemeHelpers

end OMA.S_mo_349688

open OMA.S_mo_349688

theorem OMA.solution : type_of% @OMA.S_mo_349688.main := by
  refine ⟨alg_finite_derivation, alg_levi_civita, ?_, curved_poly_example,
    syzygy_obstruction_example, degenerate_counterexamples, char2_counterexamples,
    scheme_levi_civita, ?_, local_to_global_scheme_levi_civita⟩
  · intro k S _ hk _ _ g hg
    have hu : IsUnit (2 : S) := by
      have h := (Ne.isUnit hk).map (algebraMap k S)
      simpa [map_ofNat] using h
    exact alg_levi_civita k S hu g hg
  · intro k _ hk X f g hg
    exact scheme_levi_civita f g (field_scheme_isUnit_two k hk f) hg
