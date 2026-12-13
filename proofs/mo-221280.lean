import OMAStatements.S_mo_221280

open Set
open scoped Topology


namespace Production41

open OMA.S_mo_221280 Polynomial

/-- Evaluation of the algebraic X derivative in the nested representation. -/
noncomputable def dx (p : Poly) (z : Plane) : ℝ := atPoint p.derivative z

/-- Evaluation of the algebraic Y derivative, obtained by substituting X first. -/
noncomputable def dy (p : Poly) (z : Plane) : ℝ :=
  (p.eval (Polynomial.C z.1)).derivative.eval z.2

theorem atPoint_swap (p : Poly) (x y : ℝ) :
    atPoint p (x, y) = (p.eval (Polynomial.C x)).eval y := by
  simpa [atPoint] using
    (Polynomial.eval_map_apply (p := p) (Polynomial.evalRingHom y) (Polynomial.C x))

theorem atPoint_hasDerivAt_x (p : Poly) (z : Plane) :
    HasDerivAt (fun x => atPoint p (x, z.2)) (dx p z) z.1 := by
  simpa only [dx, atPoint, Polynomial.derivative_map] using
    ((p.map (Polynomial.evalRingHom z.2)).hasDerivAt z.1)

theorem atPoint_hasDerivAt_y (p : Poly) (z : Plane) :
    HasDerivAt (fun y => atPoint p (z.1, y)) (dy p z) z.2 := by
  simp only [atPoint_swap, dy]
  exact (p.eval (Polynomial.C z.1)).hasDerivAt z.2

noncomputable def ratDx (u : OMA.S_mo_221280.Rat) (z : Plane) : ℝ :=
  (dx u.num z * atPoint u.den z - atPoint u.num z * dx u.den z) / atPoint u.den z ^ 2

noncomputable def ratDy (u : OMA.S_mo_221280.Rat) (z : Plane) : ℝ :=
  (dy u.num z * atPoint u.den z - atPoint u.num z * dy u.den z) / atPoint u.den z ^ 2

theorem rat_hasDerivAt_x (u : OMA.S_mo_221280.Rat) (z : Plane) (hu : u.regular z) :
    HasDerivAt (fun x => u.eval (x, z.2)) (ratDx u z) z.1 :=
  (atPoint_hasDerivAt_x u.num z).div (atPoint_hasDerivAt_x u.den z) hu

theorem rat_hasDerivAt_y (u : OMA.S_mo_221280.Rat) (z : Plane) (hu : u.regular z) :
    HasDerivAt (fun y => u.eval (z.1, y)) (ratDy u z) z.2 :=
  (atPoint_hasDerivAt_y u.num z).div (atPoint_hasDerivAt_y u.den z) hu

private theorem coord_columns (u v : OMA.S_mo_221280.Rat) (z : Plane) (hu : u.regular z) (hv : v.regular z)
    (L : Plane →L[ℝ] Plane) (hL : HasFDerivAt (coords u v) L z) :
    L (1, 0) = (ratDx u z, ratDx v z) ∧ L (0, 1) = (ratDy u z, ratDy v z) := by
  have hx : HasDerivAt (fun t : ℝ => (t, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hy : HasDerivAt (fun t : ℝ => (z.1, t)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have hcz : HasDerivAt (fun t => coords u v (t, z.2)) (L (1, 0)) z.1 :=
    HasFDerivAt.comp_hasDerivAt_of_eq z.1 hL hx (Prod.eta z).symm
  have hcy : HasDerivAt (fun t => coords u v (z.1, t)) (L (0, 1)) z.2 :=
    HasFDerivAt.comp_hasDerivAt_of_eq z.2 hL hy (Prod.eta z).symm
  exact ⟨hcz.unique ((rat_hasDerivAt_x u z hu).prodMk (rat_hasDerivAt_x v z hv)),
    hcy.unique ((rat_hasDerivAt_y u z hu).prodMk (rat_hasDerivAt_y v z hv))⟩

private theorem determinant_of_columns_ne (L : Plane ≃L[ℝ] Plane) :
    (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 ≠ 0 := by
  let a := (L (1, 0)).1
  let b := (L (0, 1)).1
  let c := (L (1, 0)).2
  let d := (L (0, 1)).2
  change a * d - b * c ≠ 0
  have image (x y : ℝ) : L (x, y) = (x*a + y*b, x*c + y*d) := by
    have h : ((x, y) : Plane) = x • ((1, 0) : Plane) + y • ((0, 1) : Plane) := by
      ext <;> simp
    rw [h, map_add, map_smul, map_smul]
    rfl
  intro hs
  have hz : L (-b, a) = 0 := by
    rw [image]
    apply Prod.ext
    · change -b*a + a*b = 0
      ring
    · change -b*c + a*d = 0
      linear_combination hs
  have hab := L.injective (show L (-b, a) = L (0, 0) by simpa using hz)
  have ha : a = 0 := congrArg Prod.snd hab
  have hb : b = 0 := neg_eq_zero.mp (congrArg Prod.fst hab)
  have hz₂ : L (-d, c) = 0 := by
    rw [image, ha, hb]
    apply Prod.ext
    · simp
    · change -d*c + c*d = 0
      ring
  have hcd := L.injective (show L (-d, c) = L (0, 0) by simpa using hz₂)
  have hc : c = 0 := congrArg Prod.snd hcd
  have he := L.injective (show L (1, 0) = L (0, 0) by simp [image, ha, hb, hc])
  exact one_ne_zero (congrArg Prod.fst he : (1 : ℝ) = 0)

/-- The rows of the cleared graph relations are differentiated holding U,V fixed.
The last two entries are the X and Y derivatives of T·Q₁·Q₂ at T = 1/(Q₁Q₂). -/
noncomputable def graphJacobian (u v : OMA.S_mo_221280.Rat) (z : Plane) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u.eval z * dx u.den z - dx u.num z, u.eval z * dy u.den z - dy u.num z, 0;
     v.eval z * dx v.den z - dx v.num z, v.eval z * dy v.den z - dy v.num z, 0;
     (dx u.den z * atPoint v.den z + atPoint u.den z * dx v.den z) /
       (atPoint u.den z * atPoint v.den z),
     (dy u.den z * atPoint v.den z + atPoint u.den z * dy v.den z) /
       (atPoint u.den z * atPoint v.den z), atPoint u.den z * atPoint v.den z]

theorem registered_jacobian_ne_zero (u v : OMA.S_mo_221280.Rat) (z : Plane)
    (hu : u.regular z) (hv : v.regular z) (L : Plane ≃L[ℝ] Plane)
    (hL : HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z) :
    (graphJacobian u v z).det ≠ 0 := by
  have huc (f : Poly → Plane → ℝ) :
      u.eval z * f u.den z - f u.num z =
        -atPoint u.den z *
          ((f u.num z * atPoint u.den z - atPoint u.num z * f u.den z) /
            atPoint u.den z ^ 2) := by
    have hne : atPoint u.den z ≠ 0 := hu
    unfold OMA.S_mo_221280.Rat.eval
    field_simp
    <;> ring
  have hvc (f : Poly → Plane → ℝ) :
      v.eval z * f v.den z - f v.num z =
        -atPoint v.den z *
          ((f v.num z * atPoint v.den z - atPoint v.num z * f v.den z) /
            atPoint v.den z ^ 2) := by
    have hne : atPoint v.den z ≠ 0 := hv
    unfold OMA.S_mo_221280.Rat.eval
    field_simp
    <;> ring
  have hdet := determinant_of_columns_ne L
  obtain ⟨hx, hy⟩ := coord_columns u v z hu hv L hL
  change (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 ≠ 0 at hdet
  change L (1, 0) = (ratDx u z, ratDx v z) at hx
  change L (0, 1) = (ratDy u z, ratDy v z) at hy
  rw [hx, hy] at hdet
  have heq :
      (graphJacobian u v z).det =
        (atPoint u.den z * atPoint v.den z) ^ 2 *
          (ratDx u z * ratDy v z - ratDy u z * ratDx v z) := by
    rw [Matrix.det_fin_three]
    simp [graphJacobian, huc dx, huc dy, hvc dx, hvc dy, ratDx, ratDy]
    ring
  rw [heq]
  exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hu hv)) hdet


end Production41

namespace Production41

open OMA.S_mo_221280

private noncomputable def innerPolynomial : Polynomial ℝ →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

noncomputable def encodeNested : Poly →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom innerPolynomial (MvPolynomial.X 0)

private theorem inner_eval (p : Polynomial ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (innerPolynomial p) = p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [innerPolynomial, Polynomial.eval₂_monomial]

theorem encodeNested_eval (p : Poly) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (encodeNested p) = atPoint p (x, y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, atPoint]
  | monomial n a => simp [encodeNested, Polynomial.eval₂_monomial, inner_eval, atPoint]

private theorem eval_axis_hasDerivAt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ)
    (j : Fin n) :
    HasDerivAt (fun t => MvPolynomial.eval (Function.update z j t) p)
      (MvPolynomial.eval z (MvPolynomial.pderiv j p)) (z j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using (hasDerivAt_const (z j) a)
  | add p q hp hq =>
    simpa [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    by_cases h : i = j
    · subst i
      simpa [map_mul, MvPolynomial.pderiv_mul, Pi.mul_def, mul_comm, add_comm] using
        (hp.mul (hasDerivAt_id' (z j)))
    · simpa [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne h,
        Function.update_of_ne h, Pi.mul_def, mul_comm] using (hp.mul (hasDerivAt_const (z j) (z i)))

theorem encodeNested_pderiv_x (p : Poly) (z : Plane) :
    MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 (encodeNested p)) = dx p z := by
  have h : ∀ t : ℝ, Function.update ![z.1, z.2] (0 : Fin 2) t = ![t, z.2] := by
    intro t
    funext j
    fin_cases j <;> simp
  have he := eval_axis_hasDerivAt (encodeNested p) ![z.1, z.2] 0
  simp only [h, encodeNested_eval, Matrix.cons_val_zero] at he
  exact he.unique (atPoint_hasDerivAt_x p z)

theorem encodeNested_pderiv_y (p : Poly) (z : Plane) :
    MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 (encodeNested p)) = dy p z := by
  have h : ∀ t : ℝ, Function.update ![z.1, z.2] (1 : Fin 2) t = ![z.1, t] := by
    intro t
    funext j
    fin_cases j <;> simp
  have he := eval_axis_hasDerivAt (encodeNested p) ![z.1, z.2] 1
  simp only [h, encodeNested_eval, Matrix.cons_val_one, Matrix.cons_val_zero] at he
  exact he.unique (atPoint_hasDerivAt_y p z)


end Production41

namespace Production41

open OMA.S_mo_221280 MvPolynomial

noncomputable def liftNested (p : Poly) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.rename Fin.castSucc (encodeNested p)

noncomputable def graphSpecialization (u v : OMA.S_mo_221280.Rat) (z : Plane) : Fin 3 → ℝ :=
  ![z.1, z.2, 1 / (atPoint u.den z * atPoint v.den z)]

/-- Equations over the target coordinates specialized to the target real point.
Partial derivatives are taken only in source X,Y and the reciprocal variable. -/
noncomputable def graphEquationsAt (u v : OMA.S_mo_221280.Rat) (z : Plane) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![C (u.eval z) * liftNested u.den - liftNested u.num,
    C (v.eval z) * liftNested v.den - liftNested v.num,
    X 2 * (liftNested u.den * liftNested v.den) - 1]

private theorem specialize_restrict (u v : OMA.S_mo_221280.Rat) (z : Plane) :
    graphSpecialization u v z ∘ Fin.castSucc = ![z.1, z.2] := by
  funext i
  fin_cases i <;> rfl

private theorem liftNested_eval (u v : OMA.S_mo_221280.Rat) (z : Plane) (p : Poly) :
    eval (graphSpecialization u v z) (liftNested p) = atPoint p z := by
  rw [liftNested, eval_rename, specialize_restrict, encodeNested_eval]

private theorem liftNested_pderiv_zero (u v : OMA.S_mo_221280.Rat) (z : Plane) (p : Poly) :
    eval (graphSpecialization u v z) (pderiv 0 (liftNested p)) = dx p z := by
  change eval (graphSpecialization u v z) (pderiv ((0 : Fin 2).castSucc) (liftNested p)) = _
  rw [liftNested, pderiv_rename (Fin.castSucc_injective 2), eval_rename,
    specialize_restrict, encodeNested_pderiv_x]

private theorem liftNested_pderiv_one (u v : OMA.S_mo_221280.Rat) (z : Plane) (p : Poly) :
    eval (graphSpecialization u v z) (pderiv 1 (liftNested p)) = dy p z := by
  change eval (graphSpecialization u v z) (pderiv ((1 : Fin 2).castSucc) (liftNested p)) = _
  rw [liftNested, pderiv_rename (Fin.castSucc_injective 2), eval_rename,
    specialize_restrict, encodeNested_pderiv_y]

private theorem liftNested_pderiv_two (p : Poly) : pderiv (2 : Fin 3) (liftNested p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i, -, hi⟩ := mem_vars_rename Fin.castSucc (encodeNested p) h
  have hi2 : i.val = 2 := calc
    _ = i.castSucc.val := rfl
    _ = (2 : Fin 3).val := congrArg Fin.val hi
    _ = 2 := rfl
  exact (Nat.ne_of_lt i.isLt) hi2

@[simp] private theorem graphSpecialization_two (u v : OMA.S_mo_221280.Rat) (z : Plane) :
    graphSpecialization u v z 2 = 1 / (atPoint u.den z * atPoint v.den z) := rfl

theorem graph_eq_zero_at_point (u v : OMA.S_mo_221280.Rat) (z : Plane)
    (hu : u.regular z) (hv : v.regular z) (i : Fin 3) :
    eval (graphSpecialization u v z) (graphEquationsAt u v z i) = 0 := by
  have hU : atPoint u.den z ≠ 0 := hu
  have hV : atPoint v.den z ≠ 0 := hv
  fin_cases i <;>
    simp [graphEquationsAt, liftNested_eval, OMA.S_mo_221280.Rat.eval,
      hU, hV] <;> field_simp <;> ring

theorem graph_formalJacobian_at_point (u v : OMA.S_mo_221280.Rat) (z : Plane) :
    (fun i j : Fin 3 => eval (graphSpecialization u v z) (pderiv j (graphEquationsAt u v z i))
      : Matrix (Fin 3) (Fin 3) ℝ) = graphJacobian u v z := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphEquationsAt, graphJacobian, pderiv_mul, pderiv_X,
      liftNested_eval, liftNested_pderiv_zero, liftNested_pderiv_one, liftNested_pderiv_two,
      div_eq_mul_inv, mul_comm] <;> ring_nf <;> simp

theorem graph_formalJacobian_det_ne_zero (u v : OMA.S_mo_221280.Rat) (z : Plane)
    (hu : u.regular z) (hv : v.regular z) (L : Plane ≃L[ℝ] Plane)
    (hL : HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z) :
    (Matrix.det (fun i j : Fin 3 =>
          eval (graphSpecialization u v z) (pderiv j (graphEquationsAt u v z i)))) ≠ 0 := by
  rw [graph_formalJacobian_at_point]
  exact registered_jacobian_ne_zero u v z hu hv L hL


end Production41

namespace Production41

open Algebra

noncomputable section

variable {R : Type*} [CommRing R]

abbrev EquationsRing (f : Fin 3 → MvPolynomial (Fin 3) R) :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span (Set.range f)

noncomputable def equationsPresentation (f : Fin 3 → MvPolynomial (Fin 3) R) :
    PreSubmersivePresentation R (EquationsRing f) (Fin 3) (Fin 3) :=
  PreSubmersivePresentation.naive id Function.injective_id

abbrev JacobianOpen (f : Fin 3 → MvPolynomial (Fin 3) R) :=
  Localization.Away (equationsPresentation f).jacobian

/-- A square presentation is standard smooth on its Jacobian principal open. -/
noncomputable def equationsJacobianOpenPresentation (f : Fin 3 → MvPolynomial (Fin 3) R) :
    SubmersivePresentation R (JacobianOpen f) (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) where
  toPreSubmersivePresentation :=
    (PreSubmersivePresentation.localizationAway (JacobianOpen f) (equationsPresentation f).jacobian).comp
      (equationsPresentation f)
  jacobian_isUnit := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.smul_def, PreSubmersivePresentation.localizationAway_jacobian]
    exact (IsLocalization.Away.algebraMap_isUnit (equationsPresentation f).jacobian).mul
      (IsLocalization.Away.algebraMap_isUnit (equationsPresentation f).jacobian)

theorem equationsJacobianOpen_flat (f : Fin 3 → MvPolynomial (Fin 3) R) :
    Module.Flat R (JacobianOpen f) := by
  letI : IsStandardSmooth R (JacobianOpen f) :=
    (equationsJacobianOpenPresentation f).isStandardSmooth
  infer_instance

variable {k : Type*} [CommRing k]
open MvPolynomial

/-- The determinant computed by the quotient presentation evaluates to
the transpose of the ordinary relation-row Jacobian. -/
theorem equationsJacobian_eval (f : Fin 3 → MvPolynomial (Fin 3) R)
    (ev : EquationsRing f →+* k) :
    ev (equationsPresentation f).jacobian =
      (Matrix.det (fun i j : Fin 3 =>
        ev (Ideal.Quotient.mk (Ideal.span (Set.range f)) (pderiv j (f i))))) := by
  let P := equationsPresentation f
  change ev P.jacobian = _
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, RingHom.map_det, RingHom.map_det]
  rw [← Matrix.det_transpose]
  congr 1
  funext i j
  change ev ((algebraMap P.Ring (EquationsRing f)) (P.jacobiMatrix j i)) = _
  rw [PreSubmersivePresentation.jacobiMatrix_apply]
  rfl


end

end Production41

namespace Production41

open OMA.S_mo_221280 MvPolynomial

abbrev TargetPoly := MvPolynomial (Fin 2) ℝ

private noncomputable def baseAt (u v : OMA.S_mo_221280.Rat) (z : Plane) :
    TargetPoly →+* ℝ := eval ![u.eval z, v.eval z]

private noncomputable def targetConst : ℝ →+* TargetPoly := C

private noncomputable def extendCoefficients (p : Poly) :
    MvPolynomial (Fin 3) TargetPoly := map targetConst (liftNested p)

noncomputable def unspecializedGraphEquations (u v : OMA.S_mo_221280.Rat) :
    Fin 3 → MvPolynomial (Fin 3) TargetPoly :=
  ![C (X (0 : Fin 2) : TargetPoly) * extendCoefficients u.den - extendCoefficients u.num,
    C (X (1 : Fin 2) : TargetPoly) * extendCoefficients v.den - extendCoefficients v.num,
    X 2 * (extendCoefficients u.den * extendCoefficients v.den) - 1]

private theorem baseAt_targetConst (u v : OMA.S_mo_221280.Rat) (z : Plane) :
    (baseAt u v z).comp targetConst = RingHom.id ℝ := by
  ext x
  simp [baseAt, targetConst]

private theorem extended_specializes (u v : OMA.S_mo_221280.Rat) (z : Plane) (p : Poly) :
    map (baseAt u v z) (extendCoefficients p) = liftNested p := by
  rw [extendCoefficients, map_map, baseAt_targetConst, map_id]

theorem graph_equations_specialize (u v : OMA.S_mo_221280.Rat) (z : Plane) (i : Fin 3) :
    map (baseAt u v z) (unspecializedGraphEquations u v i) = graphEquationsAt u v z i := by
  have h0 : baseAt u v z (X 0) = u.eval z := by simp [baseAt]
  have h1 : baseAt u v z (X 1) = v.eval z := by simp [baseAt]
  fin_cases i <;> simp [unspecializedGraphEquations, graphEquationsAt,
    extended_specializes, h0, h1]

private noncomputable def fullGraphEval (u v : OMA.S_mo_221280.Rat) (z : Plane) :
    MvPolynomial (Fin 3) TargetPoly →+* ℝ :=
  (eval (graphSpecialization u v z)).comp (map (baseAt u v z))

noncomputable def graphRealPoint (u v : OMA.S_mo_221280.Rat) (z : Plane)
    (hu : u.regular z) (hv : v.regular z) : EquationsRing (unspecializedGraphEquations u v) →+* ℝ := by
  apply Ideal.Quotient.lift _ (fullGraphEval u v z)
  have h : Ideal.span (Set.range (unspecializedGraphEquations u v)) ≤
      RingHom.ker (fullGraphEval u v z) := by
    rw [Ideal.span_le]
    rintro p ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [fullGraphEval, RingHom.comp_apply, graph_equations_specialize]
    exact graph_eq_zero_at_point u v z hu hv i
  exact fun p hp => RingHom.mem_ker.mp (h hp)

theorem registered_graph_point_in_smooth_open (u v : OMA.S_mo_221280.Rat) (z : Plane)
    (hu : u.regular z) (hv : v.regular z) (L : Plane ≃L[ℝ] Plane)
    (hL : HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z) :
    graphRealPoint u v z hu hv (equationsPresentation (unspecializedGraphEquations u v)).jacobian ≠ 0 := by
  rw [equationsJacobian_eval]
  convert graph_formalJacobian_det_ne_zero u v z hu hv L hL using 2
  congr 1
  funext i j
  simp only [graphRealPoint, Ideal.Quotient.lift_mk, fullGraphEval, RingHom.comp_apply,
    ← pderiv_map, graph_equations_specialize]


end Production41

namespace Production41

noncomputable section

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Coefficients are source polynomials. The variables are the two target
coordinates and the reciprocal of the product of the source denominators. -/
def graphRelations (a b p q : R) : Fin 3 → MvPolynomial (Fin 3) R :=
  ![X 0 * C a - C p, X 1 * C b - C q, X 2 * C (a * b) - 1]

def graphIdeal (a b p q : R) : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span (Set.range (graphRelations a b p q))

abbrev GraphRing (a b p q : R) := MvPolynomial (Fin 3) R ⧸ graphIdeal a b p q

abbrev graphMk (a b p q : R) := Ideal.Quotient.mk (graphIdeal a b p q)

abbrev graphScalar (a b p q : R) : R →+* GraphRing a b p q :=
  (graphMk a b p q).comp C

abbrev graphVar (a b p q : R) (i : Fin 3) : GraphRing a b p q :=
  graphMk a b p q (X i)

variable (a b p q : R)

theorem graph_var_zero : graphVar a b p q 0 * graphScalar a b p q a =
    graphScalar a b p q p := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self (0 : Fin 3)) :
      graphRelations a b p q 0 ∈ graphIdeal a b p q)
  change graphMk a b p q (X 0 * C a - C p) = 0 at h
  rw [map_sub, map_mul] at h
  exact sub_eq_zero.mp h

theorem graph_var_one : graphVar a b p q 1 * graphScalar a b p q b =
    graphScalar a b p q q := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self (1 : Fin 3)) :
      graphRelations a b p q 1 ∈ graphIdeal a b p q)
  change graphMk a b p q (X 1 * C b - C q) = 0 at h
  rw [map_sub, map_mul] at h
  exact sub_eq_zero.mp h

theorem graph_var_two : graphVar a b p q 2 * graphScalar a b p q (a * b) = 1 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self (2 : Fin 3)) :
      graphRelations a b p q 2 ∈ graphIdeal a b p q)
  change graphMk a b p q (X 2 * C (a * b) - 1) = 0 at h
  rw [map_sub, map_mul, map_one] at h
  exact sub_eq_zero.mp h

theorem graph_scalar_unit : IsUnit (graphScalar a b p q (a * b)) :=
  isUnit_iff_exists_inv.mpr ⟨graphVar a b p q 2, by rw [mul_comm, graph_var_two]⟩

noncomputable def graphFromAway : Localization.Away (a * b) →+* GraphRing a b p q :=
  IsLocalization.Away.lift (a * b) (graph_scalar_unit a b p q)

abbrev toLoc : R →+* Localization.Away (a * b) := algebraMap R _

noncomputable def awayVals : Fin 3 → Localization.Away (a * b) :=
  ![toLoc a b p * toLoc a b b * IsLocalization.Away.invSelf (a * b),
    toLoc a b q * toLoc a b a * IsLocalization.Away.invSelf (a * b),
    IsLocalization.Away.invSelf (a * b)]

noncomputable def graphEval : MvPolynomial (Fin 3) R →+* Localization.Away (a * b) :=
  MvPolynomial.eval₂Hom (toLoc a b) (awayVals a b p q)

theorem graph_eval_ideal_le : graphIdeal a b p q ≤ RingHom.ker (graphEval a b p q) := by
  rw [graphIdeal, Ideal.span_le]
  rintro w ⟨i, rfl⟩
  apply RingHom.mem_ker.mpr
  have h : toLoc a b a * toLoc a b b *
      (IsLocalization.Away.invSelf (a * b) : Localization.Away (a * b)) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf]
  fin_cases i
  · change graphEval a b p q (X 0 * C a - C p) = 0
    rw [map_sub, map_mul]
    simp only [graphEval, eval₂Hom_X', eval₂Hom_C]
    change (awayVals a b p q 0) * toLoc a b a - toLoc a b p = 0
    apply sub_eq_zero.mpr
    calc
      _ = toLoc a b p * (toLoc a b a * toLoc a b b * IsLocalization.Away.invSelf (a * b)) := by dsimp [awayVals]; ring
      _ = _ := by rw [h, mul_one]
  · change graphEval a b p q (X 1 * C b - C q) = 0
    rw [map_sub, map_mul]
    simp only [graphEval, eval₂Hom_X', eval₂Hom_C]
    change (awayVals a b p q 1) * toLoc a b b - toLoc a b q = 0
    apply sub_eq_zero.mpr
    calc
      _ = toLoc a b q * (toLoc a b a * toLoc a b b * IsLocalization.Away.invSelf (a * b)) := by dsimp [awayVals]; ring
      _ = _ := by rw [h, mul_one]
  · change graphEval a b p q (X 2 * C (a * b) - 1) = 0
    rw [map_sub, map_mul, map_one]
    simp only [graphEval, eval₂Hom_X', eval₂Hom_C]
    change (awayVals a b p q 2) * toLoc a b (a * b) - 1 = 0
    apply sub_eq_zero.mpr
    rw [map_mul]
    calc
      _ = toLoc a b a * toLoc a b b * IsLocalization.Away.invSelf (a * b) := by dsimp [awayVals]; ring
      _ = 1 := h

noncomputable def graphToAway : GraphRing a b p q →+* Localization.Away (a * b) :=
  Ideal.Quotient.lift (graphIdeal a b p q) (graphEval a b p q)
    (fun _ h => RingHom.mem_ker.mp (graph_eval_ideal_le a b p q h))

@[simp] theorem graph_toAway_var (i : Fin 3) :
    graphToAway a b p q (graphVar a b p q i) = awayVals a b p q i := by
  simp [graphToAway, graphEval, graphVar]

theorem graph_fromAway_scalar (x : R) :
    graphFromAway a b p q (toLoc a b x) = graphScalar a b p q x :=
  IsLocalization.Away.lift_eq _ _ _

theorem graph_fromAway_reciprocal :
    graphFromAway a b p q (IsLocalization.Away.invSelf (a * b)) = graphVar a b p q 2 := by
  have h := congrArg (graphFromAway a b p q)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (a * b)) (a * b))
  rw [map_mul, map_one, graph_fromAway_scalar] at h
  exact (graph_scalar_unit a b p q).mul_left_cancel
    (h.trans (by rw [mul_comm, graph_var_two]))

theorem graph_fromAway_toAway : (graphFromAway a b p q).comp (graphToAway a b p q) =
    RingHom.id (GraphRing a b p q) := by
  have hgen : ((graphFromAway a b p q).comp (graphToAway a b p q)).comp (graphMk a b p q) =
      graphMk a b p q := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [graphToAway, graphEval, graph_fromAway_scalar, RingHom.comp_apply]
    · intro i
      change graphFromAway a b p q (graphToAway a b p q (graphVar a b p q i)) =
        graphVar a b p q i
      rw [graph_toAway_var]
      have hu := graph_var_zero a b p q
      have hv := graph_var_one a b p q
      have ht := graph_var_two a b p q
      fin_cases i
      · change graphFromAway a b p q (toLoc a b p * toLoc a b b *
          IsLocalization.Away.invSelf (a * b)) = graphVar a b p q 0
        rw [map_mul, map_mul, graph_fromAway_scalar, graph_fromAway_scalar,
          graph_fromAway_reciprocal, ← hu]
        calc
          _ = graphVar a b p q 0 * (graphVar a b p q 2 * graphScalar a b p q (a * b)) := by
            simp only [map_mul]; ring
          _ = _ := by rw [ht, mul_one]
      · change graphFromAway a b p q (toLoc a b q * toLoc a b a *
          IsLocalization.Away.invSelf (a * b)) = graphVar a b p q 1
        rw [map_mul, map_mul, graph_fromAway_scalar, graph_fromAway_scalar,
          graph_fromAway_reciprocal, ← hv]
        calc
          _ = graphVar a b p q 1 * (graphVar a b p q 2 * graphScalar a b p q (a * b)) := by
            simp only [map_mul]; ring
          _ = _ := by rw [ht, mul_one]
      · exact graph_fromAway_reciprocal a b p q
  apply RingHom.ext
  intro w
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact RingHom.congr_fun hgen x

theorem graph_toAway_fromAway : (graphToAway a b p q).comp (graphFromAway a b p q) =
    RingHom.id (Localization.Away (a * b)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (a * b))
  ext x
  simp [RingHom.comp_apply, graph_fromAway_scalar, graphToAway, graphEval]

noncomputable def graphAwayEquiv : GraphRing a b p q ≃+* Localization.Away (a * b) :=
  RingEquiv.ofRingHom (graphToAway a b p q) (graphFromAway a b p q)
    (graph_toAway_fromAway a b p q) (graph_fromAway_toAway a b p q)


end

end Production41

namespace Production41

open MvPolynomial

private def swapLabelsFn : Fin 3 ⊕ Fin 2 → Fin 3 ⊕ Fin 2
  | .inl i => ![Sum.inr 0, Sum.inr 1, Sum.inl 2] i
  | .inr i => ![Sum.inl 0, Sum.inl 1] i

private def swapLabels : Fin 3 ⊕ Fin 2 ≃ Fin 3 ⊕ Fin 2 where
  toFun := swapLabelsFn
  invFun := swapLabelsFn
  left_inv := by intro a; cases a with | inl i => fin_cases i <;> rfl | inr i => fin_cases i <;> rfl
  right_inv := by intro a; cases a with | inl i => fin_cases i <;> rfl | inr i => fin_cases i <;> rfl

abbrev TwoVariableRing := MvPolynomial (Fin 2) ℝ
abbrev IteratedGraphPolynomial := MvPolynomial (Fin 3) TwoVariableRing

/-- Exchange the source and target pairs in the description of the graph,
and fix the reciprocal variable T. -/
noncomputable def swapPresentationVariables : IteratedGraphPolynomial ≃ₐ[ℝ] IteratedGraphPolynomial :=
  (sumAlgEquiv ℝ (Fin 3) (Fin 2)).symm.trans
    ((renameEquiv ℝ swapLabels).trans (sumAlgEquiv ℝ (Fin 3) (Fin 2)))

@[simp] theorem swap_outer_zero :
    swapPresentationVariables (X (0 : Fin 3)) = C (X (0 : Fin 2)) := by
  simp [swapPresentationVariables, swapLabels, swapLabelsFn]

@[simp] theorem swap_outer_one :
    swapPresentationVariables (X (1 : Fin 3)) = C (X (1 : Fin 2)) := by
  simp [swapPresentationVariables, swapLabels, swapLabelsFn]

@[simp] theorem swap_outer_two :
    swapPresentationVariables (X (2 : Fin 3)) = X (2 : Fin 3) := by
  simp [swapPresentationVariables, swapLabels, swapLabelsFn]

@[simp] theorem swap_inner (i : Fin 2) :
    swapPresentationVariables (C (X i)) = X i.castSucc := by
  fin_cases i <;> simp [swapPresentationVariables, swapLabels, swapLabelsFn]

@[simp] theorem swap_constant (a : ℝ) :
    swapPresentationVariables (C (C a)) = C (C a) := by
  simp [swapPresentationVariables]

theorem swap_source_polynomial (p : TwoVariableRing) :
    swapPresentationVariables (C p) = rename Fin.castSucc (map (C : ℝ →+* TwoVariableRing) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]


end Production41
namespace Production41

open OMA.S_mo_221280 MvPolynomial

private theorem swapGraphCoeff (p : Poly) :
    swapPresentationVariables (C (encodeNested p)) = extendCoefficients p := by
  rw [swap_source_polynomial, extendCoefficients, liftNested, map_rename]
  rfl

theorem swap_graph_relation (u v : OMA.S_mo_221280.Rat) (i : Fin 3) :
    swapPresentationVariables
      (graphRelations (encodeNested u.den) (encodeNested v.den) (encodeNested u.num)
        (encodeNested v.num) i) = unspecializedGraphEquations u v i := by
  fin_cases i <;>
    simp [graphRelations, unspecializedGraphEquations, swapGraphCoeff, map_mul, mul_comm]

private theorem swap_graph_ideal (u v : OMA.S_mo_221280.Rat) :
    Ideal.span (Set.range (unspecializedGraphEquations u v)) =
      (graphIdeal (encodeNested u.den) (encodeNested v.den) (encodeNested u.num)
        (encodeNested v.num)).map (swapPresentationVariables : IteratedGraphPolynomial →+* _) := by
  rw [graphIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, swap_graph_relation u v i⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (swap_graph_relation u v i).symm⟩

/-- The target-coefficient graph ring and the source-localization graph
represent the same rational map. -/
noncomputable def actualGraphToSource (u v : OMA.S_mo_221280.Rat) :
    EquationsRing (unspecializedGraphEquations u v) ≃+*
      Localization.Away (encodeNested u.den * encodeNested v.den) :=
  (Ideal.quotientEquiv
    (graphIdeal (encodeNested u.den) (encodeNested v.den) (encodeNested u.num) (encodeNested v.num))
    (Ideal.span (Set.range (unspecializedGraphEquations u v)))
    swapPresentationVariables.toRingEquiv (swap_graph_ideal u v)).symm.trans
    (graphAwayEquiv (encodeNested u.den) (encodeNested v.den) (encodeNested u.num)
      (encodeNested v.num))

set_option maxHeartbeats 600000 in
theorem actual_graph_target_U (u v : OMA.S_mo_221280.Rat) :
    actualGraphToSource u v
      (algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v)) (X 0)) =
      awayVals (encodeNested u.den) (encodeNested v.den) (encodeNested u.num)
        (encodeNested v.num) 0 := by
  have hswap : swapPresentationVariables.toRingEquiv.symm
      (C (X (0 : Fin 2))) = X (0 : Fin 3) := by
    apply swapPresentationVariables.toRingEquiv.injective
    simpa using swap_outer_zero.symm
  let a := encodeNested u.den
  let b := encodeNested v.den
  let p := encodeNested u.num
  let q := encodeNested v.num
  let I := graphIdeal a b p q
  let J := Ideal.span (Set.range (unspecializedGraphEquations u v))
  let e := Ideal.quotientEquiv I J swapPresentationVariables.toRingEquiv (swap_graph_ideal u v)
  change graphToAway a b p q (e.symm (Ideal.Quotient.mk J (C (X (0 : Fin 2))))) =
    awayVals a b p q 0
  have hn : e.symm (Ideal.Quotient.mk J (C (X (0 : Fin 2)))) = graphVar a b p q 0 :=
    (Ideal.quotientEquiv_symm_mk I J swapPresentationVariables.toRingEquiv
      (swap_graph_ideal u v) _).trans (congrArg (Ideal.Quotient.mk I) hswap)
  rw [hn]
  exact graph_toAway_var a b p q 0

set_option maxHeartbeats 600000 in
theorem actual_graph_target_V (u v : OMA.S_mo_221280.Rat) :
    actualGraphToSource u v
      (algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v)) (X 1)) =
      awayVals (encodeNested u.den) (encodeNested v.den) (encodeNested u.num)
        (encodeNested v.num) 1 := by
  have hswap : swapPresentationVariables.toRingEquiv.symm
      (C (X (1 : Fin 2))) = X (1 : Fin 3) := by
    apply swapPresentationVariables.toRingEquiv.injective
    simpa using swap_outer_one.symm
  let a := encodeNested u.den
  let b := encodeNested v.den
  let p := encodeNested u.num
  let q := encodeNested v.num
  let I := graphIdeal a b p q
  let J := Ideal.span (Set.range (unspecializedGraphEquations u v))
  let e := Ideal.quotientEquiv I J swapPresentationVariables.toRingEquiv (swap_graph_ideal u v)
  change graphToAway a b p q (e.symm (Ideal.Quotient.mk J (C (X (1 : Fin 2))))) =
    awayVals a b p q 1
  have hn : e.symm (Ideal.Quotient.mk J (C (X (1 : Fin 2)))) = graphVar a b p q 1 :=
    (Ideal.quotientEquiv_symm_mk I J swapPresentationVariables.toRingEquiv
      (swap_graph_ideal u v) _).trans (congrArg (Ideal.Quotient.mk I) hswap)
  rw [hn]
  exact graph_toAway_var a b p q 1


end Production41
namespace Production41

open OMA.S_mo_221280

theorem registered_polynomial_smooth (p : Poly) {n : WithTop ℕ∞} :
    ContDiff ℝ n (atPoint p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show atPoint (p + q) = (fun z => atPoint p z + atPoint q z) by
      funext z
      simp [atPoint]]
    exact hp.add hq
  | monomial k a =>
    have ha : ContDiff ℝ n (fun y : ℝ => a.eval y) := by
      induction a using Polynomial.induction_on' with
      | add b c hb hc =>
        simpa only [Polynomial.eval_add] using hb.add hc
      | monomial j c =>
        simpa only [Polynomial.eval_monomial] using
          (contDiff_const.mul (contDiff_id.pow j) : ContDiff ℝ n (fun y : ℝ => c * y ^ j))
    rw [show atPoint (Polynomial.monomial k a) =
      (fun z : Plane => a.eval z.2 * z.1 ^ k) by
      funext z
      simp [atPoint]]
    exact (ha.comp contDiff_snd).mul (contDiff_fst.pow k)

theorem registered_coordinates_smooth {u v : OMA.S_mo_221280.Rat} {z : Plane} {n : WithTop ℕ∞}
    (hu : u.regular z) (hv : v.regular z) : ContDiffAt ℝ n (coords u v) z := by
  have hrat (r : OMA.S_mo_221280.Rat) (hr : r.regular z) : ContDiffAt ℝ n r.eval z :=
    (registered_polynomial_smooth r.num).contDiffAt.div
      (registered_polynomial_smooth r.den).contDiffAt hr
  exact (hrat u hu).prodMk (hrat v hv)

theorem registered_coordinates_open_image {u v : OMA.S_mo_221280.Rat} {D : Set Plane}
    (hD : IsOpen D) (hreg : ∀ z ∈ D, u.regular z ∧ v.regular z)
    (hder : ∀ z ∈ D, ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z) :
    IsOpen (coords u v '' D) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨L, hL⟩ := hder z hz
  have hs : ContDiffAt ℝ 1 (coords u v) z :=
    registered_coordinates_smooth (hreg z hz).1 (hreg z hz).2
  have hinv := (hs.hasStrictFDerivAt' hL (by decide)).map_nhds_eq_of_equiv
  rw [← hinv]
  exact Filter.image_mem_map (hD.mem_nhds hz)

theorem target_polynomial_zero_of_open {p : MvPolynomial (Fin 2) ℝ} {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty)
    (hz : ∀ z ∈ D, MvPolynomial.eval (![z.1, z.2] : Fin 2 → ℝ) p = 0) : p = 0 := by
  let pair : (Fin 2 → ℝ) → Plane := fun f => (f 0, f 1)
  let W := pair ⁻¹' D
  have ho : IsOpen W := hD.preimage ((continuous_apply 0).prodMk (continuous_apply 1))
  obtain ⟨z, hzD⟩ := hne
  have hm : (![z.1, z.2] : Fin 2 → ℝ) ∈ W := by simpa [W, pair] using hzD
  obtain ⟨U, hU, hsub⟩ := isOpen_pi_iff'.mp ho _ hm
  have hinf (i : Fin 2) : (U i).Infinite := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU i).1 _ (hU i).2
    let t := (![z.1, z.2] : Fin 2 → ℝ) i
    have hIt : Set.Ioo (t - ε) (t + ε) ⊆ U i := by
      intro x hx
      have hlo := hx.1
      have hhi := hx.2
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -ε < x - t ∧ x - t < ε
      exact ⟨by linarith, by linarith⟩
    exact (Set.Ioo_infinite (show t - ε < t + ε by linarith)).mono hIt
  apply MvPolynomial.funext_set U hinf
  intro x hx
  have hv := hz (pair x) (hsub hx)
  have hpair : (![ (pair x).1, (pair x).2] : Fin 2 → ℝ) = x := by
    ext i
    fin_cases i <;> rfl
  rw [hpair] at hv
  simpa using hv


end Production41
namespace Production41

open OMA.S_mo_221280

theorem graph_real_point_on_target (u v : OMA.S_mo_221280.Rat) (z : Plane)
    (hu : u.regular z) (hv : v.regular z) (p : TargetPoly) :
    graphRealPoint u v z hu hv
      (algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v)) p) =
      MvPolynomial.eval (![ (coords u v z).1, (coords u v z).2] : Fin 2 → ℝ) p := by
  change graphRealPoint u v z hu hv
    (Ideal.Quotient.mk _ (MvPolynomial.C p)) = _
  simp [graphRealPoint, fullGraphEval, baseAt, coords]

set_option maxHeartbeats 450000 in
theorem target_polynomial_injective_into_graph (u v : OMA.S_mo_221280.Rat) {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty)
    (hreg : ∀ z ∈ D, u.regular z ∧ v.regular z)
    (hder : ∀ z ∈ D, ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z) :
    Function.Injective (algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v))) := by
  intro p q heq
  have hs : algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v)) (p - q) = 0 := by
    rw [map_sub, heq, sub_self]
  apply sub_eq_zero.mp
  refine target_polynomial_zero_of_open
    (registered_coordinates_open_image hD hreg hder) (hne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hu, hv⟩ := hreg z hz
  rw [← graph_real_point_on_target u v z hu hv (p - q), hs, map_zero]


end Production41
namespace Production41
open OMA.S_mo_221280 MvPolynomial
theorem nested_eval_injective : Function.Injective (fun p : Poly => atPoint p) := by
  intro p q he
  have hm (y : ℝ) : p.map (Polynomial.evalRingHom y) = q.map (Polynomial.evalRingHom y) := by
    apply Polynomial.funext
    intro x
    exact congrFun he (x, y)
  ext n k
  have hn : p.coeff n = q.coeff n := by
    apply Polynomial.funext
    intro y
    simpa using congrArg (fun w : Polynomial ℝ => w.coeff n) (hm y)
  exact congrArg (fun w : Polynomial ℝ => w.coeff k) hn

theorem encodeNested_injective : Function.Injective encodeNested := by
  intro p q hpq
  apply nested_eval_injective
  funext z
  rcases z with ⟨x, y⟩
  change atPoint p (x, y) = atPoint q (x, y)
  rw [← encodeNested_eval, ← encodeNested_eval, hpq]

theorem encodeNested_surjective : Function.Surjective encodeNested := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Polynomial.C (Polynomial.C c), by simp [encodeNested, innerPolynomial]⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    have hi : ∃ b, encodeNested b = X i := by
      fin_cases i
      · exact ⟨Polynomial.X, by simp [encodeNested]⟩
      · exact ⟨Polynomial.C Polynomial.X, by simp [encodeNested, innerPolynomial]⟩
    obtain ⟨b, hb⟩ := hi
    exact ⟨a * b, by rw [map_mul, hb]⟩

noncomputable def sourceCoordinatesEquiv : Poly ≃+* MvPolynomial (Fin 2) ℝ :=
  RingEquiv.ofBijective encodeNested ⟨encodeNested_injective, encodeNested_surjective⟩



noncomputable def encodedToField : MvPolynomial (Fin 2) ℝ →+* FieldOfRat :=
  (algebraMap Poly FieldOfRat).comp sourceCoordinatesEquiv.symm.toRingHom

theorem encodedToField_injective : Function.Injective encodedToField :=
  (IsFractionRing.injective Poly FieldOfRat).comp sourceCoordinatesEquiv.symm.injective

@[simp] theorem encodedToField_apply (p : Poly) :
    encodedToField (encodeNested p) = algebraMap Poly FieldOfRat p := by
  change algebraMap Poly FieldOfRat (sourceCoordinatesEquiv.symm (sourceCoordinatesEquiv p)) = _
  rw [RingEquiv.symm_apply_apply]

noncomputable def sourceAwayToField (r : MvPolynomial (Fin 2) ℝ) (hr : r ≠ 0) :
    Localization.Away r →+* FieldOfRat :=
  IsLocalization.Away.lift r (g := encodedToField)
    (isUnit_iff_ne_zero.mpr (by simpa using encodedToField_injective.ne hr))

@[simp] theorem sourceAwayToField_alg (r : MvPolynomial (Fin 2) ℝ) (hr : r ≠ 0)
    (p : MvPolynomial (Fin 2) ℝ) :
    sourceAwayToField r hr (algebraMap _ (Localization.Away r) p) = encodedToField p :=
  IsLocalization.Away.lift_eq r _ p

theorem sourceAwayToField_injective (r : MvPolynomial (Fin 2) ℝ) (hr : r ≠ 0) :
    Function.Injective (sourceAwayToField r hr) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers r)]
  intro p q
  simp only [sourceAwayToField_alg]
  exact ⟨fun h => by simpa only [sourceAwayToField_alg] using congrArg (sourceAwayToField r hr) h,
    fun h => congrArg _ (encodedToField_injective h)⟩

theorem sourceAwayToField_invSelf (r : MvPolynomial (Fin 2) ℝ) (hr : r ≠ 0) :
    sourceAwayToField r hr (IsLocalization.Away.invSelf r : Localization.Away r) =
      (encodedToField r)⁻¹ := by
  have h := congrArg (sourceAwayToField r hr)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away r) r)
  simp only [map_mul, map_one, sourceAwayToField_alg] at h
  have hne := encodedToField_injective.ne hr
  have hnonzero : encodedToField r ≠ 0 := by simpa using hne
  exact mul_left_cancel₀ hnonzero (h.trans (mul_inv_cancel₀ hnonzero).symm)

theorem sourceAwayToField_fraction (p a b : Poly) (ha : encodeNested a ≠ 0) (hb : encodeNested b ≠ 0) :
    let r := encodeNested a * encodeNested b
    let A := Localization.Away r
    sourceAwayToField r (mul_ne_zero ha hb)
      (algebraMap _ A (encodeNested p) * algebraMap _ A (encodeNested b) *
        IsLocalization.Away.invSelf r) =
      algebraMap Poly FieldOfRat p / algebraMap Poly FieldOfRat a := by
  dsimp only
  rw [map_mul, map_mul, sourceAwayToField_alg, sourceAwayToField_alg, sourceAwayToField_invSelf,
    map_mul, encodedToField_apply, encodedToField_apply, encodedToField_apply]
  have han : algebraMap Poly FieldOfRat a ≠ 0 := by
    simpa using (IsFractionRing.injective Poly FieldOfRat).ne (show a ≠ 0 by
      intro h
      simp [h] at ha)
  have hbn : algebraMap Poly FieldOfRat b ≠ 0 := by
    simpa using (IsFractionRing.injective Poly FieldOfRat).ne (show b ≠ 0 by
      intro h
      simp [h] at hb)
  field_simp [han, hbn]


end Production41
namespace Production41

open MvPolynomial

abbrev TargetPolynomials := MvPolynomial (Fin 2) ℝ
abbrev TargetFractions := FractionRing TargetPolynomials

theorem aeval_two_range {K : Type*} [Field K] [Algebra ℝ K] (u v : K) :
    (aeval (R := ℝ) (![u, v] : Fin 2 → K)).range = Algebra.adjoin ℝ ({u, v} : Set K) := by
  rw [← Algebra.adjoin_range_eq_range_aeval]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem generated_target_fraction_field {K : Type*} [Field K] [Algebra ℝ K] (u v : K)
    (hinj : Function.Injective (aeval (R := ℝ) (![u, v] : Fin 2 → K)))
    (hg : IntermediateField.adjoin ℝ ({u,v} : Set K) = ⊤) :
    Function.Surjective
      (IsFractionRing.liftAlgHom hinj : TargetFractions →ₐ[ℝ] K) := by
  apply AlgHom.fieldRange_eq_top.mp
  rw [IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq hinj (aeval_two_range u v), hg]


end Production41

namespace Production41

open OMA.S_mo_221280 MvPolynomial

private theorem registered_den_nonzero (r : OMA.S_mo_221280.Rat) {z : Plane}
    (hr : r.regular z) : encodeNested r.den ≠ 0 := by
  intro h
  apply hr
  rcases z with ⟨x,y⟩
  rw [← encodeNested_eval, h, map_zero]

noncomputable def actualGraphToField (u v : OMA.S_mo_221280.Rat)
    (hu : encodeNested u.den ≠ 0) (hv : encodeNested v.den ≠ 0) :
    EquationsRing (unspecializedGraphEquations u v) →+* FieldOfRat :=
  (sourceAwayToField _ (mul_ne_zero hu hv)).comp (actualGraphToSource u v).toRingHom

private theorem graph_field_U (u v : OMA.S_mo_221280.Rat)
    (hu : encodeNested u.den ≠ 0) (hv : encodeNested v.den ≠ 0) :
    actualGraphToField u v hu hv
      (algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v)) (X 0)) =
      u.inField := by
  simp only [actualGraphToField, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, actual_graph_target_U]
  exact sourceAwayToField_fraction u.num u.den v.den hu hv

private theorem graph_field_V (u v : OMA.S_mo_221280.Rat)
    (hu : encodeNested u.den ≠ 0) (hv : encodeNested v.den ≠ 0) :
    actualGraphToField u v hu hv
      (algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v)) (X 1)) =
      v.inField := by
  simp only [actualGraphToField, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, actual_graph_target_V]
  change sourceAwayToField (encodeNested u.den * encodeNested v.den) (mul_ne_zero hu hv)
    (toLoc (encodeNested u.den) (encodeNested v.den) (encodeNested v.num) *
      toLoc (encodeNested u.den) (encodeNested v.den) (encodeNested u.den) *
      IsLocalization.Away.invSelf (encodeNested u.den * encodeNested v.den)) = _
  rw [map_mul, map_mul, sourceAwayToField_alg, sourceAwayToField_alg, sourceAwayToField_invSelf,
    map_mul, encodedToField_apply, encodedToField_apply, encodedToField_apply]
  change _ = algebraMap Poly FieldOfRat v.num / algebraMap Poly FieldOfRat v.den
  have han : algebraMap Poly FieldOfRat u.den ≠ 0 := by
    simpa using (IsFractionRing.injective Poly FieldOfRat).ne (show u.den ≠ 0 by
      intro h
      simp [h] at hu)
  have hbn : algebraMap Poly FieldOfRat v.den ≠ 0 := by
    simpa using (IsFractionRing.injective Poly FieldOfRat).ne (show v.den ≠ 0 by
      intro h
      simp [h] at hv)
  field_simp [han, hbn]

set_option maxHeartbeats 700000 in
private theorem actual_graph_constant (u v : OMA.S_mo_221280.Rat) (c : ℝ) :
    actualGraphToSource u v
      (algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v)) (C c)) =
      algebraMap TwoVariableRing (Localization.Away (encodeNested u.den * encodeNested v.den)) (C c) := by
  let a := encodeNested u.den
  let b := encodeNested v.den
  let p := encodeNested u.num
  let q := encodeNested v.num
  let I := graphIdeal a b p q
  let J := Ideal.span (Set.range (unspecializedGraphEquations u v))
  let e := Ideal.quotientEquiv I J swapPresentationVariables.toRingEquiv (swap_graph_ideal u v)
  have hs : swapPresentationVariables.toRingEquiv.symm (C (C c)) =
      (C (C c) : IteratedGraphPolynomial) := by
    apply swapPresentationVariables.toRingEquiv.injective
    simpa using (swap_constant c).symm
  change graphToAway a b p q (e.symm (Ideal.Quotient.mk J (C (C c)))) = _
  have hn : e.symm (Ideal.Quotient.mk J (C (C c))) = Ideal.Quotient.mk I (C (C c)) :=
    (Ideal.quotientEquiv_symm_mk I J swapPresentationVariables.toRingEquiv
      (swap_graph_ideal u v) _).trans (congrArg (Ideal.Quotient.mk I) hs)
  rw [hn]
  simp [I, graphToAway, graphEval]
  rfl

set_option maxHeartbeats 700000 in
theorem actual_target_field_map (u v : OMA.S_mo_221280.Rat)
    (hu : encodeNested u.den ≠ 0) (hv : encodeNested v.den ≠ 0) :
    (actualGraphToField u v hu hv).comp
      (algebraMap TargetPoly (EquationsRing (unspecializedGraphEquations u v))) =
      (aeval (R := ℝ) (![u.inField, v.inField] : Fin 2 → FieldOfRat)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, actualGraphToField, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, actual_graph_constant, sourceAwayToField_alg]
    have hc : encodedToField (C c) = algebraMap ℝ FieldOfRat c := by
      rw [show (C c : MvPolynomial (Fin 2) ℝ) =
          encodeNested (Polynomial.C (Polynomial.C c)) by simp [encodeNested, innerPolynomial]]
      rw [encodedToField_apply]
      change algebraMap Poly FieldOfRat (algebraMap ℝ Poly c) = _
      exact (IsScalarTower.algebraMap_apply ℝ Poly FieldOfRat c).symm
    rw [hc]
    exact (MvPolynomial.aeval_C _ _).symm
  · intro i
    fin_cases i
    · exact (graph_field_U u v hu hv).trans (by simp)
    · exact (graph_field_V u v hu hv).trans (by simp)

theorem actual_fraction_substitution_injective (u v : OMA.S_mo_221280.Rat) {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty)
    (hreg : ∀ z ∈ D, u.regular z ∧ v.regular z)
    (hder : ∀ z ∈ D, ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z) :
    Function.Injective (aeval (R := ℝ) (![u.inField,v.inField] : Fin 2 → FieldOfRat)) := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨hu, hv⟩ := hreg z hz
  let ha := registered_den_nonzero u hu
  let hb := registered_den_nonzero v hv
  change Function.Injective
    (aeval (R := ℝ) (![u.inField,v.inField] : Fin 2 → FieldOfRat)).toRingHom
  rw [← actual_target_field_map u v ha hb]
  have hgraph : Function.Injective (actualGraphToField u v ha hb) :=
    (sourceAwayToField_injective _ (mul_ne_zero ha hb)).comp (actualGraphToSource u v).injective
  exact hgraph.comp (target_polynomial_injective_into_graph u v hD ⟨z,hz⟩ hreg hder)

noncomputable def actualFractionFieldEquiv (u v : OMA.S_mo_221280.Rat) {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty)
    (hreg : ∀ z ∈ D, u.regular z ∧ v.regular z)
    (hder : ∀ z ∈ D, ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z)
    (hg : IntermediateField.adjoin ℝ ({u.inField,v.inField} : Set FieldOfRat) = ⊤) :
    TargetFractions ≃ₐ[ℝ] FieldOfRat :=
  AlgEquiv.ofBijective (IsFractionRing.liftAlgHom
    (actual_fraction_substitution_injective u v hD hne hreg hder))
    ⟨(IsFractionRing.liftAlgHom
       (actual_fraction_substitution_injective u v hD hne hreg hder) :
       TargetFractions →ₐ[ℝ] FieldOfRat).injective,
      generated_target_fraction_field u.inField v.inField
        (actual_fraction_substitution_injective u v hD hne hreg hder) hg⟩


end Production41
namespace Production41

open OMA.S_mo_221280

noncomputable section

variable {u v : OMA.S_mo_221280.Rat} {z : Plane}
variable (hu : u.regular z) (hv : v.regular z) (L : Plane ≃L[ℝ] Plane)
variable (hL : HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z)

abbrev RealGraphOpen (u v : OMA.S_mo_221280.Rat) := JacobianOpen (unspecializedGraphEquations u v)

def realGraphOpenPoint : RealGraphOpen u v →+* ℝ :=
  IsLocalization.Away.lift _ (isUnit_iff_ne_zero.mpr
    (registered_graph_point_in_smooth_open u v z hu hv L hL))

abbrev realGraphPrime : Ideal (RealGraphOpen u v) := RingHom.ker (realGraphOpenPoint hu hv L hL)

local instance : (realGraphPrime hu hv L hL).IsPrime := RingHom.ker_isPrime _

abbrev realTargetPrime : Ideal TargetPoly :=
  (realGraphPrime hu hv L hL).comap (algebraMap TargetPoly (RealGraphOpen u v))

local instance : (realTargetPrime hu hv L hL).IsPrime := Ideal.IsPrime.comap _

def realLocalCoordinateMap :
    Localization.AtPrime (realTargetPrime hu hv L hL) →+*
      Localization.AtPrime (realGraphPrime hu hv L hL) :=
  Localization.localRingHom (realTargetPrime hu hv L hL) (realGraphPrime hu hv L hL)
    (algebraMap TargetPoly (RealGraphOpen u v)) rfl

theorem realLocalCoordinateMap_flat : (realLocalCoordinateMap hu hv L hL).Flat :=
  (RingHom.flat_algebraMap_iff.mpr (equationsJacobianOpen_flat (unspecializedGraphEquations u v))).localRingHom
    (realGraphPrime hu hv L hL) (realTargetPrime hu hv L hL) rfl

theorem realLocalCoordinateMap_local : IsLocalHom (realLocalCoordinateMap hu hv L hL) :=
  Localization.isLocalHom_localRingHom _ _ _ rfl


end
end Production41
namespace Production41

/-- In a faithfully flat domain extension, an element of the original fraction
field already lies in the base ring. The fraction is supplied by its cross
multiplication equation. -/
theorem faithfully_flat_descends_fraction {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.FaithfullyFlat A B]
    {a d : A} {z : B} (hd : algebraMap A B d ≠ 0)
    (h : algebraMap A B a = algebraMap A B d * z) :
    ∃ t : A, algebraMap A B t = z := by
  let I : Ideal A := Ideal.span {d}
  have hext : I.map (algebraMap A B) = Ideal.span {algebraMap A B d} := by
    simp [I, Ideal.map_span]
  have he : algebraMap A B a ∈ I.map (algebraMap A B) := by
    rw [hext, Ideal.mem_span_singleton]
    exact ⟨z, h⟩
  have ha : a ∈ I := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) I]
    exact he
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨t, mul_left_cancel₀ hd ?_⟩
  rwa [← map_mul, ← ht]



/-- Descent at a prime produces an explicit numerator and denominator in the
base ring, with denominator outside the contracted prime. -/
theorem descended_denominator_outside_prime {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] (f : A →+* B) (hf : f.Flat) (P : Ideal B) [P.IsPrime]
    {a d : A} {z : B} (hd : f d ≠ 0) (he : f a = f d * z) :
    ∃ x y : A, y ∉ P.comap f ∧ f x = f y * z := by
  let Q := P.comap f
  letI : Q.IsPrime := Ideal.IsPrime.comap f
  let A' := Localization.AtPrime Q
  let B' := Localization.AtPrime P
  let F : A' →+* B' := Localization.localRingHom Q P f rfl
  letI : Algebra A' B' := F.toAlgebra
  letI : IsLocalHom F := Localization.isLocalHom_localRingHom Q P f rfl
  letI : Module.Flat A' B' := hf.localRingHom P Q rfl
  letI : Module.FaithfullyFlat A' B' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let j : B →+* B' := algebraMap B B'
  have hj : Function.Injective j := IsLocalization.injective B' (by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun heq => (Ideal.mem_primeCompl_iff.mp hx)
      (heq ▸ P.zero_mem))
  have hF (x : A) : F (algebraMap A A' x) = j (f x) :=
    Localization.localRingHom_to_map Q P f rfl x
  have hden : F (algebraMap A A' d) ≠ 0 := by
    rw [hF]
    intro hz
    apply hd
    apply hj
    rw [hz, map_zero]
  have hloc : F (algebraMap A A' a) = F (algebraMap A A' d) * j z := by
    rw [hF, hF, he, map_mul]
  obtain ⟨t, ht⟩ := faithfully_flat_descends_fraction hden hloc
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj Q.primeCompl t
  refine ⟨x, y, Ideal.mem_primeCompl_iff.mp y.property, hj ?_⟩
  have hmap := congrArg F hxy
  change F t = j z at ht
  change F (t * algebraMap A A' (y : A)) = F (algebraMap A A' x) at hmap
  rw [map_mul, ht, hF, hF] at hmap
  simpa only [map_mul, mul_comm] using hmap.symm


end Production41

namespace Production41

open OMA.S_mo_221280 MvPolynomial

private noncomputable def actualTargetHom (u v : OMA.S_mo_221280.Rat) : TargetPoly →+* FieldOfRat :=
  (aeval (R := ℝ) (![u.inField, v.inField] : Fin 2 → FieldOfRat)).toRingHom

private theorem actualGraphToField_inj (u v : OMA.S_mo_221280.Rat)
    (hu : encodeNested u.den ≠ 0) (hv : encodeNested v.den ≠ 0) :
    Function.Injective (actualGraphToField u v hu hv) :=
  (sourceAwayToField_injective _ (mul_ne_zero hu hv)).comp (actualGraphToSource u v).injective

noncomputable section

variable {u v : OMA.S_mo_221280.Rat} {z : Plane}
variable (hu : u.regular z) (hv : v.regular z) (L : Plane ≃L[ℝ] Plane)
variable (hL : HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z)

private abbrev G (u v : OMA.S_mo_221280.Rat) := EquationsRing (unspecializedGraphEquations u v)

private abbrev graphPointField : G u v →+* FieldOfRat :=
  actualGraphToField u v (registered_den_nonzero u hu) (registered_den_nonzero v hv)

include hu hv L hL in
private theorem graphJac_nonzero :
    (equationsPresentation (unspecializedGraphEquations u v)).jacobian ≠ 0 := by
  intro he
  have hj := registered_graph_point_in_smooth_open u v z hu hv L hL
  rw [he, map_zero] at hj
  exact hj rfl

private noncomputable def graphOpenToField : RealGraphOpen u v →+* FieldOfRat :=
  IsLocalization.Away.lift _ (g := graphPointField hu hv) (isUnit_iff_ne_zero.mpr (by
    simpa using (actualGraphToField_inj u v
      (registered_den_nonzero u hu) (registered_den_nonzero v hv)).ne (graphJac_nonzero hu hv L hL)))

private theorem graphOpenToField_atGraph (b : G u v) :
    graphOpenToField hu hv L hL (algebraMap (G u v) (RealGraphOpen u v) b) = graphPointField hu hv b :=
  IsLocalization.Away.lift_eq _ _ b

private theorem graphOpenToField_inj : Function.Injective (graphOpenToField hu hv L hL) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (equationsPresentation (unspecializedGraphEquations u v)).jacobian)]
  intro x y
  simp only [graphOpenToField_atGraph]
  constructor
  · intro he
    have hh := congrArg (fun t : RealGraphOpen u v => graphOpenToField hu hv L hL t) he
    simpa only [graphOpenToField_atGraph] using hh
  · intro he
    exact congrArg _ (actualGraphToField_inj u v
      (registered_den_nonzero u hu) (registered_den_nonzero v hv) he)

private theorem graphOpenToField_target (p : TargetPoly) :
    graphOpenToField hu hv L hL (algebraMap TargetPoly (RealGraphOpen u v) p) =
      actualTargetHom u v p := by
  rw [IsScalarTower.algebraMap_apply TargetPoly (G u v) (RealGraphOpen u v)]
  rw [graphOpenToField_atGraph]
  exact RingHom.congr_fun (actual_target_field_map u v
    (registered_den_nonzero u hu) (registered_den_nonzero v hv)) p

private theorem graphOpenPoint_target (p : TargetPoly) :
    realGraphOpenPoint hu hv L hL (algebraMap TargetPoly (RealGraphOpen u v) p) =
      eval (![ (coords u v z).1, (coords u v z).2] : Fin 2 → ℝ) p := by
  rw [IsScalarTower.algebraMap_apply TargetPoly (G u v) (RealGraphOpen u v)]
  have hh (b : G u v) : realGraphOpenPoint hu hv L hL (algebraMap (G u v) (RealGraphOpen u v) b) =
      graphRealPoint u v z hu hv b := IsLocalization.Away.lift_eq _ _ b
  rw [hh]
  exact graph_real_point_on_target u v z hu hv p

set_option maxHeartbeats 900000 in
include L hL in
theorem exact_graph_quantity_has_local_denominator {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty)
    (hreg : ∀ z ∈ D, u.regular z ∧ v.regular z)
    (hder : ∀ z ∈ D, ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z)
    (hg : IntermediateField.adjoin ℝ ({u.inField,v.inField} : Set FieldOfRat) = ⊤)
    (b : G u v) :
    ∃ p q : TargetPoly, actualTargetHom u v p = actualTargetHom u v q * graphPointField hu hv b ∧
      eval (![ (coords u v z).1, (coords u v z).2] : Fin 2 → ℝ) q ≠ 0 := by
  let E := actualFractionFieldEquiv u v hD hne hreg hder hg
  let φ := actualTargetHom u v
  have hE (p : TargetPoly) : E (algebraMap TargetPoly TargetFractions p) = φ p :=
    IsFractionRing.lift_algebraMap
      (actual_fraction_substitution_injective u v hD hne hreg hder) p
  obtain ⟨a, d, hd, had⟩ := IsFractionRing.div_surjective TargetPoly (E.symm (graphPointField hu hv b))
  have hd0 : φ d ≠ 0 := by
    have hinj : Function.Injective φ := actual_fraction_substitution_injective u v hD hne hreg hder
    simpa using hinj.ne (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have he : φ a = φ d * graphPointField hu hv b := by
    have hz := congrArg E had
    simp only [map_div₀, AlgEquiv.apply_symm_apply, hE] at hz
    exact (div_eq_iff hd0).mp hz |>.trans (mul_comm _ _)
  let B := RealGraphOpen u v
  let f : TargetPoly →+* B := algebraMap _ _
  let ζ : B := algebraMap (G u v) B b
  let J := graphOpenToField hu hv L hL
  have hJ : Function.Injective J := graphOpenToField_inj hu hv L hL
  letI : IsDomain B := hJ.isDomain J
  have hJφ (p : TargetPoly) : J (f p) = φ p := graphOpenToField_target hu hv L hL p
  have hJζ : J ζ = graphPointField hu hv b := graphOpenToField_atGraph hu hv L hL b
  have hdB : f d ≠ 0 := by
    intro h
    apply hd0
    rw [← hJφ, h, map_zero]
  have heB : f a = f d * ζ := by
    apply hJ
    rwa [map_mul, hJφ, hJφ, hJζ]
  have hflat : f.Flat :=
    RingHom.flat_algebraMap_iff.mpr (equationsJacobianOpen_flat (unspecializedGraphEquations u v))
  letI : (realGraphPrime hu hv L hL).IsPrime := RingHom.ker_isPrime _
  obtain ⟨x,y,hy,hxy⟩ :=
    descended_denominator_outside_prime f hflat (realGraphPrime hu hv L hL) hdB heB
  refine ⟨x,y,?_,?_⟩
  · have hx := congrArg J hxy
    simpa only [map_mul, hJφ, hJζ] using hx
  · intro h
    apply hy
    change realGraphOpenPoint hu hv L hL (algebraMap TargetPoly B y) = 0
    rwa [graphOpenPoint_target]


end
end Production41

namespace Production41
open OMA.S_mo_221280
theorem proper_registered_coordinates_surjOn {u v : OMA.S_mo_221280.Rat} {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty)
    (hreg : ∀ z ∈ D, u.regular z ∧ v.regular z)
    (hmap : MapsTo (coords u v) D Q)
    (hder : ∀ z ∈ D, ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z)
    (hp : ∀ K : Set Plane, K ⊆ Q → IsCompact K → IsCompact (D ∩ (coords u v) ⁻¹' K)) :
    SurjOn (coords u v) D Q := by
  let f : D → Q := fun z => ⟨coords u v z, hmap z.property⟩
  have hc' : ContinuousOn (coords u v) D := by
    intro z hz
    exact (registered_coordinates_smooth (n := 1) (hreg z hz).1 (hreg z hz).2).continuousAt.continuousWithinAt
  have hc : Continuous f := hc'.restrict.subtype_mk _
  have ho : IsOpenMap f := by
    intro U hU
    let W : Set Plane := (Subtype.val : D → Plane) '' U
    have hW : IsOpen W := hD.isOpenEmbedding_subtypeVal.isOpenMap _ hU
    have hs : W ⊆ D := by rintro x ⟨z, hz, rfl⟩; exact z.property
    have hwo := registered_coordinates_open_image hW
      (fun z hz => hreg z (hs hz)) (fun z hz => hder z (hs hz))
    have himg : f '' U = (Subtype.val : Q → Plane) ⁻¹' (coords u v '' W) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨z, hz, rfl⟩, hy⟩
        exact ⟨z, hz, Subtype.ext hy⟩
    rw [himg]
    exact hwo.preimage continuous_subtype_val
  have hp' : IsProperMap f := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hc, fun K hK => ?_⟩
    let W : Set Plane := (Subtype.val : Q → Plane) '' K
    have hsub : W ⊆ Q := by rintro x ⟨y,hy,rfl⟩; exact y.property
    have hpre : ((Subtype.val : D → Plane) '' (f ⁻¹' K)) =
        D ∩ (coords u v) ⁻¹' W := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.property, ⟨f z,hz,rfl⟩⟩
      · rintro ⟨hx, y, hy, hxy⟩
        refine ⟨⟨x,hx⟩, ?_, rfl⟩
        change f ⟨x,hx⟩ ∈ K
        rw [show f ⟨x,hx⟩ = y by exact Subtype.ext hxy.symm]
        exact hy
    apply Subtype.isCompact_iff.mpr
    exact hpre ▸ hp W hsub (hK.image continuous_subtype_val)
  have hconv : Convex ℝ Q :=
    (convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))
  letI : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.mp hconv.isPreconnected
  letI : Nonempty D := hne.to_subtype
  have hrange : range f = univ :=
    IsClopen.eq_univ ⟨hp'.isClosedMap.isClosed_range, ho.isOpen_range⟩ (range_nonempty f)
  intro y hy
  obtain ⟨x,hx⟩ := range_eq_univ.mp hrange (⟨y,hy⟩ : Q)
  exact ⟨x, x.property, congrArg Subtype.val hx⟩


end Production41
open scoped BigOperators

namespace Production40

variable {R K X : Type*} [CommRing R] [CommRing K]

def denominatorIdeal (phi : R →+* K) (r : K) : Ideal R where
  carrier := {q | ∃ p, phi p = phi q * r}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro q₁ q₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    exact ⟨p₁ + p₂, by rw [map_add, map_add, hp₁, hp₂, add_mul]⟩
  smul_mem' := by
    rintro a q ⟨p, hp⟩
    exact ⟨a * p, by change phi (a * p) = phi (a * q) * r
                     rw [map_mul, map_mul, hp, mul_assoc]⟩

theorem global_rational_denominator [IsNoetherianRing R]
    (phi : R →+* K) (eval : X → R →+* ℝ) (r : K)
    (localRegular : ∀ x : X, ∃ p q : R, phi p = phi q * r ∧ eval x q ≠ 0) :
    ∃ p q : R, phi p = phi q * r ∧ ∀ x : X, eval x q ≠ 0 := by
  classical
  let I := denominatorIdeal phi r
  obtain ⟨S, hSfinite, hspan⟩ := Submodule.fg_def.mp I.fg_of_isNoetherianRing
  let T := hSfinite.toFinset
  have hT : (T : Set R) = S := hSfinite.coe_toFinset
  have hspanT : Ideal.span (T : Set R) = I := by simpa only [hT] using hspan
  let q := ∑ a ∈ T, a * a
  have hqmem : q ∈ I := by
    apply Submodule.sum_mem
    intro a ha
    have hm : a ∈ I := hspanT ▸ Ideal.subset_span ha
    exact I.mul_mem_left a hm
  have hqne (x : X) : eval x q ≠ 0 := by
    obtain ⟨p₀, q₀, hpq₀, hq₀⟩ := localRegular x
    have hn : ∃ a ∈ T, eval x a ≠ 0 := by
      by_contra! h
      have hsub : I ≤ RingHom.ker (eval x) := by
        rw [← hspanT, Ideal.span_le]
        exact fun a ha => h a ha
      exact hq₀ (hsub (show q₀ ∈ I from ⟨p₀, hpq₀⟩))
    obtain ⟨a, ha, hane⟩ := hn
    have hbound : eval x a * eval x a ≤ ∑ b ∈ T, eval x b * eval x b :=
      Finset.single_le_sum (fun b _ => mul_self_nonneg (eval x b)) ha
    have hpos : 0 < eval x a * eval x a := mul_self_pos.mpr hane
    have : 0 < eval x q := by simpa [q, map_sum, map_mul] using hpos.trans_le hbound
    exact this.ne'
  obtain ⟨p, hp⟩ := hqmem
  exact ⟨p, q, hp, hqne⟩


end Production40

namespace Production41
open OMA.S_mo_221280 MvPolynomial

noncomputable section

private def sourceAxis (i : Fin 2) (z : Plane) : ℝ := (![z.1, z.2] : Fin 2 → ℝ) i

private def graphAxis (u v : OMA.S_mo_221280.Rat) (i : Fin 2) : G u v :=
  Ideal.Quotient.mk _ (X i.castSucc)

private theorem graphRealPoint_axis (u v : OMA.S_mo_221280.Rat) (z : Plane)
    (hu : u.regular z) (hv : v.regular z) (i : Fin 2) :
    graphRealPoint u v z hu hv (graphAxis u v i) = sourceAxis i z := by
  fin_cases i <;> simp [graphAxis, graphRealPoint, fullGraphEval, graphSpecialization, sourceAxis]

private def targetAt (z : Plane) : TargetPoly →+* ℝ := eval ![z.1, z.2]

private theorem nested_of_eval (p : TargetPoly) (z : Plane) :
    atPoint (sourceCoordinatesEquiv.symm p) z = targetAt z p := by
  rcases z with ⟨x,y⟩
  rw [← encodeNested_eval]
  change eval ![x,y] (sourceCoordinatesEquiv (sourceCoordinatesEquiv.symm p)) = eval ![x,y] p
  rw [RingEquiv.apply_symm_apply]

set_option maxHeartbeats 900000 in
theorem regular_inverse_axis {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty)
    (u v : OMA.S_mo_221280.Rat) (h : coordinateCriterion D u v)
    (i : Fin 2) :
    ∃ a : OMA.S_mo_221280.Rat, (∀ w ∈ Q, a.regular w) ∧ (∀ z ∈ D, a.eval (coords u v z) = sourceAxis i z) := by
  obtain ⟨hreg,hmap,hgen,hder,hprop⟩ := h
  have hs := proper_registered_coordinates_surjOn hD hne hreg hmap hder hprop
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨hu₀,hv₀⟩ := hreg z₀ hz₀
  let γ₀ := actualGraphToField u v (registered_den_nonzero u hu₀) (registered_den_nonzero v hv₀)
  let r := γ₀ (graphAxis u v i)
  let φ := actualTargetHom u v
  have hpoint (w : Q) : ∃ p q : TargetPoly, φ p = φ q * r ∧ targetAt w.val q ≠ 0 := by
    obtain ⟨z,hz,hez⟩ := hs w.property
    obtain ⟨hu,hv⟩ := hreg z hz
    obtain ⟨L,hL⟩ := hder z hz
    obtain ⟨p,q,hpq,hqn⟩ :=
      exact_graph_quantity_has_local_denominator hu hv L hL hD ⟨z₀,hz₀⟩ hreg hder hgen (graphAxis u v i)
    refine ⟨p,q,hpq,?_⟩
    rw [← hez]
    exact hqn
  obtain ⟨p,q,hpq,hq⟩ :=
    Production40.global_rational_denominator φ (fun w : Q => targetAt w.val) r hpoint
  let a : OMA.S_mo_221280.Rat := ⟨sourceCoordinatesEquiv.symm p, sourceCoordinatesEquiv.symm q⟩
  have ha (w : Plane) (hw : w ∈ Q) : a.regular w := by
    change atPoint (sourceCoordinatesEquiv.symm q) w ≠ 0
    rw [nested_of_eval]
    exact hq ⟨w,hw⟩
  refine ⟨a,ha,?_⟩
  intro z hz
  obtain ⟨hu,hv⟩ := hreg z hz
  let A := algebraMap TargetPoly (G u v)
  have hge : A p = A q * graphAxis u v i := by
    apply actualGraphToField_inj u v (registered_den_nonzero u hu₀) (registered_den_nonzero v hv₀)
    have hmap' (x : TargetPoly) : γ₀ (A x) = φ x :=
      RingHom.congr_fun (actual_target_field_map u v
        (registered_den_nonzero u hu₀) (registered_den_nonzero v hv₀)) x
    rwa [map_mul, hmap', hmap']
  have hreal (x : TargetPoly) : graphRealPoint u v z hu hv (A x) = targetAt (coords u v z) x :=
    graph_real_point_on_target u v z hu hv x
  have hgr := congrArg (graphRealPoint u v z hu hv) hge
  rw [map_mul, hreal, hreal, graphRealPoint_axis] at hgr
  change atPoint (sourceCoordinatesEquiv.symm p) (coords u v z) /
    atPoint (sourceCoordinatesEquiv.symm q) (coords u v z) = sourceAxis i z
  rw [nested_of_eval, nested_of_eval]
  exact (div_eq_iff (hq ⟨coords u v z,hmap hz⟩)).mpr (hgr.trans (mul_comm _ _))

theorem registered_forward {D : Set Plane} (hD : IsOpen D) (hcD : IsConnected D)
    (u v : OMA.S_mo_221280.Rat) (h : coordinateCriterion D u v) : hasRationalDiffeomorphism D := by
  obtain ⟨a,ha,haL⟩ := regular_inverse_axis hD hcD.nonempty u v h 0
  obtain ⟨b,hb,hbL⟩ := regular_inverse_axis hD hcD.nonempty u v h 1
  obtain ⟨hreg,hmap,_,hder,hprop⟩ := h
  have hs := proper_registered_coordinates_surjOn hD hcD.nonempty hreg hmap hder hprop
  have hleft : LeftInvOn (coords a b) (coords u v) D := by
    intro z hz
    exact Prod.ext (by simpa [coords, sourceAxis] using haL z hz)
      (by simpa [coords, sourceAxis] using hbL z hz)
  refine ⟨u,v,a,b,hreg,fun w hw => ⟨ha w hw,hb w hw⟩,hmap,?_,hleft,?_⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := hs hw
    rw [hleft hz]
    exact hz
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := hs hw
    rw [hleft hz]

end
end Production41
namespace Production41
open OMA.S_mo_221280
theorem registered_derivative_of_inverse {D W : Set Plane}
    (hD : IsOpen D) (u v a b : OMA.S_mo_221280.Rat)
    (hreg : ∀ z ∈ D, u.regular z ∧ v.regular z)
    (hreg' : ∀ w ∈ W, a.regular w ∧ b.regular w)
    (hmap : MapsTo (coords u v) D W) (hleft : LeftInvOn (coords a b) (coords u v) D)
    (z : Plane) (hz : z ∈ D) :
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt (coords u v) (L : Plane →L[ℝ] Plane) z := by
  have hsz := registered_coordinates_smooth (n := 1) (hreg z hz).1 (hreg z hz).2
  have hsw := registered_coordinates_smooth (n := 1) (hreg' _ (hmap hz)).1 (hreg' _ (hmap hz)).2
  have hf := (hsz.differentiableAt (by decide)).hasFDerivAt
  have hg := (hsw.differentiableAt (by decide)).hasFDerivAt
  let F := fderiv ℝ (coords u v) z
  let G := fderiv ℝ (coords a b) (coords u v z)
  have hei : (fun x : Plane => x) =ᶠ[𝓝 z] (coords a b ∘ coords u v) :=
    Filter.mem_of_superset (hD.mem_nhds hz) (fun x hx => (hleft hx).symm)
  have hcomp := (hg.comp z hf).congr_of_eventuallyEq hei
  have he : G.comp F = ContinuousLinearMap.id ℝ Plane := hcomp.unique (hasFDerivAt_id z)
  have hleft' : Function.LeftInverse G F :=
    fun x => congrArg (fun T : Plane →L[ℝ] Plane => T x) he
  have hi : Function.Injective F.toLinearMap := hleft'.injective
  have hs : Function.Surjective F.toLinearMap := LinearMap.injective_iff_surjective.mp hi
  refine ⟨ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), ?_⟩
  exact hf

theorem registered_proper_of_inverse {D W : Set Plane}
    (u v a b : OMA.S_mo_221280.Rat) (hreg' : ∀ w ∈ W, a.regular w ∧ b.regular w)
    (hmap' : MapsTo (coords a b) W D)
    (hleft : LeftInvOn (coords a b) (coords u v) D)
    (hright : LeftInvOn (coords u v) (coords a b) W)
    (K : Set Plane) (hK : K ⊆ W) (hcompact : IsCompact K) :
    IsCompact (D ∩ (coords u v) ⁻¹' K) := by
  have he : D ∩ (coords u v) ⁻¹' K = coords a b '' K := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨coords u v x,hy,hleft hx⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hmap' (hK hy), by simpa only [mem_preimage, hright (hK hy)] using hy⟩
  rw [he]
  apply hcompact.image_of_continuousOn
  intro z hz
  exact (registered_coordinates_smooth (n := 1) (hreg' z (hK hz)).1
    (hreg' z (hK hz)).2).continuousAt.continuousWithinAt


end Production41

namespace Production41
open OMA.S_mo_221280 MvPolynomial

noncomputable section

private def sourceIntoGraph (u v : OMA.S_mo_221280.Rat) : TwoVariableRing →+* G u v :=
  (actualGraphToSource u v).symm.toRingHom.comp (algebraMap TwoVariableRing _)

private theorem sourceIntoGraph_constant (u v : OMA.S_mo_221280.Rat) (c : ℝ) :
    sourceIntoGraph u v (C c) = algebraMap TargetPoly (G u v) (C c) := by
  apply (actualGraphToSource u v).injective
  change actualGraphToSource u v ((actualGraphToSource u v).symm (algebraMap TwoVariableRing _ (C c))) = _
  rw [RingEquiv.apply_symm_apply, actual_graph_constant]

set_option maxHeartbeats 800000 in
private theorem sourceIntoGraph_X (u v : OMA.S_mo_221280.Rat) (i : Fin 2) :
    sourceIntoGraph u v (X i) = graphAxis u v i := by
  apply (actualGraphToSource u v).injective
  change actualGraphToSource u v ((actualGraphToSource u v).symm (algebraMap TwoVariableRing _ (X i))) = _
  rw [RingEquiv.apply_symm_apply]
  let a := encodeNested u.den
  let b := encodeNested v.den
  let p := encodeNested u.num
  let q := encodeNested v.num
  let I := graphIdeal a b p q
  let J := Ideal.span (Set.range (unspecializedGraphEquations u v))
  let e := Ideal.quotientEquiv I J swapPresentationVariables.toRingEquiv (swap_graph_ideal u v)
  have hs : swapPresentationVariables.toRingEquiv.symm (X i.castSucc) = C (X i) := by
    apply swapPresentationVariables.toRingEquiv.injective
    simpa using (swap_inner i).symm
  change (toLoc a b) (X i) = graphToAway a b p q (e.symm (Ideal.Quotient.mk J (X i.castSucc)))
  have hn : e.symm (Ideal.Quotient.mk J (X i.castSucc)) = Ideal.Quotient.mk I (C (X i)) :=
    (Ideal.quotientEquiv_symm_mk I J swapPresentationVariables.toRingEquiv
      (swap_graph_ideal u v) _).trans (congrArg (Ideal.Quotient.mk I) hs)
  rw [hn]
  simp [I, graphToAway, graphEval]

private theorem sourceIntoGraph_real_eval (u v : OMA.S_mo_221280.Rat) {z : Plane}
    (hu : u.regular z) (hv : v.regular z) (p : TwoVariableRing) :
    graphRealPoint u v z hu hv (sourceIntoGraph u v p) = targetAt z p := by
  have he : (graphRealPoint u v z hu hv).comp (sourceIntoGraph u v) = targetAt z := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, sourceIntoGraph_constant, graph_real_point_on_target]
      simp [targetAt]
    · intro i
      rw [RingHom.comp_apply, sourceIntoGraph_X, graphRealPoint_axis]
      simp [targetAt, sourceAxis]
  exact RingHom.congr_fun he p

private theorem actualGraph_point_sep {u v : OMA.S_mo_221280.Rat} {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty)
    (hreg : regularOn u v D) {b : G u v}
    (hb : ∀ z (hz : z ∈ D), graphRealPoint u v z (hreg z hz).1 (hreg z hz).2 b = 0) :
    b = 0 := by
  let e := actualGraphToSource u v
  let r := encodeNested u.den * encodeNested v.den
  let R := Localization.Away r
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj r (e b)
  have hz (z : Plane) (hz : z ∈ D) : targetAt z p = 0 := by
    let F := graphRealPoint u v z (hreg z hz).1 (hreg z hz).2
    let g := F.comp e.symm.toRingHom
    have ht (x : TwoVariableRing) : g (algebraMap TwoVariableRing R x) = targetAt z x :=
      sourceIntoGraph_real_eval u v (hreg z hz).1 (hreg z hz).2 x
    have hgb : g (e b) = 0 := by simpa [g, e, F] using hb z hz
    have hh := congrArg g hp
    rw [map_mul, hgb, zero_mul, ht] at hh
    exact hh.symm
  have hp0 := target_polynomial_zero_of_open hD hne hz
  have hmul : e b * (algebraMap TwoVariableRing R r)^n = 0 := by simpa [hp0] using hp
  have hr := IsLocalization.Away.algebraMap_isUnit (S := R) r
  have hs := hr.pow n
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hs
  have hz0 : e b = 0 := calc
    e b = (e b) * 1 := (mul_one _).symm
    _ = (e b) * ((algebraMap TwoVariableRing R r)^n * t) := by rw [ht]
    _ = 0 := by rw [← mul_assoc, hmul, zero_mul]
  exact e.injective (by simpa using hz0)

private theorem actualSourceAxis_field (u v : OMA.S_mo_221280.Rat)
    (hu : encodeNested u.den ≠ 0) (hv : encodeNested v.den ≠ 0) (i : Fin 2) :
    actualGraphToField u v hu hv (graphAxis u v i) = encodedToField (X i) := by
  rw [← sourceIntoGraph_X]
  change sourceAwayToField (encodeNested u.den * encodeNested v.den) (mul_ne_zero hu hv)
    (actualGraphToSource u v ((actualGraphToSource u v).symm (algebraMap TwoVariableRing _ (X i)))) = _
  rw [RingEquiv.apply_symm_apply, sourceAwayToField_alg]

private theorem actualSourceAxis_generated {u v a b : OMA.S_mo_221280.Rat} {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty) (hreg : regularOn u v D) (hreg' : regularOn a b Q)
    (hmap : MapsTo (coords u v) D Q) (hleft : LeftInvOn (coords a b) (coords u v) D)
    (i : Fin 2) :
    encodedToField (X i) ∈ IntermediateField.adjoin ℝ ({u.inField,v.inField} : Set FieldOfRat) := by
  let s := (![a,b] : Fin 2 → OMA.S_mo_221280.Rat) i
  have hcoord (w : Plane) : s.eval w = sourceAxis i (coords a b w) := by
    fin_cases i <;> rfl
  have hs (w : Plane) (hw : w ∈ Q) : s.regular w := by
    fin_cases i
    · exact (hreg' w hw).1
    · exact (hreg' w hw).2
  let A := algebraMap TargetPoly (G u v)
  let p := encodeNested s.num
  let q := encodeNested s.den
  have hgraph : A p = A q * graphAxis u v i := by
    apply sub_eq_zero.mp
    apply actualGraph_point_sep hD hne hreg
    intro z hz
    simp only [map_sub, map_mul, A, graph_real_point_on_target, graphRealPoint_axis]
    dsimp only [p, q]
    rw [sub_eq_zero]
    have hpn : eval ![(coords u v z).1,(coords u v z).2] (encodeNested s.num) =
        atPoint s.num (coords u v z) := by
      rw [encodeNested_eval]
    have hqn : eval ![(coords u v z).1,(coords u v z).2] (encodeNested s.den) =
        atPoint s.den (coords u v z) := by
      rw [encodeNested_eval]
    rw [hpn, hqn]
    have hh : s.eval (coords u v z) = sourceAxis i z := (hcoord _).trans (congrArg (sourceAxis i) (hleft hz))
    exact ((div_eq_iff (hs _ (hmap hz))).mp hh).trans (mul_comm _ _)
  obtain ⟨z₀,hz₀⟩ := hne
  obtain ⟨hu₀,hv₀⟩ := hreg z₀ hz₀
  let j := actualGraphToField u v (registered_den_nonzero u hu₀) (registered_den_nonzero v hv₀)
  let φ := actualTargetHom u v
  have hjφ (x : TargetPoly) : j (A x) = φ x :=
    RingHom.congr_fun (actual_target_field_map u v (registered_den_nonzero u hu₀) (registered_den_nonzero v hv₀)) x
  have he := congrArg j hgraph
  rw [map_mul, hjφ, hjφ, actualSourceAxis_field] at he
  have hd : φ q ≠ 0 := by
    intro h
    have hinj := actualGraphToField_inj u v (registered_den_nonzero u hu₀) (registered_den_nonzero v hv₀)
    have hg0 : A q = 0 := hinj (by rw [hjφ, h, map_zero])
    have hq' := congrArg (graphRealPoint u v z₀ hu₀ hv₀) hg0
    simp only [A, graph_real_point_on_target, map_zero, q, encodeNested_eval] at hq'
    exact hs _ (hmap hz₀) hq'
  have heq : encodedToField (X i) = φ p / φ q :=
    ((div_eq_iff hd).mpr (he.trans (mul_comm _ _))).symm
  have hR : Set.range (![u.inField,v.inField] : Fin 2 → FieldOfRat) =
      {u.inField,v.inField} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [← hR, IntermediateField.mem_adjoin_range_iff]
  exact ⟨p,q,heq⟩

theorem registered_reverse_field {u v a b : OMA.S_mo_221280.Rat} {D : Set Plane}
    (hD : IsOpen D) (hne : D.Nonempty) (hreg : regularOn u v D) (hreg' : regularOn a b Q)
    (hmap : MapsTo (coords u v) D Q) (hleft : LeftInvOn (coords a b) (coords u v) D) :
    IntermediateField.adjoin ℝ ({u.inField,v.inField} : Set FieldOfRat) = ⊤ := by
  let I := IntermediateField.adjoin ℝ ({u.inField,v.inField} : Set FieldOfRat)
  have hx (p : TwoVariableRing) : encodedToField p ∈ I := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show (C c : TwoVariableRing) = encodeNested (Polynomial.C (Polynomial.C c)) by
        simp [encodeNested,innerPolynomial], encodedToField_apply]
      change algebraMap Poly FieldOfRat (algebraMap ℝ Poly c) ∈ I
      rw [← IsScalarTower.algebraMap_apply]
      exact I.algebraMap_mem c
    | add p q hp hq =>
      rw [map_add]
      exact I.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact I.mul_mem hp (actualSourceAxis_generated hD hne hreg hreg' hmap hleft i)
  apply top_unique
  intro k _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective Poly k
  exact I.div_mem (by simpa using hx (encodeNested p)) (by simpa using hx (encodeNested q))

end
end Production41

theorem OMA.solution : type_of% @OMA.S_mo_221280.main := by
  intro D hD hcD
  constructor
  · rintro ⟨u,v,a,b,hreg,hreg',hmap,hmap',hleft,hright⟩
    refine ⟨u,v,hreg,hmap,?_,?_,?_⟩
    · exact Production41.registered_reverse_field hD hcD.nonempty hreg hreg' hmap hleft
    · exact Production41.registered_derivative_of_inverse hD u v a b hreg hreg' hmap hleft
    · exact Production41.registered_proper_of_inverse u v a b hreg' hmap' hleft hright
  · rintro ⟨u,v,h⟩
    exact Production41.registered_forward hD hcD u v h

