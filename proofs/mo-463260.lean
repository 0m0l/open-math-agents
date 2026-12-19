import OMAStatements.S_mo_463260

open CategoryTheory
open OMA.S_mo_463260

noncomputable section

namespace OMA.P_mo_463260

private def iteratedBracket {L : Type*} [LieRing L] (x y : L) : ℕ → L
  | 0 => y
  | i + 1 => ⁅x, iteratedBracket x y i⁆

private theorem map_iteratedBracket {L K : Type*}
    [LieRing L] [LieRing K] [LieAlgebra ℝ L] [LieAlgebra ℝ K]
    (f : L →ₗ⁅ℝ⁆ K) (x y : L) (i : ℕ) :
    f (iteratedBracket x y i) = iteratedBracket (f x) (f y) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [iteratedBracket, LieHom.map_lie, ih]

private theorem shift_bracket (n row : ℕ) (hrow : row < n + 1) :
    ⁅shift n, columnUnit n row⁆ = columnUnit n (row + 1) := by
  let r : Fin (n + 1) := ⟨row, hrow⟩
  have hleft : shift n * columnUnit n row = columnUnit n (row + 1) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · by_cases hi : i.val = row + 1 <;> simp [r, shift, columnUnit, hi]
    · intro l _ hl
      have hv : l.val ≠ row := fun h => hl (Fin.ext h)
      simp [columnUnit, hv]
    · simp
  have hright : columnUnit n row * shift n = 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [shift]
    · intro l _ hl
      simp [columnUnit, hl]
    · simp
  change shift n * columnUnit n row - columnUnit n row * shift n = columnUnit n (row + 1)
  rw [hleft, hright, sub_zero]

private theorem matrix_words (n i : ℕ) (hi : i < n) :
    iteratedBracket (shift n) (columnUnit n 1) i = columnUnit n (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iteratedBracket, ih (by omega), shift_bracket n (i + 1) (by omega)]

private def firstColumn (n : ℕ) : Mat n →ₗ[ℝ] (Fin n → ℝ) where
  toFun M i := M i.succ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rank_bound {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] {n : ℕ}
    (eval : L →ₗ[ℝ] V) (f : L →ₗ⁅ℝ⁆ Mat n) (back : V →ₗ[ℝ] Mat n)
    (compat : ∀ s, f s = back (eval s))
    (a b : L) (ha : f a = shift n) (hb : f b = columnUnit n 1) :
    n ≤ Module.finrank ℝ V := by
  let words : Fin n → V := fun i => eval (iteratedBracket a b i.val)
  let view := (firstColumn n).comp back
  have hview : (fun i => view (words i)) = Pi.basisFun ℝ (Fin n) := by
    funext i j
    change back (eval (iteratedBracket a b i.val)) j.succ 0 = Pi.basisFun ℝ (Fin n) i j
    rw [← compat, map_iteratedBracket, ha, hb, matrix_words n i.val i.isLt]
    by_cases hij : j = i
    · subst j
      simp [columnUnit, Pi.basisFun_apply]
    · have hv : j.val ≠ i.val := fun h => hij (Fin.ext h)
      simp [columnUnit, Pi.basisFun_apply, hv, hij]
  have hlin : LinearIndependent ℝ words := by
    apply LinearIndependent.of_comp view
    change LinearIndependent ℝ (fun i => view (words i))
    rw [hview]
    exact (Pi.basisFun ℝ (Fin n)).linearIndependent
  simpa using hlin.fintype_card_le_finrank

private theorem coords_natural {C D : Type*} [Category C] [Category D]
    {forget : C ⥤ D} {fibers : D ⥤ RealFibers} (T : ConstantBundles forget fibers)
    {L K : FiniteRealLie} (q : L ⟶ K) :
    fibers.map (forget.map (T.lie.map q)) ≫ (T.coords K).hom =
      (T.coords L).hom ≫ trivialFibers.map (forgetConstant.map q) := by
  have h₁ := T.forgetIso.hom.naturality q
  have h₂ := T.fibersIso.hom.naturality (forgetConstant.map q)
  change forget.map (T.lie.map q) ≫ (T.forgetIso.app K).hom =
    (T.forgetIso.app L).hom ≫ T.vec.map (forgetConstant.map q) at h₁
  change fibers.map (T.vec.map (forgetConstant.map q)) ≫
    (T.fibersIso.app (forgetConstant.obj K)).hom =
      (T.fibersIso.app (forgetConstant.obj L)).hom ≫ trivialFibers.map (forgetConstant.map q) at h₂
  simp only [ConstantBundles.coords, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc (fibers.map (forget.map (T.lie.map q))), ← fibers.map_comp,
    h₁, fibers.map_comp, Category.assoc, h₂]

private def zeroLie (n : ℕ) : matrixLie 1 ⟶ matrixLie n :=
  (0 : Mat n →ₗ⁅ℝ⁆ Mat 1)

private def testLens {C D : Type*} [Category C] [Category D]
    {forget : C ⥤ D} {fibers : D ⥤ RealFibers} (T : ConstantBundles forget fibers)
    {L : FiniteRealLie} (q : forgetConstant.obj L ⟶ plane) :
    forget.obj (T.lie.obj L) ⟶ T.vec.obj plane :=
  T.forgetIso.hom.app L ≫ T.vec.map q

private theorem testLens_coords {C D : Type*} [Category C] [Category D]
    {forget : C ⥤ D} {fibers : D ⥤ RealFibers} (T : ConstantBundles forget fibers)
    {L : FiniteRealLie} (q : forgetConstant.obj L ⟶ plane) :
    fibers.map (testLens T q) ≫ T.fibersIso.hom.app plane =
      (T.coords L).hom ≫ trivialFibers.map q := by
  have h := T.fibersIso.hom.naturality q
  change fibers.map (T.vec.map q) ≫ T.fibersIso.hom.app plane =
    T.fibersIso.hom.app (forgetConstant.obj L) ≫ trivialFibers.map q at h
  simp only [testLens, Functor.map_comp, ConstantBundles.coords, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [h]
  rfl

private theorem zero_composite {C D : Type*} [Category C] [Category D]
    {forget : C ⥤ D} {fibers : D ⥤ RealFibers} (T : ConstantBundles forget fibers) (n : ℕ) :
    forget.map (T.lie.map (zeroLie n)) ≫ testLens T (matrixTest n) =
      testLens T (L := matrixLie 1) (0 : (ℝ × ℝ) →ₗ[ℝ] Mat 1) := by
  have h := T.forgetIso.hom.naturality (zeroLie n)
  change forget.map (T.lie.map (zeroLie n)) ≫ T.forgetIso.hom.app (matrixLie n) =
    T.forgetIso.hom.app (matrixLie 1) ≫ T.vec.map (forgetConstant.map (zeroLie n)) at h
  simp only [testLens, ← Category.assoc, h]
  rw [Category.assoc, ← T.vec.map_comp]
  congr 2

theorem application : type_of% @OMA.S_mo_463260.main := by
  intro C D _ _ forget fibers T G right hadj
  obtain ⟨adj⟩ := hadj
  let I := T.vec.obj plane
  let A := right.obj I
  let z := (adj.homEquiv (T.lie.obj (matrixLie 1)) I)
    (testLens T (L := matrixLie 1) (0 : (ℝ × ℝ) →ₗ[ℝ] Mat 1))
  let E := fibers.obj (forget.obj A)
  let g₀ := (T.coords (matrixLie 1)).inv ≫ fibers.map (forget.map z)
  let m₀ : E.Base := g₀.base (0 : ℝ)
  -- Naturality forces all matrix lifts to pass through this same point.
  let n := Module.finrank ℝ (E.fiber m₀).carrier + 2
  let f := (adj.homEquiv (T.lie.obj (matrixLie n)) I) (testLens T (matrixTest n))
  let e : forget.obj A ⟶ I := adj.counit.app I
  have factoring : forget.map f ≫ e = testLens T (matrixTest n) := by
    rw [← adj.homEquiv_counit]
    exact Equiv.symm_apply_apply _ _
  have hz : T.lie.map (zeroLie n) ≫ f = z := by
    apply (adj.homEquiv (T.lie.obj (matrixLie 1)) I).symm.injective
    rw [adj.homEquiv_naturality_left_symm]
    simp only [f, z, Equiv.symm_apply_apply, zero_composite]
  let g := (T.coords (matrixLie n)).inv ≫ fibers.map (forget.map f)
  let j := fibers.map e ≫ T.fibersIso.hom.app plane
  have hgj : g ≫ j = trivialFibers.map (matrixTest n) := by
    simp only [g, j, Category.assoc]
    rw [← Category.assoc (fibers.map (forget.map f)), ← fibers.map_comp, factoring,
      testLens_coords, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hg₀ : g₀ = trivialFibers.map (forgetConstant.map (zeroLie n)) ≫ g := by
    dsimp only [g₀, g]
    rw [← hz, forget.map_comp, fibers.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    have hn := coords_natural T (zeroLie n)
    calc
      (T.coords (matrixLie 1)).inv ≫ fibers.map (forget.map (T.lie.map (zeroLie n))) =
          (T.coords (matrixLie 1)).inv ≫
            (fibers.map (forget.map (T.lie.map (zeroLie n))) ≫ (T.coords (matrixLie n)).hom) ≫
              (T.coords (matrixLie n)).inv := by simp [Category.assoc]
      _ = trivialFibers.map (forgetConstant.map (zeroLie n)) ≫ (T.coords (matrixLie n)).inv := by
        rw [hn]
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let m : E.Base := g.base (0 : ℝ)
  have hm : m₀ = m := by
    exact congrArg (fun q : (trivialFibers.obj (forgetConstant.obj (matrixLie 1))) ⟶ E =>
      q.base (0 : ℝ)) hg₀
  let x := (T.coords (matrixLie n)).inv.base (0 : ℝ)
  let germ := G.germs A m
  let test : germ.carrier →ₗ⁅ℝ⁆ Mat n :=
    (G.evalConstant (matrixLie n)).comp (G.pull f x)
  have htest (s : germ.carrier) : test s = g.back (0 : ℝ) (germ.eval s) := by
    change G.evalConstant (matrixLie n) (G.pull f x s) = _
    rw [G.evalConstant_apply, G.pull_eval]
    rfl
  obtain ⟨a, ha⟩ := germ.eval_surjective (j.back m ((1, 0) : ℝ × ℝ))
  obtain ⟨b, hb⟩ := germ.eval_surjective (j.back m ((0, 1) : ℝ × ℝ))
  have hcoeff (w : ℝ × ℝ) :
      g.back (0 : ℝ) (j.back m w) = matrixLinear n w := by
    exact congrArg (fun q : trivialFibers.obj (forgetConstant.obj (matrixLie n)) ⟶
      trivialFibers.obj plane => q.back (0 : ℝ) w) hgj
  have ha' : test a = shift n := by
    rw [htest, ha, hcoeff]
    simp [matrixLinear]
  have hb' : test b = columnUnit n 1 := by
    rw [htest, hb, hcoeff]
    simp [matrixLinear]
  have hdim : n ≤ Module.finrank ℝ (E.fiber m).carrier :=
    rank_bound germ.eval test (g.back (0 : ℝ)) htest a b ha' hb'
  rw [← hm] at hdim
  dsimp [n] at hdim
  omega

end OMA.P_mo_463260

theorem OMA.solution : type_of% @OMA.S_mo_463260.main :=
  OMA.P_mo_463260.application
