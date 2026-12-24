import OMAStatements.S_mo_463260

open OMA.S_mo_463260 CategoryTheory

namespace OMA.P_mo_463260

lemma step (n r : ℕ) (hr : r < n + 1) :
    ⁅shift n, columnUnit n r⁆ = columnUnit n (r+1) := by
  classical
  ext i j
  rw [Ring.lie_def]
  simp only [Matrix.sub_apply, Matrix.mul_apply, shift, columnUnit, Matrix.of_apply]
  have hz : (∑ k : Fin (n+1), (if i.val = r ∧ k.val = 0 then (1:ℝ) else 0) *
      (if k.val = j.val + 1 then 1 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs <;> simp_all <;> omega
  rw [hz, sub_zero]
  rw [Finset.sum_eq_single (⟨r,hr⟩ : Fin (n+1))]
  · simp [← ite_and, and_comm]
  · intro k hk hne
    have h : k.val ≠ r := fun e => hne (Fin.ext e)
    simp [h]
  · simp

lemma cols (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n => columnUnit n (i.val+1)) := by
  let P : Mat n →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun A i => A i.succ 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearIndependent.of_comp P
  convert (Pi.basisFun ℝ (Fin n)).linearIndependent using 1
  ext i j
  change (columnUnit n (i.val+1)) j.succ 0 = _
  rw [Pi.basisFun_apply, Pi.single_apply]
  by_cases h : i = j
  · subst j
    simp [columnUnit]
  · have h' : j.val ≠ i.val := fun e => h ((Fin.ext e).symm)
    simp [columnUnit, h, Ne.symm h, h']

lemma coords_nat {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {B : D ⥤ RealFibers} (T : ConstantBundles F B)
    {L K : FiniteRealLie} (z : L ⟶ K) :
    (T.coords L).inv ≫ B.map (F.map (T.lie.map z)) =
      trivialFibers.map (forgetConstant.map z) ≫ (T.coords K).inv := by
  have h := T.forgetIso.inv.naturality z
  have h' := T.fibersIso.inv.naturality (forgetConstant.map z)
  change T.vec.map (forgetConstant.map z) ≫ (T.forgetIso.app K).inv =
    (T.forgetIso.app L).inv ≫ F.map (T.lie.map z) at h
  change trivialFibers.map (forgetConstant.map z) ≫ (T.fibersIso.app (forgetConstant.obj K)).inv =
    (T.fibersIso.app (forgetConstant.obj L)).inv ≫ B.map (T.vec.map (forgetConstant.map z)) at h'
  simp only [ConstantBundles.coords, Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
  rw [← B.map_comp, ← h, B.map_comp, ← Category.assoc, ← h', Category.assoc]

end OMA.P_mo_463260

open OMA.P_mo_463260

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_463260.main := by
  classical
  intro C D _ _ F B T G R h
  obtain ⟨J⟩ := h
  let Y := T.vec.obj plane
  let X := R.obj Y
  let E := B.obj (F.obj X)
  let b (n : ℕ) : F.obj (T.lie.obj (matrixLie n)) ⟶ Y :=
    (T.forgetIso.app (matrixLie n)).hom ≫ T.vec.map (matrixTest n)
  let f (n : ℕ) : T.lie.obj (matrixLie n) ⟶ X :=
    J.homEquiv _ _ (b n)
  let a (n : ℕ) : trivialFibers.obj (forgetConstant.obj (matrixLie n)) ⟶ E :=
    (T.coords (matrixLie n)).inv ≫ B.map (F.map (f n))
  let c : E ⟶ trivialFibers.obj plane := B.map (J.counit.app Y) ≫ (T.fibersIso.app plane).hom
  have hc (n : ℕ) : a n ≫ c = trivialFibers.map (matrixTest n) := by
    have hf : F.map (f n) ≫ J.counit.app Y = b n :=
      (J.homEquiv _ _).symm_apply_apply (b n)
    dsimp only [a, c]
    rw [Category.assoc, ← Category.assoc (B.map (F.map (f n))), ← B.map_comp, hf]
    have he : (T.forgetIso.app (matrixLie n)).inv ≫ b n = T.vec.map (matrixTest n) := by
      unfold b
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    unfold ConstantBundles.coords
    rw [Iso.trans_inv, Functor.mapIso_inv]
    simp only [Category.assoc]
    rw [← Category.assoc (B.map (T.forgetIso.app (matrixLie n)).inv), ← B.map_comp, he]
    have hn := T.fibersIso.hom.naturality (matrixTest n)
    change B.map (T.vec.map (matrixTest n)) ≫ (T.fibersIso.app plane).hom =
      (T.fibersIso.app (forgetConstant.obj (matrixLie n))).hom ≫ trivialFibers.map (matrixTest n) at hn
    rw [hn, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hb (n : ℕ) : (a n).base (0 : ℝ) = (a 0).base (0 : ℝ) := by
    let z : matrixLie 0 ⟶ matrixLie n := (0 : (matrixLie n).carrier →ₗ⁅ℝ⁆ (matrixLie 0).carrier)
    let w : matrixLie 0 ⟶ matrixLie 0 := (0 : (matrixLie 0).carrier →ₗ⁅ℝ⁆ (matrixLie 0).carrier)
    have hz : F.map (T.lie.map z) ≫ b n = F.map (T.lie.map w) ≫ b 0 := by
      have hz' := T.forgetIso.hom.naturality z
      have hw' := T.forgetIso.hom.naturality w
      change F.map (T.lie.map z) ≫ (T.forgetIso.app (matrixLie n)).hom =
        (T.forgetIso.app (matrixLie 0)).hom ≫ T.vec.map (forgetConstant.map z) at hz' 
      change F.map (T.lie.map w) ≫ (T.forgetIso.app (matrixLie 0)).hom =
        (T.forgetIso.app (matrixLie 0)).hom ≫ T.vec.map (forgetConstant.map w) at hw' 
      unfold b
      rw [← Category.assoc, hz', Category.assoc, ← T.vec.map_comp,
        ← Category.assoc, hw', Category.assoc, ← T.vec.map_comp]
      congr 1
    have hf : T.lie.map z ≫ f n = T.lie.map w ≫ f 0 := by
      rw [← J.homEquiv_naturality_left, ← J.homEquiv_naturality_left, hz]
    have ha : trivialFibers.map (forgetConstant.map z) ≫ a n =
        trivialFibers.map (forgetConstant.map w) ≫ a 0 := by
      unfold a
      rw [← Category.assoc, ← coords_nat, Category.assoc, ← B.map_comp, ← F.map_comp,
        ← Category.assoc, ← coords_nat, Category.assoc, ← B.map_comp, ← F.map_comp, hf]
    exact congrArg (fun g : trivialFibers.obj (forgetConstant.obj (matrixLie 0)) ⟶ E => g.base (0 : ℝ)) ha
  let N := Module.finrank ℝ (E.fiber ((a 0).base (0 : ℝ))).carrier + 1
  let x := (a N).base (0 : ℝ)
  let H := G.germs X x
  let l : (E.fiber x).carrier →ₗ[ℝ] Mat N := (a N).back (0 : ℝ)
  let t := (T.coords (matrixLie N)).inv.base (0 : ℝ)
  let phi : H.carrier →ₗ⁅ℝ⁆ (matrixLie N).carrier :=
    (G.evalConstant (matrixLie N)).comp (G.pull (f N) t)
  have hp (s : H.carrier) : phi s = l (H.eval s) := by
    change G.evalConstant (matrixLie N) (G.pull (f N) t s) = _
    rw [G.evalConstant_apply, G.pull_eval]
    rfl
  obtain ⟨u, hu⟩ := H.eval_surjective ((c.back x) (1,0))
  obtain ⟨v, hv⟩ := H.eval_surjective ((c.back x) (0,1))
  have hu' : phi u = shift N := by
    rw [hp, hu]
    have e := congrArg (fun g : trivialFibers.obj (forgetConstant.obj (matrixLie N)) ⟶
      trivialFibers.obj plane => g.back (0 : ℝ) (1,0)) (hc N)
    change l (c.back x (1,0)) = matrixLinear N (1,0) at e
    rw [e]
    simp [matrixLinear] <;> rfl
  have hv' : phi v = columnUnit N 1 := by
    rw [hp, hv]
    have e := congrArg (fun g : trivialFibers.obj (forgetConstant.obj (matrixLie N)) ⟶
      trivialFibers.obj plane => g.back (0 : ℝ) (0,1)) (hc N)
    change l (c.back x (0,1)) = matrixLinear N (0,1) at e
    rw [e]
    simp [matrixLinear] <;> rfl
  let q : ℕ → H.carrier := Nat.rec v (fun _ y => ⁅u,y⁆)
  have hq (i : ℕ) (hi : i < N) : phi (q i) = columnUnit N (i+1) := by
    induction i with
    | zero => exact hv'
    | succ i ih =>
      change phi ⁅u, q i⁆ = _
      rw [LieHom.map_lie, hu', ih (by omega)]
      exact step N (i+1) (by omega)
  have hli : LinearIndependent ℝ (fun i : Fin N => H.eval (q i.val)) := by
    apply LinearIndependent.of_comp l
    convert cols N using 1
    funext i
    exact (hp (q i.val)).symm.trans (hq i.val i.isLt)
  have hdim := hli.fintype_card_le_finrank
  have hx : Module.finrank ℝ (E.fiber x).carrier = Module.finrank ℝ (E.fiber ((a 0).base (0 : ℝ))).carrier :=
    congrArg (fun y => Module.finrank ℝ (E.fiber y).carrier) (hb N)
  simp only [Fintype.card_fin] at hdim
  change N ≤ Module.finrank ℝ (E.fiber x).carrier at hdim
  rw [hx] at hdim
  omega
