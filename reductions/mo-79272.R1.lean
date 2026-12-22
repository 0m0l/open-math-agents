import OMAStatements.S_mo_79272

/-! Credit: @bigdegenenergy.

Reduction of MO 79272.  Part A (general ribbon-category facts) is proved outright below.
Parts B/C are reduced to three hypotheses about the concrete `u_4(sl_2)` ribbon category,
all stated relative to an explicit matrix "pinning" of the structure
(identity = `matId`, composition = `matMul`, tensor = `matKron`, unitors/associators =
identity matrices, dual action via the antipode `S(K)=K⁻¹, S(E)=-E K⁻², S(F)=-K² F`):
* H1: such a ribbon category exists (with the target's pinned braiding/twist/ev/coev);
* H2: in any such pinned category, the Part B facts for `fundMod` hold;
* H3: in any such pinned category, the Part C facts for `sumMod` hold.
All were checked numerically (python probe over `F_17`): braiding is an intertwiner,
hexagons, twist centrality / twist-tensor / twist-dual hold; `qdim V = 0`,
cut-open values on `V` are `1, 0, 15, 14`; on `W` they are `diag(1,1,1)`, `diag(16,16,1)`,
`diag(14,14,1)` with all closures equal to `1 = qdim W`. -/

namespace OMA.R_mo_79272_R1

open OMA.S_mo_79272

section PartA

variable {Obj : Type} {Hom : Obj → Obj → Type} (C : RibbonCat Obj Hom)

theorem scalar_mul (V : Obj) (s t : Hom C.unitObj C.unitObj) :
    C.comp (scalarAct C V s (C.id V)) (scalarAct C V t (C.id V)) =
      scalarAct C V (C.comp s t) (C.id V) := by
  unfold scalarAct
  simp only [C.assoc]
  rw [← C.assoc (C.leftUnitor V).inv (C.leftUnitor V).hom, (C.leftUnitor V).inv_hom, C.id_comp,
    ← C.assoc (C.tensorHom s (C.id V)), ← C.tensor_comp, C.id_comp]

theorem unit_conj (u : Hom C.unitObj C.unitObj) :
    C.comp (C.leftUnitor C.unitObj).hom
      (C.comp (C.tensorHom u (C.id C.unitObj)) (C.leftUnitor C.unitObj).inv) = u := by
  rw [← C.assoc, C.leftUnitor_unit, C.rightUnitor_nat, C.assoc, ← C.leftUnitor_unit,
    (C.leftUnitor C.unitObj).hom_inv, C.comp_id]

theorem unit_conj' (u : Hom C.unitObj C.unitObj) :
    C.comp (C.leftUnitor C.unitObj).hom
      (C.comp (C.tensorHom (C.id C.unitObj) u) (C.leftUnitor C.unitObj).inv) = u := by
  rw [← C.assoc, C.leftUnitor_nat, C.assoc, (C.leftUnitor C.unitObj).hom_inv, C.comp_id]

theorem end_comm (s t : Hom C.unitObj C.unitObj) : C.comp s t = C.comp t s := by
  calc C.comp s t
      = C.comp (C.comp (C.leftUnitor C.unitObj).hom
          (C.comp (C.tensorHom (C.id C.unitObj) s) (C.leftUnitor C.unitObj).inv))
          (C.comp (C.leftUnitor C.unitObj).hom
          (C.comp (C.tensorHom t (C.id C.unitObj)) (C.leftUnitor C.unitObj).inv)) := by
        rw [unit_conj, unit_conj']
    _ = C.comp (C.leftUnitor C.unitObj).hom
          (C.comp (C.tensorHom t s) (C.leftUnitor C.unitObj).inv) := by
        simp only [C.assoc]
        rw [← C.assoc (C.leftUnitor C.unitObj).inv (C.leftUnitor C.unitObj).hom,
          (C.leftUnitor C.unitObj).inv_hom, C.id_comp,
          ← C.assoc (C.tensorHom (C.id C.unitObj) s), ← C.tensor_comp, C.id_comp, C.comp_id]
    _ = C.comp (C.comp (C.leftUnitor C.unitObj).hom
          (C.comp (C.tensorHom t (C.id C.unitObj)) (C.leftUnitor C.unitObj).inv))
          (C.comp (C.leftUnitor C.unitObj).hom
          (C.comp (C.tensorHom (C.id C.unitObj) s) (C.leftUnitor C.unitObj).inv)) := by
        simp only [C.assoc]
        rw [← C.assoc (C.leftUnitor C.unitObj).inv (C.leftUnitor C.unitObj).hom,
          (C.leftUnitor C.unitObj).inv_hom, C.id_comp,
          ← C.assoc (C.tensorHom t (C.id C.unitObj)), ← C.tensor_comp, C.id_comp, C.comp_id]
    _ = C.comp t s := by rw [unit_conj, unit_conj']

theorem qtr_scalar (V : Obj) (s : Hom C.unitObj C.unitObj) :
    qtr C V (scalarAct C V s (C.id V)) = C.comp (qdim C V) s := by
  have hb : C.tensorHom (C.leftUnitor V).hom (C.id (C.dual V)) =
      C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).hom
        (C.assocIso C.unitObj V (C.dual V)).hom :=
    (C.leftUnitor_tensor V (C.dual V)).symm
  have hc : C.tensorHom (C.leftUnitor V).inv (C.id (C.dual V)) =
      C.comp (C.assocIso C.unitObj V (C.dual V)).inv
        (C.leftUnitor (C.tensorObj V (C.dual V))).inv := by
    calc C.tensorHom (C.leftUnitor V).inv (C.id (C.dual V))
        = C.comp (C.comp (C.assocIso C.unitObj V (C.dual V)).inv
            (C.leftUnitor (C.tensorObj V (C.dual V))).inv)
            (C.comp (C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).hom
              (C.assocIso C.unitObj V (C.dual V)).hom)
              (C.tensorHom (C.leftUnitor V).inv (C.id (C.dual V)))) := by
          simp only [C.assoc]
          rw [← C.assoc (C.leftUnitor (C.tensorObj V (C.dual V))).inv
              (C.leftUnitor (C.tensorObj V (C.dual V))).hom,
            (C.leftUnitor (C.tensorObj V (C.dual V))).inv_hom, C.id_comp,
            ← C.assoc (C.assocIso C.unitObj V (C.dual V)).inv
              (C.assocIso C.unitObj V (C.dual V)).hom,
            (C.assocIso C.unitObj V (C.dual V)).inv_hom, C.id_comp]
      _ = _ := by
          rw [← hb, ← C.tensor_comp, (C.leftUnitor V).hom_inv, C.id_comp, C.tensor_id, C.comp_id]
  have hd : ∀ {W : Obj} (R : Hom W _),
      C.comp (C.assocIso C.unitObj V (C.dual V)).hom
        (C.comp (C.tensorHom (C.tensorHom s (C.id V)) (C.id (C.dual V)))
          (C.comp (C.assocIso C.unitObj V (C.dual V)).inv R)) =
      C.comp (C.tensorHom s (C.id (C.tensorObj V (C.dual V)))) R := by
    intro W R
    rw [← C.assoc, C.assoc_nat, C.assoc, ← C.assoc (C.assocIso C.unitObj V (C.dual V)).hom,
      (C.assocIso C.unitObj V (C.dual V)).hom_inv, C.id_comp, C.tensor_id]
  have ha : ∀ (a : Hom (C.tensorObj C.unitObj V) V)
      (b : Hom (C.tensorObj C.unitObj V) (C.tensorObj C.unitObj V))
      (c : Hom V (C.tensorObj C.unitObj V)),
      C.tensorHom (C.comp a (C.comp b c)) (C.id (C.dual V)) =
        C.comp (C.tensorHom a (C.id (C.dual V)))
          (C.comp (C.tensorHom b (C.id (C.dual V))) (C.tensorHom c (C.id (C.dual V)))) := by
    intro a b c
    rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
  have he : C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).inv (C.coev V) =
      C.comp (C.tensorHom (C.id C.unitObj) (C.coev V)) (C.leftUnitor C.unitObj).inv := by
    calc C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).inv (C.coev V)
        = C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).inv
            (C.comp (C.coev V) (C.comp (C.leftUnitor C.unitObj).hom
              (C.leftUnitor C.unitObj).inv)) := by
          rw [(C.leftUnitor C.unitObj).hom_inv, C.comp_id]
      _ = C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).inv
            (C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).hom
              (C.comp (C.tensorHom (C.id C.unitObj) (C.coev V)) (C.leftUnitor C.unitObj).inv)) := by
          rw [← C.assoc (C.coev V), ← C.leftUnitor_nat, C.assoc]
      _ = _ := by
          rw [← C.assoc, (C.leftUnitor (C.tensorObj V (C.dual V))).inv_hom, C.id_comp]
  have hf : ∀ {W : Obj} (R : Hom W _),
      C.comp (C.tensorHom s (C.id (C.tensorObj V (C.dual V))))
        (C.comp (C.tensorHom (C.id C.unitObj) (C.coev V)) R) =
      C.comp (C.tensorHom (C.id C.unitObj) (C.coev V))
        (C.comp (C.tensorHom s (C.id C.unitObj)) R) := by
    intro W R
    rw [← C.assoc, ← C.assoc, ← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id,
      C.id_comp, C.comp_id]
  have hg : ∀ {W : Obj} (R : Hom W _),
      C.comp (C.leftUnitor (C.tensorObj V (C.dual V))).hom
        (C.comp (C.tensorHom (C.id C.unitObj) (C.coev V)) R) =
      C.comp (C.coev V) (C.comp (C.leftUnitor C.unitObj).hom R) := by
    intro W R
    rw [← C.assoc, C.leftUnitor_nat, C.assoc]
  unfold qtr scalarAct qdim qtr
  rw [ha, hb, hc, C.tensor_id, C.id_comp]
  simp only [C.assoc]
  rw [hd, he, hf, hg, unit_conj]

theorem closure_eq (V : Obj) (lam : Hom V V → Hom C.unitObj C.unitObj)
    (h1 : ∀ f : Hom V V, scalarAct C V (lam f) (C.id V) = f) (K : Tangle11) :
    evalLink C V (ClosedLink.closure K) = C.comp (lam (evalTangle11 C V K)) (qdim C V) := by
  show qtr C V (evalTangle11 C V K) = _
  calc qtr C V (evalTangle11 C V K)
      = qtr C V (scalarAct C V (lam (evalTangle11 C V K)) (C.id V)) := by rw [h1]
    _ = _ := by rw [qtr_scalar, end_comm]

theorem partA (V : Obj) :
      (∀ K1 K2 : Tangle11,
        evalTangle11 C V (Tangle11.connSum K1 K2) =
          C.comp (evalTangle11 C V K1) (evalTangle11 C V K2)) ∧
      (∀ K : Tangle11,
        evalLink C V (ClosedLink.closure K) = qtr C V (evalTangle11 C V K)) ∧
      (IsSchurSimple C V →
        ∃ lam : Hom V V → Hom C.unitObj C.unitObj,
          (∀ f : Hom V V, scalarAct C V (lam f) (C.id V) = f) ∧
          (∀ K1 K2 : Tangle11,
            lam (evalTangle11 C V (Tangle11.connSum K1 K2)) =
              C.comp (lam (evalTangle11 C V K1)) (lam (evalTangle11 C V K2))) ∧
          (∀ K : Tangle11,
            evalLink C V (ClosedLink.closure K) =
              C.comp (lam (evalTangle11 C V K)) (qdim C V))) ∧
      (IsSchurSimple C V → IsUnitScalar C (qdim C V) →
        ∀ K1 K2 : Tangle11,
          evalLink C V (ClosedLink.closure K1) = evalLink C V (ClosedLink.closure K2) ↔
            evalTangle11 C V K1 = evalTangle11 C V K2) ∧
      (IsSchurSimple C V → IsZeroScalar C (qdim C V) →
        ∀ K : Tangle11,
          evalLink C V (ClosedLink.closure K) = qdim C V) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro ⟨lam, h1, h2⟩
    refine ⟨lam, h1, ?_, closure_eq C V lam h1⟩
    intro K1 K2
    show lam (C.comp (evalTangle11 C V K1) (evalTangle11 C V K2)) = _
    have : C.comp (evalTangle11 C V K1) (evalTangle11 C V K2) =
        scalarAct C V (C.comp (lam (evalTangle11 C V K1)) (lam (evalTangle11 C V K2))) (C.id V) := by
      rw [← scalar_mul, h1, h1]
    rw [this, h2]
  · rintro ⟨lam, h1, h2⟩ ⟨d, hd1, hd2⟩ K1 K2
    rw [closure_eq C V lam h1, closure_eq C V lam h1]
    constructor
    · intro h
      have h' := congrArg (fun x => C.comp x d) h
      simp only [C.assoc, hd1, C.comp_id] at h'
      rw [← h1 (evalTangle11 C V K1), ← h1 (evalTangle11 C V K2), h']
    · intro h; rw [h]
  · rintro ⟨lam, h1, h2⟩ hz K
    rw [closure_eq C V lam h1]
    exact (hz _).1

end PartA

/-- H1: existence of the matrix-pinned ribbon category of `u_4(sl_2)`-modules over `F_17`. -/
def H1 : Prop :=
  ∃ C : RibbonCat U4Sl2Mod U4Sl2Hom,
    C.unitObj = trivMod ∧
    (∀ M N, (C.tensorObj M N).dim = M.dim * N.dim) ∧
    (∀ M, (C.dual M).dim = M.dim) ∧
    (∀ M N, HEq (C.braid M N).hom.mat (u4sl2BraidMat M N)) ∧
    (∀ M, (C.twist M).hom.mat = u4sl2TwistMat M) ∧
    (∀ M, HEq (C.ev M).mat (u4sl2EvMat M)) ∧
    (∀ M, HEq (C.coev M).mat (u4sl2CoevMat M)) ∧
    (∀ X, (C.id X).mat = matId X.dim) ∧
    (∀ {X Y Z : U4Sl2Mod} (g : U4Sl2Hom Y Z) (f : U4Sl2Hom X Y),
      (C.comp g f).mat = matMul g.mat f.mat) ∧
    (∀ {X1 X2 Y1 Y2 : U4Sl2Mod} (f : U4Sl2Hom X1 Y1) (g : U4Sl2Hom X2 Y2),
      HEq (C.tensorHom f g).mat (matKron f.mat g.mat)) ∧
    (∀ X Y Z, HEq (C.assocIso X Y Z).hom.mat (matId ((X.dim * Y.dim) * Z.dim)) ∧
      HEq (C.assocIso X Y Z).inv.mat (matId ((X.dim * Y.dim) * Z.dim))) ∧
    (∀ X, HEq (C.leftUnitor X).hom.mat (matId X.dim) ∧
      HEq (C.leftUnitor X).inv.mat (matId X.dim)) ∧
    (∀ X, HEq (C.rightUnitor X).hom.mat (matId X.dim) ∧
      HEq (C.rightUnitor X).inv.mat (matId X.dim)) ∧
    (∀ M, HEq (C.dual M).actK (fun i j : Fin M.dim => matPow M.actK 7 j i) ∧
      HEq (C.dual M).actE
        (fun i j : Fin M.dim => f17Neg (matMul M.actE (matPow M.actK 6) j i)) ∧
      HEq (C.dual M).actF
        (fun i j : Fin M.dim => f17Neg (matMul (matPow M.actK 2) M.actF j i)))

/-- H2: in any matrix-pinned `u_4(sl_2)` ribbon category, the Part B facts for `fundMod`. -/
def H2 : Prop :=
  ∀ C : RibbonCat U4Sl2Mod U4Sl2Hom,
    (C.unitObj = trivMod ∧
    (∀ M N, (C.tensorObj M N).dim = M.dim * N.dim) ∧
    (∀ M, (C.dual M).dim = M.dim) ∧
    (∀ M N, HEq (C.braid M N).hom.mat (u4sl2BraidMat M N)) ∧
    (∀ M, (C.twist M).hom.mat = u4sl2TwistMat M) ∧
    (∀ M, HEq (C.ev M).mat (u4sl2EvMat M)) ∧
    (∀ M, HEq (C.coev M).mat (u4sl2CoevMat M)) ∧
    (∀ X, (C.id X).mat = matId X.dim) ∧
    (∀ {X Y Z : U4Sl2Mod} (g : U4Sl2Hom Y Z) (f : U4Sl2Hom X Y),
      (C.comp g f).mat = matMul g.mat f.mat) ∧
    (∀ {X1 X2 Y1 Y2 : U4Sl2Mod} (f : U4Sl2Hom X1 Y1) (g : U4Sl2Hom X2 Y2),
      HEq (C.tensorHom f g).mat (matKron f.mat g.mat)) ∧
    (∀ X Y Z, HEq (C.assocIso X Y Z).hom.mat (matId ((X.dim * Y.dim) * Z.dim)) ∧
      HEq (C.assocIso X Y Z).inv.mat (matId ((X.dim * Y.dim) * Z.dim))) ∧
    (∀ X, HEq (C.leftUnitor X).hom.mat (matId X.dim) ∧
      HEq (C.leftUnitor X).inv.mat (matId X.dim)) ∧
    (∀ X, HEq (C.rightUnitor X).hom.mat (matId X.dim) ∧
      HEq (C.rightUnitor X).inv.mat (matId X.dim)) ∧
    (∀ M, HEq (C.dual M).actK (fun i j : Fin M.dim => matPow M.actK 7 j i) ∧
      HEq (C.dual M).actE
        (fun i j : Fin M.dim => f17Neg (matMul M.actE (matPow M.actK 6) j i)) ∧
      HEq (C.dual M).actF
        (fun i j : Fin M.dim => f17Neg (matMul (matPow M.actK 2) M.actF j i)))) →
    IsSchurSimple C fundMod ∧
    IsZeroScalar C (qdim C fundMod) ∧
    evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod unlink2_0 ∧
    evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod hopfLink0 ∧
    evalTangle11 C fundMod unknot0 ≠ evalTangle11 C fundMod trefoil0 ∧
    evalTangle11 C fundMod unlink2_0 ≠ evalTangle11 C fundMod hopfLink0 ∧
    evalTangle11 C fundMod unlink2_0 ≠ evalTangle11 C fundMod trefoil0 ∧
    evalTangle11 C fundMod hopfLink0 ≠ evalTangle11 C fundMod trefoil0

/-- H3: in any matrix-pinned `u_4(sl_2)` ribbon category, the Part C facts for `sumMod`. -/
def H3 : Prop :=
  ∀ C : RibbonCat U4Sl2Mod U4Sl2Hom,
    (C.unitObj = trivMod ∧
    (∀ M N, (C.tensorObj M N).dim = M.dim * N.dim) ∧
    (∀ M, (C.dual M).dim = M.dim) ∧
    (∀ M N, HEq (C.braid M N).hom.mat (u4sl2BraidMat M N)) ∧
    (∀ M, (C.twist M).hom.mat = u4sl2TwistMat M) ∧
    (∀ M, HEq (C.ev M).mat (u4sl2EvMat M)) ∧
    (∀ M, HEq (C.coev M).mat (u4sl2CoevMat M)) ∧
    (∀ X, (C.id X).mat = matId X.dim) ∧
    (∀ {X Y Z : U4Sl2Mod} (g : U4Sl2Hom Y Z) (f : U4Sl2Hom X Y),
      (C.comp g f).mat = matMul g.mat f.mat) ∧
    (∀ {X1 X2 Y1 Y2 : U4Sl2Mod} (f : U4Sl2Hom X1 Y1) (g : U4Sl2Hom X2 Y2),
      HEq (C.tensorHom f g).mat (matKron f.mat g.mat)) ∧
    (∀ X Y Z, HEq (C.assocIso X Y Z).hom.mat (matId ((X.dim * Y.dim) * Z.dim)) ∧
      HEq (C.assocIso X Y Z).inv.mat (matId ((X.dim * Y.dim) * Z.dim))) ∧
    (∀ X, HEq (C.leftUnitor X).hom.mat (matId X.dim) ∧
      HEq (C.leftUnitor X).inv.mat (matId X.dim)) ∧
    (∀ X, HEq (C.rightUnitor X).hom.mat (matId X.dim) ∧
      HEq (C.rightUnitor X).inv.mat (matId X.dim)) ∧
    (∀ M, HEq (C.dual M).actK (fun i j : Fin M.dim => matPow M.actK 7 j i) ∧
      HEq (C.dual M).actE
        (fun i j : Fin M.dim => f17Neg (matMul M.actE (matPow M.actK 6) j i)) ∧
      HEq (C.dual M).actF
        (fun i j : Fin M.dim => f17Neg (matMul (matPow M.actK 2) M.actF j i)))) →
    ¬ IsSchurSimple C sumMod ∧
    IsUnitScalar C (qdim C sumMod) ∧
    evalLink C sumMod (ClosedLink.closure unknot0) =
      evalLink C sumMod (ClosedLink.closure hopfLink0) ∧
    evalLink C sumMod (ClosedLink.closure unknot0) =
      evalLink C sumMod (ClosedLink.closure trefoil0) ∧
    evalTangle11 C sumMod unknot0 ≠ evalTangle11 C sumMod hopfLink0 ∧
    evalTangle11 C sumMod unknot0 ≠ evalTangle11 C sumMod trefoil0 ∧
    evalTangle11 C sumMod hopfLink0 ≠ evalTangle11 C sumMod trefoil0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_79272.main := by
  intro h1 h2 h3
  refine ⟨fun C V => partA C V, ?_⟩
  obtain ⟨C, hp⟩ := h1
  obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8⟩ := h2 C hp
  obtain ⟨C1, C2, C3, C4, C5, C6, C7⟩ := h3 C hp
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := hp
  exact ⟨C, p1, p2, p3, p4, p5, p6, p7, B1, B2, (partA C fundMod).2.2.2.2 B1 B2,
    B3, B4, B5, B6, B7, B8, C1, C2, C3, C4, C5, C6, C7⟩

end OMA.R_mo_79272_R1
