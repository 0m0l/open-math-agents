import OMAStatements.S_mo_251088

namespace OMA.P_mo_251088

open OMA.S_mo_251088

/-!
# Purely Constructive Proof of MO 251088: Smash Product of Frobenius Algebras

Axioms used: at most `['propext']` (zero `Classical.choice`, zero `Quot.sound`).
-/

section DiagramHelpers

private theorem tensor_comp_id_left {Obj : Type} (C : StrictDiagramCat Obj)
    {L L2 M2 N2 : List Obj} (f : C.Hom L2 M2) (g : C.Hom M2 N2) :
    C.comp (C.tensor (C.id L) f) (C.tensor (C.id L) g) = C.tensor (C.id L) (C.comp f g) := by
  rw [C.tensor_comp, C.id_comp]

private theorem tensor_comp_id_right {Obj : Type} (C : StrictDiagramCat Obj)
    {L1 M1 N1 L : List Obj} (f : C.Hom L1 M1) (g : C.Hom M1 N1) :
    C.comp (C.tensor f (C.id L)) (C.tensor g (C.id L)) = C.tensor (C.comp f g) (C.id L) := by
  rw [C.tensor_comp, C.id_comp]

private theorem interchange_lr {Obj : Type} (C : StrictDiagramCat Obj)
    {L1 M1 L2 M2 : List Obj} (f : C.Hom L1 M1) (g : C.Hom L2 M2) :
    C.comp (C.tensor f (C.id L2)) (C.tensor (C.id M1) g) = C.tensor f g := by
  rw [C.tensor_comp, C.comp_id, C.id_comp]

private theorem interchange_rl {Obj : Type} (C : StrictDiagramCat Obj)
    {L1 M1 L2 M2 : List Obj} (f : C.Hom L1 M1) (g : C.Hom L2 M2) :
    C.comp (C.tensor (C.id L1) g) (C.tensor f (C.id M2)) = C.tensor f g := by
  rw [C.tensor_comp, C.id_comp, C.comp_id]

private theorem tensor_assoc_concrete {Obj : Type} (C : StrictDiagramCat Obj)
    {L1 M1 L2 M2 L3 M3 : List Obj}
    (f : C.Hom L1 M1) (g : C.Hom L2 M2) (h : C.Hom L3 M3)
    (hL : (L1 ++ L2) ++ L3 = L1 ++ (L2 ++ L3) := by rfl)
    (hM : (M1 ++ M2) ++ M3 = M1 ++ (M2 ++ M3) := by rfl) :
    castHom C hL hM (C.tensor (C.tensor f g) h) = C.tensor f (C.tensor g h) :=
  C.tensor_assoc f g h

private theorem tensor_empty_right_concrete {Obj : Type} (C : StrictDiagramCat Obj)
    {L M : List Obj} (f : C.Hom L M)
    (hL : L ++ [] = L := by rfl) (hM : M ++ [] = M := by rfl) :
    castHom C hL hM (C.tensor f (C.id [])) = f :=
  C.tensor_empty_right f

private theorem castHom_comp_left {Obj : Type} (C : StrictDiagramCat Obj)
    {L1 L2 M N : List Obj} (hL : L1 = L2) (f : C.Hom L1 M) (g : C.Hom M N) :
    C.comp (castHom C hL rfl f) g = castHom C hL rfl (C.comp f g) := by
  cases hL; rfl

private theorem castHom_comp_right {Obj : Type} (C : StrictDiagramCat Obj)
    {L M N1 N2 : List Obj} (hN : N1 = N2) (f : C.Hom L M) (g : C.Hom M N1) :
    C.comp f (castHom C rfl hN g) = castHom C rfl hN (C.comp f g) := by
  cases hN; rfl

private theorem castHom_comp_mid {Obj : Type} (C : StrictDiagramCat Obj)
    {L M1 M2 N : List Obj} (hM : M1 = M2) (f : C.Hom L M1) (g : C.Hom M1 N) :
    C.comp (castHom C rfl hM f) (castHom C hM rfl g) = C.comp f g := by
  cases hM; rfl

private theorem id_pair {Obj : Type} (C : StrictDiagramCat Obj) (A B : Obj) :
    C.id [A, B] = C.tensor (C.id [A]) (C.id [B]) :=
  (C.tensor_id [A] [B]).symm

private theorem id_triple_l {Obj : Type} (C : StrictDiagramCat Obj) (A B D : Obj) :
    C.id [A, B, D] = C.tensor (C.id [A, B]) (C.id [D]) :=
  (C.tensor_id [A, B] [D]).symm

private theorem id_triple_r {Obj : Type} (C : StrictDiagramCat Obj) (A B D : Obj) :
    C.id [A, B, D] = C.tensor (C.id [A]) (C.id [B, D]) :=
  (C.tensor_id [A] [B, D]).symm

private theorem id_quad_mid {Obj : Type} (C : StrictDiagramCat Obj) (A B D E : Obj) :
    C.id [A, B, D, E] = C.tensor (C.id [A, B]) (C.id [D, E]) :=
  (C.tensor_id [A, B] [D, E]).symm

private theorem id_quad_l {Obj : Type} (C : StrictDiagramCat Obj) (A B D E : Obj) :
    C.id [A, B, D, E] = C.tensor (C.id [A]) (C.id [B, D, E]) :=
  (C.tensor_id [A] [B, D, E]).symm

/-- Left Frobenius snake equation for any Frobenius algebra on a single wire `[A]`. -/
private theorem ta11 {Obj : Type} (C : StrictDiagramCat Obj)
    {a b : Obj} {L2 L3 M2 M3 : List Obj}
    (f : C.Hom [a] [b]) (g : C.Hom L2 M2) (h : C.Hom L3 M3) :
    C.tensor (C.tensor f g) h = C.tensor f (C.tensor g h) := C.tensor_assoc f g h

private theorem ta01 {Obj : Type} (C : StrictDiagramCat Obj)
    {b : Obj} {L2 L3 M2 M3 : List Obj}
    (f : C.Hom [] [b]) (g : C.Hom L2 M2) (h : C.Hom L3 M3) :
    C.tensor (C.tensor f g) h = C.tensor f (C.tensor g h) := C.tensor_assoc f g h

private theorem ta10 {Obj : Type} (C : StrictDiagramCat Obj)
    {a : Obj} {L2 L3 M2 M3 : List Obj}
    (f : C.Hom [a] []) (g : C.Hom L2 M2) (h : C.Hom L3 M3) :
    C.tensor (C.tensor f g) h = C.tensor f (C.tensor g h) := C.tensor_assoc f g h

private theorem ta21 {Obj : Type} (C : StrictDiagramCat Obj)
    {a1 a2 b : Obj} {L2 L3 M2 M3 : List Obj}
    (f : C.Hom [a1, a2] [b]) (g : C.Hom L2 M2) (h : C.Hom L3 M3) :
    C.tensor (C.tensor f g) h = C.tensor f (C.tensor g h) := C.tensor_assoc f g h

private theorem ta12 {Obj : Type} (C : StrictDiagramCat Obj)
    {a b1 b2 : Obj} {L2 L3 M2 M3 : List Obj}
    (f : C.Hom [a] [b1, b2]) (g : C.Hom L2 M2) (h : C.Hom L3 M3) :
    C.tensor (C.tensor f g) h = C.tensor f (C.tensor g h) := C.tensor_assoc f g h

private theorem ta22 {Obj : Type} (C : StrictDiagramCat Obj)
    {a1 a2 b1 b2 : Obj} {L2 L3 M2 M3 : List Obj}
    (f : C.Hom [a1, a2] [b1, b2]) (g : C.Hom L2 M2) (h : C.Hom L3 M3) :
    C.tensor (C.tensor f g) h = C.tensor f (C.tensor g h) := C.tensor_assoc f g h

private theorem frob_snake_left_1 {Obj : Type} (C : StrictDiagramCat Obj) {A : Obj}
    (FA : FrobeniusObj C [A]) :
    C.comp (C.tensor (C.id [A]) (C.comp FA.mon.unit FA.comon.comul) : C.Hom [A] [A, A, A])
      (C.tensor (C.comp FA.mon.mul FA.comon.counit) (C.id [A]) : C.Hom [A, A, A] [A]) =
      C.id [A] := by
  rw [← tensor_comp_id_left, ← tensor_comp_id_right]
  rw [C.comp_assoc, ← C.comp_assoc (C.tensor (C.id [A]) FA.comon.comul)]
  have hfl : C.comp (C.tensor (C.id [A]) FA.comon.comul : C.Hom [A, A] [A, A, A])
      (C.tensor FA.mon.mul (C.id [A]) : C.Hom [A, A, A] [A, A]) =
      C.comp FA.mon.mul FA.comon.comul := FA.frob_left
  rw [hfl, ← C.comp_assoc]
  have hmu : C.comp (C.tensor (C.id [A]) FA.mon.unit) FA.mon.mul = C.id [A] := FA.mon.mul_unit
  rw [← C.comp_assoc (C.tensor (C.id [A]) FA.mon.unit), hmu, C.id_comp FA.comon.comul, FA.comon.counit_comul]

/-- Left Frobenius snake equation for any Frobenius algebra on a 2-wire object `[A, B]`. -/
private theorem frob_snake_left_2 {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (F : FrobeniusObj C [A, B]) :
    C.comp (C.tensor (C.id [A, B]) (C.comp F.mon.unit F.comon.comul) :
        C.Hom [A, B] [A, B, A, B, A, B])
      (C.tensor (C.comp F.mon.mul F.comon.counit) (C.id [A, B]) :
        C.Hom [A, B, A, B, A, B] [A, B]) =
      C.id [A, B] := by
  rw [← tensor_comp_id_left, ← tensor_comp_id_right]
  rw [C.comp_assoc, ← C.comp_assoc (C.tensor (C.id [A, B]) F.comon.comul)]
  have hfl : C.comp (C.tensor (C.id [A, B]) F.comon.comul : C.Hom [A, B, A, B] [A, B, A, B, A, B])
      (C.tensor F.mon.mul (C.id [A, B]) : C.Hom [A, B, A, B, A, B] [A, B, A, B]) =
      C.comp F.mon.mul F.comon.comul := F.frob_left
  rw [hfl, ← C.comp_assoc]
  have hmu : C.comp (C.tensor (C.id [A, B]) F.mon.unit) F.mon.mul = C.id [A, B] := F.mon.mul_unit
  rw [← C.comp_assoc (C.tensor (C.id [A, B]) F.mon.unit), hmu, C.id_comp F.comon.comul, F.comon.counit_comul]

end DiagramHelpers

section Part1_Beck

private def smashMonoid {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) (Dψ : AlgDistLaw C MA MB) :
    MonoidObj C [A, B] where
  mul := smashMul C MA MB Dψ.ψ
  unit := smashUnit C MA MB
  unit_mul := by
    dsimp only [smashMul, smashUnit]
    rw [← C.comp_assoc]
    have h1 : C.tensor (C.tensor MA.unit MB.unit) (C.id [A, B]) =
        C.tensor MA.unit (C.tensor MB.unit (C.id [A, B])) :=
      ta01 C MA.unit MB.unit (C.id [A, B])
    rw [h1, id_pair C A B]
    have h2 : C.tensor MB.unit (C.tensor (C.id [A]) (C.id [B])) =
        C.tensor (C.tensor MB.unit (C.id [A])) (C.id [B]) :=
      (ta01 C MB.unit (C.id [A]) (C.id [B])).symm
    rw [h2, C.tensor_comp, C.comp_id, C.tensor_comp, Dψ.unit_left, C.id_comp]
    have h3 : C.tensor MA.unit (C.tensor (C.tensor (C.id [A]) MB.unit) (C.id [B])) =
        C.tensor (C.tensor MA.unit (C.id [A])) (C.tensor MB.unit (C.id [B])) := by
      have ha : C.tensor (C.tensor (C.id [A]) MB.unit) (C.id [B]) =
          C.tensor (C.id [A]) (C.tensor MB.unit (C.id [B])) :=
        ta11 C (C.id [A]) MB.unit (C.id [B])
      rw [ha]
      exact (ta01 C MA.unit (C.id [A]) (C.tensor MB.unit (C.id [B]))).symm
    rw [h3, C.tensor_comp, MA.unit_mul, MB.unit_mul]
  mul_unit := by
    dsimp only [smashMul, smashUnit, castHom]
    rw [← C.comp_assoc, id_pair C A B]
    have h1 : C.tensor (C.tensor (C.id [A]) (C.id [B])) (C.tensor MA.unit MB.unit) =
        C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) MA.unit) MB.unit) := by
      rw [ta11 C (C.id [A]) (C.id [B]) (C.tensor MA.unit MB.unit)]
      congr 1
      exact (ta11 C (C.id [B]) MA.unit MB.unit).symm
    rw [h1, C.tensor_comp, C.id_comp, C.tensor_comp, Dψ.unit_right, C.comp_id]
    have h2 : C.tensor (C.id [A]) (C.tensor (C.tensor MA.unit (C.id [B])) MB.unit) =
        C.tensor (C.tensor (C.id [A]) MA.unit) (C.tensor (C.id [B]) MB.unit) := by
      rw [ta01 C MA.unit (C.id [B]) MB.unit]
      exact (ta11 C (C.id [A]) MA.unit (C.tensor (C.id [B]) MB.unit)).symm
    rw [h2, C.tensor_comp]
    have hA : C.comp (C.tensor (C.id [A]) MA.unit) MA.mul = C.id [A] := MA.mul_unit
    have hB : C.comp (C.tensor (C.id [B]) MB.unit) MB.mul = C.id [B] := MB.mul_unit
    rw [hA, hB]
  mul_assoc := by
    dsimp only [smashMul, castHom]
    -- Reduce both sides to the canonical 3-crossing normal form on [A, B, A, B, A, B] → [A, B]
    let mid : C.Hom [A, B, A, B, A, B] [A, B] :=
      C.comp
        (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.tensor Dψ.ψ (C.id [B]))) :
          C.Hom [A, B, A, B, A, B] [A, A, B, A, B, B])
        (C.comp
          (C.tensor (C.id [A, A]) (C.tensor Dψ.ψ (C.id [B, B])) :
            C.Hom [A, A, B, A, B, B] [A, A, A, B, B, B])
          (C.tensor
            (C.comp (C.tensor MA.mul (C.id [A])) MA.mul : C.Hom [A, A, A] [A])
            (C.comp (C.tensor MB.mul (C.id [B])) MB.mul : C.Hom [B, B, B] [B])))
    have hLHS : C.comp
        (C.tensor (C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
          (C.tensor MA.mul MB.mul : C.Hom [A, A, B, B] [A, B])) (C.id [A, B]) :
            C.Hom [A, B, A, B, A, B] [A, B, A, B])
        (C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
          (C.tensor MA.mul MB.mul : C.Hom [A, A, B, B] [A, B])) =
        mid := by
      rw [← tensor_comp_id_right, C.comp_assoc]
      -- Step 1: simplify (μ_A ⊗ μ_B ⊗ id[A,B]) ; (id A ⊗ ψ ⊗ id B) ; (μ_A ⊗ μ_B)
      have hstep :
          C.comp (C.tensor (C.tensor MA.mul MB.mul) (C.id [A, B]) : C.Hom [A, A, B, B, A, B] [A, B, A, B])
            (C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
              (C.tensor MA.mul MB.mul : C.Hom [A, A, B, B] [A, B])) =
          C.comp (C.tensor (C.id [A, A, B]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, A, B, B, A, B] [A, A, B, A, B, B])
            (C.comp (C.tensor (C.id [A, A]) (C.tensor Dψ.ψ (C.id [B, B])) : C.Hom [A, A, B, A, B, B] [A, A, A, B, B, B])
              (C.tensor
                (C.comp (C.tensor MA.mul (C.id [A])) MA.mul : C.Hom [A, A, A] [A])
                (C.comp (C.tensor MB.mul (C.id [B])) MB.mul : C.Hom [B, B, B] [B]) :
                C.Hom [A, A, A, B, B, B] [A, B])) := by
        rw [← C.comp_assoc]
        have h_t1 : C.tensor (C.tensor MA.mul MB.mul) (C.id [A, B]) =
            C.tensor MA.mul (C.tensor (C.tensor MB.mul (C.id [A])) (C.id [B])) := by
          rw [id_pair C A B, ta21 C MA.mul MB.mul (C.tensor (C.id [A]) (C.id [B]))]
          congr 1
          exact (ta21 C MB.mul (C.id [A]) (C.id [B])).symm
        rw [h_t1, C.tensor_comp, C.comp_id, C.tensor_comp, Dψ.mul_left, C.id_comp]
        -- Now we have: (μ_A ⊗ (((id B ⊗ ψ) ; (ψ ⊗ id B) ; (id A ⊗ μ_B)) ⊗ id B)) ; (μ_A ⊗ μ_B)
        rw [← tensor_comp_id_right, ← tensor_comp_id_right]
        have hA_split :
            C.tensor MA.mul
              (C.comp (C.tensor (C.tensor (C.id [B]) Dψ.ψ) (C.id [B]) : C.Hom [B, B, A, B] [B, A, B, B])
                (C.comp (C.tensor (C.tensor Dψ.ψ (C.id [B])) (C.id [B]) : C.Hom [B, A, B, B] [A, B, B, B])
                  (C.tensor (C.tensor (C.id [A]) MB.mul) (C.id [B]) : C.Hom [A, B, B, B] [A, B, B]))) =
            C.comp (C.tensor (C.id [A, A, B]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, A, B, B, A, B] [A, A, B, A, B, B])
              (C.comp (C.tensor (C.id [A, A]) (C.tensor Dψ.ψ (C.id [B, B])) : C.Hom [A, A, B, A, B, B] [A, A, A, B, B, B])
                (C.tensor (C.tensor MA.mul (C.id [A])) (C.tensor MB.mul (C.id [B])) : C.Hom [A, A, A, B, B, B] [A, A, B, B])) := by
          have h1 : C.tensor (C.id [A, A, B]) (C.tensor Dψ.ψ (C.id [B])) =
              C.tensor (C.id [A, A]) (C.tensor (C.tensor (C.id [B]) Dψ.ψ) (C.id [B])) := by
            rw [id_triple_l C A A B, ta22 C (C.id [A, A]) (C.id [B]) (C.tensor Dψ.ψ (C.id [B]))]
            congr 1
            exact (ta11 C (C.id [B]) Dψ.ψ (C.id [B])).symm
          have h2 : C.tensor (C.id [A, A]) (C.tensor Dψ.ψ (C.id [B, B])) =
              C.tensor (C.id [A, A]) (C.tensor (C.tensor Dψ.ψ (C.id [B])) (C.id [B])) := by
            congr 1
            rw [id_pair C B B]
            exact (ta22 C Dψ.ψ (C.id [B]) (C.id [B])).symm
          have h3 : C.tensor (C.tensor MA.mul (C.id [A])) (C.tensor MB.mul (C.id [B])) =
              C.tensor MA.mul (C.tensor (C.tensor (C.id [A]) MB.mul) (C.id [B])) := by
            rw [ta21 C MA.mul (C.id [A]) (C.tensor MB.mul (C.id [B]))]
            congr 1
            exact (ta11 C (C.id [A]) MB.mul (C.id [B])).symm
          symm
          rw [h1, h2, h3, C.tensor_comp, C.tensor_comp]
          simp only [C.id_comp, List.cons_append, List.nil_append]
        rw [hA_split, C.comp_assoc, C.comp_assoc, C.tensor_comp]
      rw [hstep, ← C.comp_assoc]
      congr 1
      have h_pre : C.tensor (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B]))) (C.id [A, B]) =
          C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B, A, B])) := by
        rw [ta11 C (C.id [A]) (C.tensor Dψ.ψ (C.id [B])) (C.id [A, B])]
        congr 1
        rw [ta22 C Dψ.ψ (C.id [B]) (C.id [A, B]), C.tensor_id]; rfl
      have h_post : C.tensor (C.id [A, A, B]) (C.tensor Dψ.ψ (C.id [B])) =
          C.tensor (C.id [A]) (C.tensor (C.id [A, B]) (C.tensor Dψ.ψ (C.id [B]))) := by
        rw [id_triple_r C A A B, ta11 C (C.id [A]) (C.id [A, B]) (C.tensor Dψ.ψ (C.id [B]))]
      rw [h_pre, h_post, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
    have hRHS : C.comp
        (C.tensor (C.id [A, B])
          (C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
            (C.tensor MA.mul MB.mul : C.Hom [A, A, B, B] [A, B])) :
          C.Hom [A, B, A, B, A, B] [A, B, A, B])
        (C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
          (C.tensor MA.mul MB.mul : C.Hom [A, A, B, B] [A, B])) =
        mid := by
      rw [← tensor_comp_id_left, C.comp_assoc]
      have hstep :
          C.comp (C.tensor (C.id [A, B]) (C.tensor MA.mul MB.mul) : C.Hom [A, B, A, A, B, B] [A, B, A, B])
            (C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
              (C.tensor MA.mul MB.mul : C.Hom [A, A, B, B] [A, B])) =
          C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [A, B, B])) : C.Hom [A, B, A, A, B, B] [A, A, B, A, B, B])
            (C.comp (C.tensor (C.id [A, A]) (C.tensor Dψ.ψ (C.id [B, B])) : C.Hom [A, A, B, A, B, B] [A, A, A, B, B, B])
              (C.tensor
                (C.comp (C.tensor (C.id [A]) MA.mul) MA.mul : C.Hom [A, A, A] [A])
                (C.comp (C.tensor (C.id [B]) MB.mul) MB.mul : C.Hom [B, B, B] [B]) :
                C.Hom [A, A, A, B, B, B] [A, B])) := by
        rw [← C.comp_assoc]
        have h_t1 : C.tensor (C.id [A, B]) (C.tensor MA.mul MB.mul) =
            C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) MA.mul) MB.mul) := by
          rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) (C.tensor MA.mul MB.mul)]
          congr 1
          exact (ta11 C (C.id [B]) MA.mul MB.mul).symm
        rw [h_t1, C.tensor_comp, C.id_comp, C.tensor_comp, Dψ.mul_right, C.comp_id]
        have hB_split :
            C.tensor (C.id [A])
              (C.tensor
                (C.comp (C.tensor Dψ.ψ (C.id [A]) : C.Hom [B, A, A] [A, B, A])
                  (C.comp (C.tensor (C.id [A]) Dψ.ψ : C.Hom [A, B, A] [A, A, B])
                    (C.tensor MA.mul (C.id [B]) : C.Hom [A, A, B] [A, B])))
                MB.mul) =
            C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [A, B, B])) : C.Hom [A, B, A, A, B, B] [A, A, B, A, B, B])
              (C.comp (C.tensor (C.id [A, A]) (C.tensor Dψ.ψ (C.id [B, B])) : C.Hom [A, A, B, A, B, B] [A, A, A, B, B, B])
                (C.tensor (C.tensor (C.id [A]) MA.mul) (C.tensor (C.id [B]) MB.mul) : C.Hom [A, A, A, B, B, B] [A, A, B, B])) := by
          have h1 : C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [A, B, B])) =
              C.tensor (C.id [A]) (C.tensor (C.tensor Dψ.ψ (C.id [A])) (C.id [B, B])) := by
            congr 1
            rw [id_triple_r C A B B]
            exact (ta22 C Dψ.ψ (C.id [A]) (C.id [B, B])).symm
          have h2 : C.tensor (C.id [A, A]) (C.tensor Dψ.ψ (C.id [B, B])) =
              C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) Dψ.ψ) (C.id [B, B])) := by
            rw [id_pair C A A, ta11 C (C.id [A]) (C.id [A]) (C.tensor Dψ.ψ (C.id [B, B]))]
            congr 1
            exact (ta11 C (C.id [A]) Dψ.ψ (C.id [B, B])).symm
          have h3 : C.tensor (C.tensor (C.id [A]) MA.mul) (C.tensor (C.id [B]) MB.mul) =
              C.tensor (C.id [A]) (C.tensor (C.tensor MA.mul (C.id [B])) MB.mul) := by
            rw [ta11 C (C.id [A]) MA.mul (C.tensor (C.id [B]) MB.mul)]
            congr 1
            exact (ta21 C MA.mul (C.id [B]) MB.mul).symm
          rw [h1, h2, h3, tensor_comp_id_left, tensor_comp_id_left]
          congr 1
          rw [C.tensor_comp, C.id_comp, C.tensor_comp, C.id_comp]
        rw [hB_split, C.comp_assoc, C.comp_assoc, C.tensor_comp]
      rw [hstep, ← C.comp_assoc]
      have hA_assoc : C.comp (C.tensor (C.id [A]) MA.mul) MA.mul =
          C.comp (C.tensor MA.mul (C.id [A])) MA.mul := MA.mul_assoc.symm
      have hB_assoc : C.comp (C.tensor (C.id [B]) MB.mul) MB.mul =
          C.comp (C.tensor MB.mul (C.id [B])) MB.mul := MB.mul_assoc.symm
      rw [hA_assoc, hB_assoc]
      congr 1
      have h_pre : C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B]))) =
          C.tensor (C.id [A]) (C.tensor (C.id [B, A]) (C.tensor Dψ.ψ (C.id [B]))) := by
        rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
        congr 1
        rw [← ta11 C (C.id [B]) (C.id [A]) (C.tensor Dψ.ψ (C.id [B])), C.tensor_id]; rfl
      rw [h_pre, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
    rw [hLHS, hRHS]

private def smashComonoid {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (CA : ComonoidObj C [A]) (CB : ComonoidObj C [B]) (Dφ : CoalgDistLaw C CA CB) :
    ComonoidObj C [A, B] where
  comul := smashComul C CA CB Dφ.φ
  counit := smashCounit C CA CB
  counit_comul := by
    dsimp only [smashComul, smashCounit]
    rw [C.comp_assoc]
    have h1 : C.tensor (C.tensor CA.counit CB.counit) (C.id [A, B]) =
        C.tensor CA.counit (C.tensor (C.tensor CB.counit (C.id [A])) (C.id [B])) := by
      rw [id_pair C A B, ta10 C CA.counit CB.counit (C.tensor (C.id [A]) (C.id [B]))]
      congr 1
      exact (ta10 C CB.counit (C.id [A]) (C.id [B])).symm
    rw [h1, C.tensor_comp, C.id_comp, C.tensor_comp, Dφ.counit_left, C.comp_id]
    have h2 : C.tensor CA.counit (C.tensor (C.tensor (C.id [A]) CB.counit) (C.id [B])) =
        C.tensor (C.tensor CA.counit (C.id [A])) (C.tensor CB.counit (C.id [B])) := by
      rw [ta11 C (C.id [A]) CB.counit (C.id [B])]
      exact (ta10 C CA.counit (C.id [A]) (C.tensor CB.counit (C.id [B]))).symm
    rw [h2, C.tensor_comp, CA.counit_comul, CB.counit_comul, C.tensor_id]; rfl
  comul_counit := by
    dsimp only [smashComul, smashCounit, castHom]
    rw [C.comp_assoc, id_pair C A B]
    have h1 : C.tensor (C.tensor (C.id [A]) (C.id [B])) (C.tensor CA.counit CB.counit) =
        C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) CA.counit) CB.counit) := by
      rw [ta11 C (C.id [A]) (C.id [B]) (C.tensor CA.counit CB.counit)]
      congr 1
      exact (ta11 C (C.id [B]) CA.counit CB.counit).symm
    rw [h1, C.tensor_comp, C.id_comp, C.tensor_comp, Dφ.counit_right, C.id_comp]
    have h2 : C.tensor (C.id [A]) (C.tensor (C.tensor CA.counit (C.id [B])) CB.counit) =
        C.tensor (C.tensor (C.id [A]) CA.counit) (C.tensor (C.id [B]) CB.counit) := by
      rw [ta10 C CA.counit (C.id [B]) CB.counit]
      exact (ta11 C (C.id [A]) CA.counit (C.tensor (C.id [B]) CB.counit)).symm
    rw [h2, C.tensor_comp]
    have hA : C.comp CA.comul (C.tensor (C.id [A]) CA.counit) = C.id [A] := CA.comul_counit
    have hB : C.comp CB.comul (C.tensor (C.id [B]) CB.counit) = C.id [B] := CB.comul_counit
    rw [hA, hB]
  comul_assoc := by
    dsimp only [smashComul, castHom]
    let mid : C.Hom [A, B] [A, B, A, B, A, B] :=
      C.comp
        (C.tensor
          (C.comp CA.comul (C.tensor CA.comul (C.id [A])) : C.Hom [A] [A, A, A])
          (C.comp CB.comul (C.tensor CB.comul (C.id [B])) : C.Hom [B] [B, B, B]))
        (C.comp
          (C.tensor (C.id [A, A]) (C.tensor Dφ.φ (C.id [B, B])) :
            C.Hom [A, A, A, B, B, B] [A, A, B, A, B, B])
          (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.tensor Dφ.φ (C.id [B]))) :
            C.Hom [A, A, B, A, B, B] [A, B, A, B, A, B]))
    have hLHS : C.comp
        (C.comp (C.tensor CA.comul CB.comul : C.Hom [A, B] [A, A, B, B])
          (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B]))
        (C.tensor
          (C.comp (C.tensor CA.comul CB.comul : C.Hom [A, B] [A, A, B, B])
            (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B]))
          (C.id [A, B]) : C.Hom [A, B, A, B] [A, B, A, B, A, B]) = mid := by
      rw [← tensor_comp_id_right, ← C.comp_assoc]
      have hstep :
          C.comp
            (C.comp (C.tensor CA.comul CB.comul : C.Hom [A, B] [A, A, B, B])
              (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B]))
            (C.tensor (C.tensor CA.comul CB.comul) (C.id [A, B]) : C.Hom [A, B, A, B] [A, A, B, B, A, B]) =
          C.comp
            (C.tensor
              (C.comp CA.comul (C.tensor CA.comul (C.id [A])) : C.Hom [A] [A, A, A])
              (C.comp CB.comul (C.tensor CB.comul (C.id [B])) : C.Hom [B] [B, B, B]))
            (C.comp (C.tensor (C.id [A, A]) (C.tensor Dφ.φ (C.id [B, B])) : C.Hom [A, A, A, B, B, B] [A, A, B, A, B, B])
              (C.tensor (C.id [A, A, B]) (C.tensor Dφ.φ (C.id [B])) : C.Hom [A, A, B, A, B, B] [A, A, B, B, A, B])) := by
        rw [C.comp_assoc]
        have h_t1 : C.tensor (C.tensor CA.comul CB.comul) (C.id [A, B]) =
            C.tensor CA.comul (C.tensor (C.tensor CB.comul (C.id [A])) (C.id [B])) := by
          rw [id_pair C A B, ta12 C CA.comul CB.comul (C.tensor (C.id [A]) (C.id [B]))]
          congr 1
          exact (ta12 C CB.comul (C.id [A]) (C.id [B])).symm
        rw [h_t1, C.tensor_comp, C.id_comp, C.tensor_comp, Dφ.comul_right, C.comp_id]
        have hA_split :
            C.tensor CA.comul
              (C.tensor
                (C.comp (C.tensor (C.id [A]) CB.comul : C.Hom [A, B] [A, B, B])
                  (C.comp (C.tensor Dφ.φ (C.id [B]) : C.Hom [A, B, B] [B, A, B])
                    (C.tensor (C.id [B]) Dφ.φ : C.Hom [B, A, B] [B, B, A])))
                (C.id [B])) =
            C.comp (C.tensor (C.tensor CA.comul (C.id [A])) (C.tensor CB.comul (C.id [B])) : C.Hom [A, A, B, B] [A, A, A, B, B, B])
              (C.comp (C.tensor (C.id [A, A]) (C.tensor Dφ.φ (C.id [B, B])) : C.Hom [A, A, A, B, B, B] [A, A, B, A, B, B])
                (C.tensor (C.id [A, A, B]) (C.tensor Dφ.φ (C.id [B])) : C.Hom [A, A, B, A, B, B] [A, A, B, B, A, B])) := by
          have h1 : C.tensor (C.tensor CA.comul (C.id [A])) (C.tensor CB.comul (C.id [B])) =
              C.tensor CA.comul (C.tensor (C.tensor (C.id [A]) CB.comul) (C.id [B])) := by
            rw [ta12 C CA.comul (C.id [A]) (C.tensor CB.comul (C.id [B]))]
            congr 1
            exact (ta11 C (C.id [A]) CB.comul (C.id [B])).symm
          have h2 : C.tensor (C.id [A, A]) (C.tensor Dφ.φ (C.id [B, B])) =
              C.tensor (C.id [A, A]) (C.tensor (C.tensor Dφ.φ (C.id [B])) (C.id [B])) := by
            congr 1
            rw [id_pair C B B]
            exact (ta22 C Dφ.φ (C.id [B]) (C.id [B])).symm
          have h3 : C.tensor (C.id [A, A, B]) (C.tensor Dφ.φ (C.id [B])) =
              C.tensor (C.id [A, A, B]) (C.tensor Dφ.φ (C.id [B])) := rfl
          have h3' : C.tensor (C.id [A, A, B]) (C.tensor Dφ.φ (C.id [B])) =
              C.tensor (C.id [A, A]) (C.tensor (C.tensor (C.id [B]) Dφ.φ) (C.id [B])) := by
            rw [id_triple_l C A A B, ta22 C (C.id [A, A]) (C.id [B]) (C.tensor Dφ.φ (C.id [B]))]
            congr 1
            exact (ta11 C (C.id [B]) Dφ.φ (C.id [B])).symm
          rw [h1, h2, h3', C.tensor_comp, C.tensor_comp, tensor_comp_id_right, tensor_comp_id_right]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
        rw [hA_split, ← C.comp_assoc, ← C.comp_assoc, C.tensor_comp, C.comp_assoc]
      rw [hstep, C.comp_assoc, C.comp_assoc]
      congr 2
      have h_post : C.tensor (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B]))) (C.id [A, B]) =
          C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B, A, B])) := by
        rw [ta11 C (C.id [A]) (C.tensor Dφ.φ (C.id [B])) (C.id [A, B])]
        congr 1
        rw [ta22 C Dφ.φ (C.id [B]) (C.id [A, B]), C.tensor_id]; rfl
      have h_pre : C.tensor (C.id [A, A, B]) (C.tensor Dφ.φ (C.id [B])) =
          C.tensor (C.id [A]) (C.tensor (C.id [A, B]) (C.tensor Dφ.φ (C.id [B]))) := by
        rw [id_triple_r C A A B, ta11 C (C.id [A]) (C.id [A, B]) (C.tensor Dφ.φ (C.id [B]))]
      rw [h_pre, h_post, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
    have hRHS : C.comp
        (C.comp (C.tensor CA.comul CB.comul : C.Hom [A, B] [A, A, B, B])
          (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B]))
        (C.tensor (C.id [A, B])
          (C.comp (C.tensor CA.comul CB.comul : C.Hom [A, B] [A, A, B, B])
            (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B])) :
          C.Hom [A, B, A, B] [A, B, A, B, A, B]) =
        mid := by
      rw [← tensor_comp_id_left, ← C.comp_assoc]
      have hstep :
          C.comp
            (C.comp (C.tensor CA.comul CB.comul : C.Hom [A, B] [A, A, B, B])
              (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B]))
            (C.tensor (C.id [A, B]) (C.tensor CA.comul CB.comul) : C.Hom [A, B, A, B] [A, B, A, A, B, B]) =
          C.comp
            (C.tensor
              (C.comp CA.comul (C.tensor (C.id [A]) CA.comul) : C.Hom [A] [A, A, A])
              (C.comp CB.comul (C.tensor (C.id [B]) CB.comul) : C.Hom [B] [B, B, B]) :
              C.Hom [A, B] [A, A, A, B, B, B])
            (C.comp (C.tensor (C.id [A, A]) (C.tensor Dφ.φ (C.id [B, B])) : C.Hom [A, A, A, B, B, B] [A, A, B, A, B, B])
              (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [A, B, B])) : C.Hom [A, A, B, A, B, B] [A, B, A, A, B, B])) := by
        rw [C.comp_assoc]
        have h_t1 : C.tensor (C.id [A, B]) (C.tensor CA.comul CB.comul) =
            C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) CA.comul) CB.comul) := by
          rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) (C.tensor CA.comul CB.comul)]
          congr 1
          exact (ta11 C (C.id [B]) CA.comul CB.comul).symm
        rw [h_t1, C.tensor_comp, C.id_comp, C.tensor_comp, Dφ.comul_left, C.id_comp]
        have hB_split :
            C.tensor (C.id [A])
              (C.tensor
                (C.comp (C.tensor CA.comul (C.id [B]) : C.Hom [A, B] [A, A, B])
                  (C.comp (C.tensor (C.id [A]) Dφ.φ : C.Hom [A, A, B] [A, B, A])
                    (C.tensor Dφ.φ (C.id [A]) : C.Hom [A, B, A] [B, A, A])))
                CB.comul) =
            C.comp (C.tensor (C.tensor (C.id [A]) CA.comul) (C.tensor (C.id [B]) CB.comul) : C.Hom [A, A, B, B] [A, A, A, B, B, B])
              (C.comp (C.tensor (C.id [A, A]) (C.tensor Dφ.φ (C.id [B, B])) : C.Hom [A, A, A, B, B, B] [A, A, B, A, B, B])
                (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [A, B, B])) : C.Hom [A, A, B, A, B, B] [A, B, A, A, B, B])) := by
          have h1 : C.tensor (C.tensor (C.id [A]) CA.comul) (C.tensor (C.id [B]) CB.comul) =
              C.tensor (C.id [A]) (C.tensor (C.tensor CA.comul (C.id [B])) CB.comul) := by
            rw [ta11 C (C.id [A]) CA.comul (C.tensor (C.id [B]) CB.comul)]
            congr 1
            exact (ta12 C CA.comul (C.id [B]) CB.comul).symm
          have h2 : C.tensor (C.id [A, A]) (C.tensor Dφ.φ (C.id [B, B])) =
              C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) Dφ.φ) (C.id [B, B])) := by
            rw [id_pair C A A, ta11 C (C.id [A]) (C.id [A]) (C.tensor Dφ.φ (C.id [B, B]))]
            congr 1
            exact (ta11 C (C.id [A]) Dφ.φ (C.id [B, B])).symm
          have h3 : C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [A, B, B])) =
              C.tensor (C.id [A]) (C.tensor (C.tensor Dφ.φ (C.id [A])) (C.id [B, B])) := by
            congr 1
            rw [id_triple_r C A B B]
            exact (ta22 C Dφ.φ (C.id [A]) (C.id [B, B])).symm
          rw [h1, h2, h3, tensor_comp_id_left, tensor_comp_id_left]
          congr 1
          rw [C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
        rw [hB_split, ← C.comp_assoc, ← C.comp_assoc, C.tensor_comp, C.comp_assoc]
      rw [hstep]
      have hA_assoc : C.comp CA.comul (C.tensor (C.id [A]) CA.comul) =
          C.comp CA.comul (C.tensor CA.comul (C.id [A])) := CA.comul_assoc.symm
      have hB_assoc : C.comp CB.comul (C.tensor (C.id [B]) CB.comul) =
          C.comp CB.comul (C.tensor CB.comul (C.id [B])) := CB.comul_assoc.symm
      rw [hA_assoc, hB_assoc, C.comp_assoc, C.comp_assoc]
      congr 2
      have h_post : C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor Dφ.φ (C.id [B]))) =
          C.tensor (C.id [A]) (C.tensor (C.id [B, A]) (C.tensor Dφ.φ (C.id [B]))) := by
        rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
        congr 1
        rw [← ta11 C (C.id [B]) (C.id [A]) (C.tensor Dφ.φ (C.id [B])), C.tensor_id]; rfl
      rw [h_post, C.tensor_comp, C.id_comp, interchange_lr]
    rw [hLHS, hRHS]

end Part1_Beck

section Part2_Frobenius

private theorem frob_left_lhs_rewrite {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A]) :
    C.comp (C.tensor (C.id [A, B]) (smashComul C FA.comon FB.comon φ) : C.Hom [A, B, A, B] [A, B, A, B, A, B])
      (C.tensor (smashMul C FA.mon FB.mon ψ) (C.id [A, B]) : C.Hom [A, B, A, B, A, B] [A, B, A, B]) =
    C.comp (C.tensor (C.id [A, B, A]) FB.comon.comul : C.Hom [A, B, A, B] [A, B, A, B, B])
      (C.comp
        (C.tensor (C.id [A])
          (C.tensor
            (C.comp (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B])) : C.Hom [B, A, B] [B, A, A, B])
              (C.comp (C.tensor ψ φ : C.Hom [B, A, A, B] [A, B, B, A])
                (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A])) : C.Hom [A, B, B, A] [A, B, A])))
            (C.id [B])) :
          C.Hom [A, B, A, B, B] [A, A, B, A, B])
        (C.tensor FA.mon.mul (C.id [B, A, B]) : C.Hom [A, A, B, A, B] [A, B, A, B])) := by
  dsimp only [smashComul, smashMul]
  rw [← tensor_comp_id_left, ← tensor_comp_id_right]
  rw [C.comp_assoc, ← C.comp_assoc (C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor φ (C.id [B]))))]
  -- Combine the two middle crossings into id A ⊗ ψ ⊗ φ ⊗ id B
  have hmid :
      C.comp (C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor φ (C.id [B]))) : C.Hom [A, B, A, A, B, B] [A, B, A, B, A, B])
        (C.tensor (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.id [A, B]) : C.Hom [A, B, A, B, A, B] [A, A, B, B, A, B]) =
      C.tensor (C.id [A]) (C.tensor (C.tensor ψ φ) (C.id [B])) := by
    have h1 : C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor φ (C.id [B]))) =
        C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B, A]) φ) (C.id [B])) := by
      rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
      congr 1
      rw [← ta11 C (C.id [B]) (C.id [A]) _, C.tensor_id]
      exact (ta22 C (C.id [B, A]) φ (C.id [B])).symm
    have h2 : C.tensor (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) (C.id [A, B]) =
        C.tensor (C.id [A]) (C.tensor (C.tensor ψ (C.id [B, A])) (C.id [B])) := by
      rw [ta11 C (C.id [A]) (C.tensor ψ (C.id [B])) (C.id [A, B])]
      congr 1
      rw [id_pair C A B, ta22 C ψ (C.id [B]) (C.tensor (C.id [A]) (C.id [B]))]
      rw [← ta11 C (C.id [B]) (C.id [A]) (C.id [B]), C.tensor_id]
      exact (ta22 C ψ (C.id [B, A]) (C.id [B])).symm
    rw [h1, h2, C.tensor_comp, C.id_comp, C.tensor_comp, C.id_comp, interchange_rl]
  rw [hmid]
  -- Split id [A, B] ⊗ (Δ_A ⊗ Δ_B) into (id [A, B, A] ⊗ Δ_B) ; (id A ⊗ (id B ⊗ Δ_A ⊗ id B) ⊗ id B)
  have hpre : C.tensor (C.id [A, B]) (C.tensor FA.comon.comul FB.comon.comul) =
      C.comp (C.tensor (C.id [A, B, A]) FB.comon.comul : C.Hom [A, B, A, B] [A, B, A, B, B])
        (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B]))) (C.id [B])) :
          C.Hom [A, B, A, B, B] [A, B, A, A, B, B]) := by
    have ha : C.tensor (C.id [A, B, A]) FB.comon.comul =
        C.tensor (C.id [A, B]) (C.tensor (C.id [A]) FB.comon.comul) := by
      rw [id_triple_l C A B A, ta22 C (C.id [A, B]) (C.id [A]) FB.comon.comul]
    have hb : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B]))) (C.id [B])) =
        C.tensor (C.id [A, B]) (C.tensor FA.comon.comul (C.id [B, B])) := by
      rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
      congr 1
      rw [ta11 C (C.id [B]) (C.tensor FA.comon.comul (C.id [B])) (C.id [B])]
      congr 1
      rw [ta12 C FA.comon.comul (C.id [B]) (C.id [B]), C.tensor_id]; rfl
    rw [ha, hb, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
  -- Split (μ_A ⊗ μ_B) ⊗ id [A, B] into (id A ⊗ (id A ⊗ μ_B ⊗ id A) ⊗ id B) ; (μ_A ⊗ id [B, A, B])
  have hpost : C.tensor (C.tensor FA.mon.mul FB.mon.mul) (C.id [A, B]) =
      C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A]))) (C.id [B])) :
          C.Hom [A, A, B, B, A, B] [A, A, B, A, B])
        (C.tensor FA.mon.mul (C.id [B, A, B]) : C.Hom [A, A, B, A, B] [A, B, A, B]) := by
    have ha : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A]))) (C.id [B])) =
        C.tensor (C.id [A, A]) (C.tensor FB.mon.mul (C.id [A, B])) := by
      rw [id_pair C A A, ta11 C (C.id [A]) (C.id [A]) _]
      congr 1
      rw [ta11 C (C.id [A]) (C.tensor FB.mon.mul (C.id [A])) (C.id [B])]
      congr 1
      rw [ta21 C FB.mon.mul (C.id [A]) (C.id [B]), C.tensor_id]; rfl
    have hb : C.tensor FA.mon.mul (C.id [B, A, B]) =
        C.tensor FA.mon.mul (C.tensor (C.id [B]) (C.id [A, B])) := by
      rw [id_triple_r C B A B]
    rw [ha, hb, ← ta21 C FA.mon.mul (C.id [B]) (C.id [A, B])]
    rw [← ta22 C (C.id [A, A]) FB.mon.mul (C.id [A, B])]
    rw [C.tensor_comp, C.id_comp, interchange_rl]
  rw [hpre, hpost]
  simp only [C.comp_assoc]
  congr 1
  rw [← C.comp_assoc, ← C.comp_assoc]
  congr 1
  rw [tensor_comp_id_left, tensor_comp_id_right, tensor_comp_id_left, tensor_comp_id_right, C.comp_assoc]

private theorem frob_left_rhs_rewrite {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A]) :
    C.comp (smashMul C FA.mon FB.mon ψ) (smashComul C FA.comon FB.comon φ) =
    C.comp (C.tensor (C.id [A, B, A]) FB.comon.comul : C.Hom [A, B, A, B] [A, B, A, B, B])
      (C.comp
        (C.tensor (C.id [A])
          (C.tensor
            (C.comp (C.tensor ψ (C.id [B]) : C.Hom [B, A, B] [A, B, B])
              (C.comp (C.tensor FA.comon.comul FB.mon.mul : C.Hom [A, B, B] [A, A, B])
                (C.tensor (C.id [A]) φ : C.Hom [A, A, B] [A, B, A])))
            (C.id [B])) :
          C.Hom [A, B, A, B, B] [A, A, B, A, B])
        (C.tensor FA.mon.mul (C.id [B, A, B]) : C.Hom [A, A, B, A, B] [A, B, A, B])) := by
  dsimp only [smashMul, smashComul]
  -- Expand RHS using FA.frob_left and FB.frob_left!
  rw [← tensor_comp_id_right, ← tensor_comp_id_right]
  rw [← tensor_comp_id_left, ← tensor_comp_id_left]
  -- Pull (id A ⊗ (ψ ⊗ id B) ⊗ id B) past (id [A, B, A] ⊗ Δ_B)
  have h1 :
      C.comp (C.tensor (C.id [A, B, A]) FB.comon.comul : C.Hom [A, B, A, B] [A, B, A, B, B])
        (C.tensor (C.id [A]) (C.tensor (C.tensor ψ (C.id [B])) (C.id [B])) : C.Hom [A, B, A, B, B] [A, A, B, B, B]) =
      C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
        (C.tensor (C.id [A, A, B]) FB.comon.comul : C.Hom [A, A, B, B] [A, A, B, B, B]) := by
    have ha : C.tensor (C.id [A, B, A]) FB.comon.comul =
        C.tensor (C.id [A]) (C.tensor (C.id [B, A]) FB.comon.comul) := by
      rw [id_triple_r C A B A, ta11 C (C.id [A]) (C.id [B, A]) FB.comon.comul]
    have hb : C.tensor (C.id [A]) (C.tensor (C.tensor ψ (C.id [B])) (C.id [B])) =
        C.tensor (C.id [A]) (C.tensor ψ (C.id [B, B])) := by
      congr 1
      rw [ta22 C ψ (C.id [B]) (C.id [B]), C.tensor_id]; rfl
    have hc : C.tensor (C.id [A, A, B]) FB.comon.comul =
        C.tensor (C.id [A]) (C.tensor (C.id [A, B]) FB.comon.comul) := by
      rw [id_triple_r C A A B, ta11 C (C.id [A]) (C.id [A, B]) FB.comon.comul]
    rw [ha, hb, hc, tensor_comp_id_left, tensor_comp_id_left, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
  -- Pull (id A ⊗ ((id A ⊗ φ) ⊗ id B)) past (μ_A ⊗ id [B, A, B])
  have h2 :
      C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) φ) (C.id [B])) : C.Hom [A, A, A, B, B] [A, A, B, A, B])
        (C.tensor FA.mon.mul (C.id [B, A, B]) : C.Hom [A, A, B, A, B] [A, B, A, B]) =
      C.comp (C.tensor FA.mon.mul (C.id [A, B, B]) : C.Hom [A, A, A, B, B] [A, A, B, B])
        (C.tensor (C.id [A]) (C.tensor φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B]) := by
    have ha : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) φ) (C.id [B])) =
        C.tensor (C.id [A, A]) (C.tensor φ (C.id [B])) := by
      rw [id_pair C A A, ta11 C (C.id [A]) (C.id [A]) (C.tensor φ (C.id [B]))]
      congr 1
      exact ta11 C (C.id [A]) φ (C.id [B])
    have hb : C.tensor FA.mon.mul (C.id [B, A, B]) =
        C.tensor FA.mon.mul (C.id [B, A, B]) := rfl
    rw [ha, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
  -- Middle part: (id [A, A, B] ⊗ Δ_B) ; (id A ⊗ (Δ_A ⊗ μ_B) ⊗ id B) ; (μ_A ⊗ id [A, B, B])
  -- = (μ_A ⊗ μ_B) ; (Δ_A ⊗ Δ_B) by FA.frob_left and FB.frob_left!
  have h3 :
      C.comp (C.tensor (C.id [A, A, B]) FB.comon.comul : C.Hom [A, A, B, B] [A, A, B, B, B])
        (C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor FA.comon.comul FB.mon.mul) (C.id [B])) : C.Hom [A, A, B, B, B] [A, A, A, B, B])
          (C.tensor FA.mon.mul (C.id [A, B, B]) : C.Hom [A, A, A, B, B] [A, A, B, B])) =
      C.comp (C.tensor FA.mon.mul FB.mon.mul) (C.tensor FA.comon.comul FB.comon.comul) := by
    have ha : C.tensor (C.id [A, A, B]) FB.comon.comul =
        C.tensor (C.id [A, A]) (C.tensor (C.id [B]) FB.comon.comul) := by
      rw [id_triple_l C A A B, ta22 C (C.id [A, A]) (C.id [B]) FB.comon.comul]
    have hb : C.tensor (C.id [A]) (C.tensor (C.tensor FA.comon.comul FB.mon.mul) (C.id [B])) =
        C.tensor (C.tensor (C.id [A]) FA.comon.comul) (C.tensor FB.mon.mul (C.id [B])) := by
      rw [ta11 C (C.id [A]) FA.comon.comul (C.tensor FB.mon.mul (C.id [B]))]
      congr 1
      exact ta12 C FA.comon.comul FB.mon.mul (C.id [B])
    have hc : C.tensor FA.mon.mul (C.id [A, B, B]) =
        C.tensor (C.tensor FA.mon.mul (C.id [A])) (C.id [B, B]) := by
      rw [id_triple_r C A B B]
      exact (ta21 C FA.mon.mul (C.id [A]) (C.id [B, B])).symm
    rw [ha, hb, hc, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
    have hflA : C.comp (C.tensor (C.id [A]) FA.comon.comul : C.Hom [A, A] [A, A, A])
        (C.tensor FA.mon.mul (C.id [A]) : C.Hom [A, A, A] [A, A]) =
        C.comp FA.mon.mul FA.comon.comul := FA.frob_left
    have hflB : C.comp (C.tensor (C.id [B]) FB.comon.comul : C.Hom [B, B] [B, B, B])
        (C.tensor FB.mon.mul (C.id [B]) : C.Hom [B, B, B] [B, B]) =
        C.comp FB.mon.mul FB.comon.comul := FB.frob_left
    rw [hflA, hflB, C.tensor_comp]
  symm
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensor (C.id [A, B, A]) FB.comon.comul), h1, C.comp_assoc, h2]
  rw [← C.comp_assoc (C.tensor (C.id [A]) (C.tensor (C.tensor FA.comon.comul FB.mon.mul) (C.id [B]))),
    ← C.comp_assoc (C.tensor (C.id [A, A, B]) FB.comon.comul), h3, C.comp_assoc]

private theorem frob_right_lhs_rewrite {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A]) :
    C.comp (C.tensor (smashComul C FA.comon FB.comon φ) (C.id [A, B]) : C.Hom [A, B, A, B] [A, B, A, B, A, B])
      (C.tensor (C.id [A, B]) (smashMul C FA.mon FB.mon ψ) : C.Hom [A, B, A, B, A, B] [A, B, A, B]) =
    C.comp (C.tensor FA.comon.comul (C.id [B, A, B]) : C.Hom [A, B, A, B] [A, A, B, A, B])
      (C.comp
        (C.tensor (C.id [A])
          (C.tensor
            (C.comp (C.tensor (C.id [A]) (C.tensor FB.comon.comul (C.id [A])) : C.Hom [A, B, A] [A, B, B, A])
              (C.comp (C.tensor φ ψ : C.Hom [A, B, B, A] [B, A, A, B])
                (C.tensor (C.id [B]) (C.tensor FA.mon.mul (C.id [B])) : C.Hom [B, A, A, B] [B, A, B])))
            (C.id [B])) :
          C.Hom [A, A, B, A, B] [A, B, A, B, B])
        (C.tensor (C.id [A, B, A]) FB.mon.mul : C.Hom [A, B, A, B, B] [A, B, A, B])) := by
  dsimp only [smashComul, smashMul]
  rw [← tensor_comp_id_right, ← tensor_comp_id_left]
  rw [C.comp_assoc, ← C.comp_assoc (C.tensor (C.tensor (C.id [A]) (C.tensor φ (C.id [B]))) (C.id [A, B]))]
  have hmid :
      C.comp (C.tensor (C.tensor (C.id [A]) (C.tensor φ (C.id [B]))) (C.id [A, B]) : C.Hom [A, A, B, B, A, B] [A, B, A, B, A, B])
        (C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) : C.Hom [A, B, A, B, A, B] [A, B, A, A, B, B]) =
      C.tensor (C.id [A]) (C.tensor (C.tensor φ ψ) (C.id [B])) := by
    have h1 : C.tensor (C.tensor (C.id [A]) (C.tensor φ (C.id [B]))) (C.id [A, B]) =
        C.tensor (C.id [A]) (C.tensor (C.tensor φ (C.id [B, A])) (C.id [B])) := by
      rw [ta11 C (C.id [A]) (C.tensor φ (C.id [B])) (C.id [A, B])]
      congr 1
      rw [id_pair C A B, ta22 C φ (C.id [B]) (C.tensor (C.id [A]) (C.id [B]))]
      rw [← ta11 C (C.id [B]) (C.id [A]) (C.id [B]), C.tensor_id]
      exact (ta22 C φ (C.id [B, A]) (C.id [B])).symm
    have h2 : C.tensor (C.id [A, B]) (C.tensor (C.id [A]) (C.tensor ψ (C.id [B]))) =
        C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B, A]) ψ) (C.id [B])) := by
      rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
      congr 1
      rw [← ta11 C (C.id [B]) (C.id [A]) _, C.tensor_id]
      exact (ta22 C (C.id [B, A]) ψ (C.id [B])).symm
    rw [h1, h2, C.tensor_comp, C.id_comp, C.tensor_comp, C.id_comp, interchange_lr]
  rw [hmid]
  have hpre : C.tensor (C.tensor FA.comon.comul FB.comon.comul) (C.id [A, B]) =
      C.comp (C.tensor FA.comon.comul (C.id [B, A, B]) : C.Hom [A, B, A, B] [A, A, B, A, B])
        (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) (C.tensor FB.comon.comul (C.id [A]))) (C.id [B])) :
          C.Hom [A, A, B, A, B] [A, A, B, B, A, B]) := by
    have ha : C.tensor FA.comon.comul (C.id [B, A, B]) =
        C.tensor (C.tensor FA.comon.comul (C.id [B])) (C.id [A, B]) := by
      rw [id_triple_r C B A B]
      exact (ta12 C FA.comon.comul (C.id [B]) (C.id [A, B])).symm
    have hb : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) (C.tensor FB.comon.comul (C.id [A]))) (C.id [B])) =
        C.tensor (C.tensor (C.id [A, A]) FB.comon.comul) (C.id [A, B]) := by
      rw [ta22 C (C.id [A, A]) FB.comon.comul (C.id [A, B]), id_pair C A A, ta11 C (C.id [A]) (C.id [A]) _]
      congr 1
      rw [ta11 C (C.id [A]) (C.tensor FB.comon.comul (C.id [A])) (C.id [B])]
      congr 1
      rw [ta12 C FB.comon.comul (C.id [A]) (C.id [B]), C.tensor_id]; rfl
    rw [ha, hb, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
  have hpost : C.tensor (C.id [A, B]) (C.tensor FA.mon.mul FB.mon.mul) =
      C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) (C.tensor FA.mon.mul (C.id [B]))) (C.id [B])) :
          C.Hom [A, B, A, A, B, B] [A, B, A, B, B])
        (C.tensor (C.id [A, B, A]) FB.mon.mul : C.Hom [A, B, A, B, B] [A, B, A, B]) := by
    have ha : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) (C.tensor FA.mon.mul (C.id [B]))) (C.id [B])) =
        C.tensor (C.id [A, B]) (C.tensor FA.mon.mul (C.id [B, B])) := by
      rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
      congr 1
      rw [ta11 C (C.id [B]) (C.tensor FA.mon.mul (C.id [B])) (C.id [B])]
      congr 1
      rw [ta21 C FA.mon.mul (C.id [B]) (C.id [B]), C.tensor_id]; rfl
    have hb : C.tensor (C.id [A, B, A]) FB.mon.mul =
        C.tensor (C.id [A, B]) (C.tensor (C.id [A]) FB.mon.mul) := by
      rw [id_triple_l C A B A, ta22 C (C.id [A, B]) (C.id [A]) FB.mon.mul]
    rw [ha, hb, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
  rw [hpre, hpost]
  simp only [C.comp_assoc]
  congr 1
  rw [← C.comp_assoc, ← C.comp_assoc]
  congr 1
  rw [tensor_comp_id_left, tensor_comp_id_right, tensor_comp_id_left, tensor_comp_id_right, C.comp_assoc]

private theorem frob_right_rhs_rewrite {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A]) :
    C.comp (smashMul C FA.mon FB.mon ψ) (smashComul C FA.comon FB.comon φ) =
    C.comp (C.tensor FA.comon.comul (C.id [B, A, B]) : C.Hom [A, B, A, B] [A, A, B, A, B])
      (C.comp
        (C.tensor (C.id [A])
          (C.tensor
            (C.comp (C.tensor (C.id [A]) ψ : C.Hom [A, B, A] [A, A, B])
              (C.comp (C.tensor FA.mon.mul FB.comon.comul : C.Hom [A, A, B] [A, B, B])
                (C.tensor φ (C.id [B]) : C.Hom [A, B, B] [B, A, B])))
            (C.id [B])) :
          C.Hom [A, A, B, A, B] [A, B, A, B, B])
        (C.tensor (C.id [A, B, A]) FB.mon.mul : C.Hom [A, B, A, B, B] [A, B, A, B])) := by
  dsimp only [smashMul, smashComul]
  rw [← tensor_comp_id_right, ← tensor_comp_id_right]
  rw [← tensor_comp_id_left, ← tensor_comp_id_left]
  have h1 :
      C.comp (C.tensor FA.comon.comul (C.id [B, A, B]) : C.Hom [A, B, A, B] [A, A, B, A, B])
        (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) ψ) (C.id [B])) : C.Hom [A, A, B, A, B] [A, A, A, B, B]) =
      C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
        (C.tensor FA.comon.comul (C.id [A, B, B]) : C.Hom [A, A, B, B] [A, A, A, B, B]) := by
    have ha : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [A]) ψ) (C.id [B])) =
        C.tensor (C.id [A, A]) (C.tensor ψ (C.id [B])) := by
      rw [id_pair C A A, ta11 C (C.id [A]) (C.id [A]) (C.tensor ψ (C.id [B]))]
      congr 1
      exact ta11 C (C.id [A]) ψ (C.id [B])
    rw [ha, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
  have h2 :
      C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor φ (C.id [B])) (C.id [B])) : C.Hom [A, A, B, B, B] [A, B, A, B, B])
        (C.tensor (C.id [A, B, A]) FB.mon.mul : C.Hom [A, B, A, B, B] [A, B, A, B]) =
      C.comp (C.tensor (C.id [A, A, B]) FB.mon.mul : C.Hom [A, A, B, B, B] [A, A, B, B])
        (C.tensor (C.id [A]) (C.tensor φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B]) := by
    have ha : C.tensor (C.id [A]) (C.tensor (C.tensor φ (C.id [B])) (C.id [B])) =
        C.tensor (C.id [A]) (C.tensor φ (C.id [B, B])) := by
      congr 1
      rw [ta22 C φ (C.id [B]) (C.id [B]), C.tensor_id]; rfl
    have hb : C.tensor (C.id [A, B, A]) FB.mon.mul =
        C.tensor (C.id [A]) (C.tensor (C.id [B, A]) FB.mon.mul) := by
      rw [id_triple_r C A B A, ta11 C (C.id [A]) (C.id [B, A]) FB.mon.mul]
    have hc : C.tensor (C.id [A, A, B]) FB.mon.mul =
        C.tensor (C.id [A]) (C.tensor (C.id [A, B]) FB.mon.mul) := by
      rw [id_triple_r C A A B, ta11 C (C.id [A]) (C.id [A, B]) FB.mon.mul]
    rw [ha, hb, hc, tensor_comp_id_left, tensor_comp_id_left, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
  have h3 :
      C.comp (C.tensor FA.comon.comul (C.id [A, B, B]) : C.Hom [A, A, B, B] [A, A, A, B, B])
        (C.comp (C.tensor (C.id [A]) (C.tensor (C.tensor FA.mon.mul FB.comon.comul) (C.id [B])) : C.Hom [A, A, A, B, B] [A, A, B, B, B])
          (C.tensor (C.id [A, A, B]) FB.mon.mul : C.Hom [A, A, B, B, B] [A, A, B, B])) =
      C.comp (C.tensor FA.mon.mul FB.mon.mul) (C.tensor FA.comon.comul FB.comon.comul) := by
    have ha : C.tensor FA.comon.comul (C.id [A, B, B]) =
        C.tensor (C.tensor FA.comon.comul (C.id [A])) (C.id [B, B]) := by
      rw [id_triple_r C A B B]
      exact (ta12 C FA.comon.comul (C.id [A]) (C.id [B, B])).symm
    have hb : C.tensor (C.id [A]) (C.tensor (C.tensor FA.mon.mul FB.comon.comul) (C.id [B])) =
        C.tensor (C.tensor (C.id [A]) FA.mon.mul) (C.tensor FB.comon.comul (C.id [B])) := by
      rw [ta11 C (C.id [A]) FA.mon.mul (C.tensor FB.comon.comul (C.id [B]))]
      congr 1
      exact ta21 C FA.mon.mul FB.comon.comul (C.id [B])
    have hc : C.tensor (C.id [A, A, B]) FB.mon.mul =
        C.tensor (C.id [A, A]) (C.tensor (C.id [B]) FB.mon.mul) := by
      rw [id_triple_l C A A B, ta22 C (C.id [A, A]) (C.id [B]) FB.mon.mul]
    rw [ha, hb, hc, C.tensor_comp, C.tensor_comp]; simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
    have hfrA : C.comp (C.tensor FA.comon.comul (C.id [A]) : C.Hom [A, A] [A, A, A])
        (C.tensor (C.id [A]) FA.mon.mul : C.Hom [A, A, A] [A, A]) =
        C.comp FA.mon.mul FA.comon.comul := FA.frob_right
    have hfrB : C.comp (C.tensor FB.comon.comul (C.id [B]) : C.Hom [B, B] [B, B, B])
        (C.tensor (C.id [B]) FB.mon.mul : C.Hom [B, B, B] [B, B]) =
        C.comp FB.mon.mul FB.comon.comul := FB.frob_right
    rw [hfrA, hfrB, C.tensor_comp]
  symm
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensor FA.comon.comul (C.id [B, A, B])), h1, C.comp_assoc, h2]
  rw [← C.comp_assoc (C.tensor (C.id [A]) (C.tensor (C.tensor FA.mon.mul FB.comon.comul) (C.id [B]))),
    ← C.comp_assoc (C.tensor FA.comon.comul (C.id [A, B, B])), h3, C.comp_assoc]

private theorem part2a_iff {Obj : Type} (C : StrictDiagramCat Obj) (A B : Obj)
    (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (Dψ : AlgDistLaw C FA.mon FB.mon) (Dφ : CoalgDistLaw C FA.comon FB.comon) :
    (∃ F : FrobeniusObj C [A, B],
      F.mon.mul = smashMul C FA.mon FB.mon Dψ.ψ ∧
      F.mon.unit = smashUnit C FA.mon FB.mon ∧
      F.comon.comul = smashComul C FA.comon FB.comon Dφ.φ ∧
      F.comon.counit = smashCounit C FA.comon FB.comon) ↔
    (LeftFrobBeck C FA FB Dψ.ψ Dφ.φ ∧ RightFrobBeck C FA FB Dψ.ψ Dφ.φ) := by
  constructor
  · rintro ⟨F, hmul, _, hcomul, _⟩
    have hfl := F.frob_left
    have hfr := F.frob_right
    dsimp only [castHom] at hfl hfr
    rw [hmul, hcomul] at hfl hfr
    constructor
    · -- LeftFrobBeck from hfl
      rw [frob_left_lhs_rewrite, frob_left_rhs_rewrite] at hfl
      have hcap := congrArg
        (fun f => C.comp (C.tensor FA.mon.unit (C.id [B, A, B]) : C.Hom [B, A, B] [A, B, A, B])
          (C.comp f (C.tensor (C.id [A, B, A]) FB.comon.counit : C.Hom [A, B, A, B] [A, B, A]))) hfl
      have hstrip : ∀ (K : C.Hom [B, A, B] [A, B, A]),
          C.comp (C.tensor FA.mon.unit (C.id [B, A, B]) : C.Hom [B, A, B] [A, B, A, B])
            (C.comp
              (C.comp (C.tensor (C.id [A, B, A]) FB.comon.comul : C.Hom [A, B, A, B] [A, B, A, B, B])
                (C.comp (C.tensor (C.id [A]) (C.tensor K (C.id [B])) : C.Hom [A, B, A, B, B] [A, A, B, A, B])
                  (C.tensor FA.mon.mul (C.id [B, A, B]) : C.Hom [A, A, B, A, B] [A, B, A, B])))
              (C.tensor (C.id [A, B, A]) FB.comon.counit : C.Hom [A, B, A, B] [A, B, A])) = K := by
        intro K
        -- Pull η_A through to meet μ_A, and ε_B through to meet Δ_B
        have h_u1 : C.comp (C.tensor FA.mon.unit (C.id [B, A, B]) : C.Hom [B, A, B] [A, B, A, B])
            (C.tensor (C.id [A, B, A]) FB.comon.comul : C.Hom [A, B, A, B] [A, B, A, B, B]) =
            C.comp (C.tensor (C.id [B, A]) FB.comon.comul : C.Hom [B, A, B] [B, A, B, B])
              (C.tensor FA.mon.unit (C.id [B, A, B, B]) : C.Hom [B, A, B, B] [A, B, A, B, B]) := by
          have ha : C.tensor (C.id [A, B, A]) FB.comon.comul =
              C.tensor (C.id [A]) (C.tensor (C.id [B, A]) FB.comon.comul) := by
            rw [id_triple_r C A B A, ta11 C (C.id [A]) (C.id [B, A]) FB.comon.comul]
          rw [ha, ← C.tensor_empty_left (C.tensor (C.id [B, A]) FB.comon.comul), C.tensor_comp, C.tensor_comp]
          simp only [C.id_comp, C.comp_id, C.tensor_empty_left, List.cons_append, List.nil_append]
        have h_u2 : C.comp (C.tensor FA.mon.unit (C.id [B, A, B, B]) : C.Hom [B, A, B, B] [A, B, A, B, B])
            (C.tensor (C.id [A]) (C.tensor K (C.id [B])) : C.Hom [A, B, A, B, B] [A, A, B, A, B]) =
            C.comp (C.tensor K (C.id [B]) : C.Hom [B, A, B, B] [A, B, A, B])
              (C.tensor FA.mon.unit (C.id [A, B, A, B]) : C.Hom [A, B, A, B] [A, A, B, A, B]) := by
          rw [← C.tensor_empty_left (C.tensor K (C.id [B])), C.tensor_comp, C.tensor_comp]
          simp only [C.id_comp, C.comp_id, C.tensor_empty_left, List.cons_append, List.nil_append]
        have h_u3 : C.comp (C.tensor FA.mon.unit (C.id [A, B, A, B]) : C.Hom [A, B, A, B] [A, A, B, A, B])
            (C.tensor FA.mon.mul (C.id [B, A, B]) : C.Hom [A, A, B, A, B] [A, B, A, B]) = C.id [A, B, A, B] := by
          have ha : C.tensor FA.mon.unit (C.id [A, B, A, B]) =
              C.tensor (C.tensor FA.mon.unit (C.id [A])) (C.id [B, A, B]) := by
            rw [id_quad_l C A B A B]
            exact (ta01 C FA.mon.unit (C.id [A]) (C.id [B, A, B])).symm
          rw [ha, C.tensor_comp, FA.mon.unit_mul]; simp only [C.id_comp, C.tensor_id, List.cons_append, List.nil_append]
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (C.tensor FA.mon.unit _), h_u1, C.comp_assoc, ← C.comp_assoc (C.tensor FA.mon.unit _), h_u2, C.comp_assoc, ← C.comp_assoc (C.tensor FA.mon.unit _), h_u3]
        simp only [C.id_comp, List.cons_append, List.nil_append]
        rw [interchange_lr]
        have h_e : C.comp (C.tensor (C.id [B, A]) FB.comon.comul : C.Hom [B, A, B] [B, A, B, B])
            (C.tensor K FB.comon.counit : C.Hom [B, A, B, B] [A, B, A]) =
            C.comp (C.tensor (C.id [B, A]) (C.comp FB.comon.comul (C.tensor (C.id [B]) FB.comon.counit)) : C.Hom [B, A, B] [B, A, B])
              (C.tensor K (C.id []) : C.Hom [B, A, B] [A, B, A]) := by
          have ha : (C.tensor K FB.comon.counit : C.Hom [B, A, B, B] [A, B, A]) =
              C.comp (C.tensor (C.id [B, A]) (C.tensor (C.id [B]) FB.comon.counit) : C.Hom [B, A, B, B] [B, A, B])
                (C.tensor K (C.id []) : C.Hom [B, A, B] [A, B, A]) := by
            have hb : C.tensor (C.id [B, A]) (C.tensor (C.id [B]) FB.comon.counit) =
                C.tensor (C.id [B, A, B]) FB.comon.counit := by
              have h3id : C.id [B, A, B] = C.tensor (C.id [B, A]) (C.id [B]) := (C.tensor_id [B, A] [B]).symm
              rw [h3id, ta22 C (C.id [B, A]) (C.id [B]) FB.comon.counit]
            rw [hb, interchange_rl]
          rw [ha, ← C.comp_assoc, tensor_comp_id_left]
        rw [h_e]
        have hFB : C.comp FB.comon.comul (C.tensor (C.id [B]) FB.comon.counit) = C.id [B] :=
          FB.comon.comul_counit
        rw [hFB, C.tensor_id, C.id_comp]
        exact C.tensor_empty_right K
      rw [hstrip, hstrip] at hcap
      exact hcap
    · -- RightFrobBeck from hfr
      rw [frob_right_lhs_rewrite, frob_right_rhs_rewrite] at hfr
      have hcap := congrArg
        (fun f => C.comp (C.tensor (C.id [A, B, A]) FB.mon.unit : C.Hom [A, B, A] [A, B, A, B])
          (C.comp f (C.tensor FA.comon.counit (C.id [B, A, B]) : C.Hom [A, B, A, B] [B, A, B]))) hfr
      have hstrip : ∀ (K : C.Hom [A, B, A] [B, A, B]),
          C.comp (C.tensor (C.id [A, B, A]) FB.mon.unit : C.Hom [A, B, A] [A, B, A, B])
            (C.comp
              (C.comp (C.tensor FA.comon.comul (C.id [B, A, B]) : C.Hom [A, B, A, B] [A, A, B, A, B])
                (C.comp (C.tensor (C.id [A]) (C.tensor K (C.id [B])) : C.Hom [A, A, B, A, B] [A, B, A, B, B])
                  (C.tensor (C.id [A, B, A]) FB.mon.mul : C.Hom [A, B, A, B, B] [A, B, A, B])))
              (C.tensor FA.comon.counit (C.id [B, A, B]) : C.Hom [A, B, A, B] [B, A, B])) = K := by
        intro K
        have h_u1 : C.comp (C.tensor (C.id [A, B, A]) FB.mon.unit : C.Hom [A, B, A] [A, B, A, B])
            (C.tensor FA.comon.comul (C.id [B, A, B]) : C.Hom [A, B, A, B] [A, A, B, A, B]) =
            C.comp (C.tensor FA.comon.comul (C.id [B, A]) : C.Hom [A, B, A] [A, A, B, A])
              (C.tensor (C.id [A, A, B, A]) FB.mon.unit : C.Hom [A, A, B, A] [A, A, B, A, B]) := by
          have ha : C.tensor FA.comon.comul (C.id [B, A, B]) =
              C.tensor (C.tensor FA.comon.comul (C.id [B, A])) (C.id [B]) := by
            rw [id_triple_l C B A B]
            exact (ta12 C FA.comon.comul (C.id [B, A]) (C.id [B])).symm
          rw [ha, ← C.tensor_empty_right (C.tensor FA.comon.comul (C.id [B, A])), C.tensor_comp, C.tensor_comp]
          simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
          congr 1
          exact C.tensor_empty_right (C.tensor FA.comon.comul (C.id [B, A]) : C.Hom [A, B, A] [A, A, B, A])
        have h_u2 : C.comp (C.tensor (C.id [A, A, B, A]) FB.mon.unit : C.Hom [A, A, B, A] [A, A, B, A, B])
            (C.tensor (C.id [A]) (C.tensor K (C.id [B])) : C.Hom [A, A, B, A, B] [A, B, A, B, B]) =
            C.comp (C.tensor (C.id [A]) K : C.Hom [A, A, B, A] [A, B, A, B])
              (C.tensor (C.id [A, B, A, B]) FB.mon.unit : C.Hom [A, B, A, B] [A, B, A, B, B]) := by
          have ha : C.tensor (C.id [A, A, B, A]) FB.mon.unit =
              C.tensor (C.id [A]) (C.tensor (C.id [A, B, A]) FB.mon.unit) := by
            rw [id_quad_l C A A B A, ta11 C (C.id [A]) (C.id [A, B, A]) FB.mon.unit]
          have hb : C.tensor (C.id [A, B, A, B]) FB.mon.unit =
              C.tensor (C.id [A]) (C.tensor (C.id [B, A, B]) FB.mon.unit) := by
            rw [id_quad_l C A B A B, ta11 C (C.id [A]) (C.id [B, A, B]) FB.mon.unit]
          rw [ha, hb, ← C.tensor_empty_right K, tensor_comp_id_left, tensor_comp_id_left,
            C.tensor_comp, C.tensor_comp]
          simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
          congr 2
          exact C.tensor_empty_right K
        have h_u3 : C.comp (C.tensor (C.id [A, B, A, B]) FB.mon.unit : C.Hom [A, B, A, B] [A, B, A, B, B])
            (C.tensor (C.id [A, B, A]) FB.mon.mul : C.Hom [A, B, A, B, B] [A, B, A, B]) = C.id [A, B, A, B] := by
          have ha : C.tensor (C.id [A, B, A, B]) FB.mon.unit =
              C.tensor (C.id [A, B, A]) (C.tensor (C.id [B]) FB.mon.unit) := by
            have h4id : C.id [A, B, A, B] = C.tensor (C.id [A, B, A]) (C.id [B]) := (C.tensor_id [A, B, A] [B]).symm
            rw [h4id]
            exact C.tensor_assoc (C.id [A, B, A]) (C.id [B]) FB.mon.unit
          rw [ha, tensor_comp_id_left]
          have hFB : C.comp (C.tensor (C.id [B]) FB.mon.unit) FB.mon.mul = C.id [B] := FB.mon.mul_unit
          rw [hFB]
          exact C.tensor_id [A, B, A] [B]
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (C.tensor (C.id [A, B, A]) FB.mon.unit), h_u1, C.comp_assoc,
          ← C.comp_assoc (C.tensor (C.id [A, A, B, A]) FB.mon.unit), h_u2, C.comp_assoc,
          ← C.comp_assoc (C.tensor (C.id [A, B, A, B]) FB.mon.unit), h_u3]
        simp only [C.id_comp, List.cons_append, List.nil_append]
        rw [interchange_rl]
        have h_e : C.comp (C.tensor FA.comon.comul (C.id [B, A]) : C.Hom [A, B, A] [A, A, B, A])
            (C.tensor FA.comon.counit K : C.Hom [A, A, B, A] [B, A, B]) =
            C.comp (C.tensor (C.comp FA.comon.comul (C.tensor FA.comon.counit (C.id [A]))) (C.id [B, A]) : C.Hom [A, B, A] [A, B, A])
              (C.tensor (C.id []) K : C.Hom [A, B, A] [B, A, B]) := by
          have ha : (C.tensor FA.comon.counit K : C.Hom [A, A, B, A] [B, A, B]) =
              C.comp (C.tensor (C.tensor FA.comon.counit (C.id [A])) (C.id [B, A]) : C.Hom [A, A, B, A] [A, B, A])
                (C.tensor (C.id []) K : C.Hom [A, B, A] [B, A, B]) := by
            have hb : C.tensor (C.tensor FA.comon.counit (C.id [A])) (C.id [B, A]) =
                C.tensor FA.comon.counit (C.id [A, B, A]) := by
              rw [ta10 C FA.comon.counit (C.id [A]) (C.id [B, A]), C.tensor_id]
              rfl
            rw [hb, interchange_lr]
          rw [ha, ← C.comp_assoc, tensor_comp_id_right]
        rw [h_e, FA.comon.counit_comul, C.tensor_id, C.id_comp, C.tensor_empty_left]
      rw [hstrip, hstrip] at hcap
      exact hcap
  · rintro ⟨hLFB, hRFB⟩
    refine ⟨⟨smashMonoid C FA.mon FB.mon Dψ, smashComonoid C FA.comon FB.comon Dφ, ?_, ?_⟩,
      rfl, rfl, rfl, rfl⟩
    · dsimp only [smashMonoid, smashComonoid, castHom]
      rw [frob_left_lhs_rewrite, frob_left_rhs_rewrite, hLFB]
    · dsimp only [smashMonoid, smashComonoid, castHom]
      rw [frob_right_lhs_rewrite, frob_right_rhs_rewrite, hRFB]

private theorem part2b_mate_unique {Obj : Type} (C : StrictDiagramCat Obj) (A B : Obj)
    (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (Dψ : AlgDistLaw C FA.mon FB.mon) (Dφ : CoalgDistLaw C FA.comon FB.comon)
    (hLFB : LeftFrobBeck C FA FB Dψ.ψ Dφ.φ)
    (hφ_unit : C.comp (C.tensor (C.id [A]) FB.mon.unit) Dφ.φ = C.tensor FB.mon.unit (C.id [A])) :
    Dφ.φ = frobMate C FA Dψ.ψ := by
  let βA : C.Hom [A, A] [] := C.comp FA.mon.mul FA.comon.counit
  let γA : C.Hom [] [A, A] := C.comp FA.mon.unit FA.comon.comul
  -- Wrap both sides of LFB with (id [A, B] ⊗ η_A ⊗ η_B) on input and (β_A ⊗ id [B, A]) on output
  have hwrap := congrArg
    (fun f => C.comp
      (C.tensor (C.id [A, B]) (C.tensor FA.mon.unit FB.mon.unit) : C.Hom [A, B] [A, B, A, B])
      (C.comp (C.tensor (C.id [A]) f : C.Hom [A, B, A, B] [A, A, B, A])
        (C.tensor βA (C.id [B, A]) : C.Hom [A, A, B, A] [B, A]))) hLFB
  have hRHS :
      C.comp (C.tensor (C.id [A, B]) (C.tensor FA.mon.unit FB.mon.unit) : C.Hom [A, B] [A, B, A, B])
        (C.comp
          (C.tensor (C.id [A])
            (C.comp (C.tensor Dψ.ψ (C.id [B]) : C.Hom [B, A, B] [A, B, B])
              (C.comp (C.tensor FA.comon.comul FB.mon.mul : C.Hom [A, B, B] [A, A, B])
                (C.tensor (C.id [A]) Dφ.φ : C.Hom [A, A, B] [A, B, A]))) : C.Hom [A, B, A, B] [A, A, B, A])
          (C.tensor βA (C.id [B, A]) : C.Hom [A, A, B, A] [B, A])) = Dφ.φ := by
    rw [← tensor_comp_id_left, ← tensor_comp_id_left, ← C.comp_assoc, ← C.comp_assoc]
    have h1 : C.comp (C.tensor (C.id [A, B]) (C.tensor FA.mon.unit FB.mon.unit) : C.Hom [A, B] [A, B, A, B])
        (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B]) =
        C.tensor (C.id [A]) (C.tensor FA.mon.unit (C.tensor (C.id [B]) FB.mon.unit)) := by
      have ha : C.tensor (C.id [A, B]) (C.tensor FA.mon.unit FB.mon.unit) =
          C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) FA.mon.unit) FB.mon.unit) := by
        rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
        congr 1
        exact (ta11 C (C.id [B]) FA.mon.unit FB.mon.unit).symm
      rw [ha, C.tensor_comp, C.id_comp, C.tensor_comp, Dψ.unit_right, C.comp_id]
      congr 1
      exact ta01 C FA.mon.unit (C.id [B]) FB.mon.unit
    rw [h1, ← C.comp_assoc (C.tensor (C.id [A]) _), tensor_comp_id_left, C.tensor_comp, C.id_comp, C.tensor_comp]
    have hFB : C.comp (C.tensor (C.id [B]) FB.mon.unit) FB.mon.mul = C.id [B] := FB.mon.mul_unit
    rw [hFB, ← tensor_comp_id_left]
    -- Now: (id A ⊗ (γ_A ⊗ id B)) ; (id A ⊗ (id A ⊗ φ)) ; (β_A ⊗ id [B, A])
    have h2 : C.comp (C.tensor (C.id [A]) (C.tensor γA (C.id [B])) : C.Hom [A, B] [A, A, A, B])
        (C.comp (C.tensor (C.id [A]) (C.tensor (C.id [A]) Dφ.φ) : C.Hom [A, A, A, B] [A, A, B, A])
          (C.tensor βA (C.id [B, A]) : C.Hom [A, A, B, A] [B, A])) = Dφ.φ := by
      rw [← C.comp_assoc]
      have ha : C.tensor (C.id [A]) (C.tensor γA (C.id [B])) =
          C.tensor (C.tensor (C.id [A]) γA) (C.id [B]) :=
        (ta11 C (C.id [A]) γA (C.id [B])).symm
      have hb : C.tensor (C.id [A]) (C.tensor (C.id [A]) Dφ.φ) =
          C.tensor (C.id [A, A]) Dφ.φ := by
        rw [id_pair C A A, ta11 C (C.id [A]) (C.id [A]) Dφ.φ]
      -- Pull φ past β_A using interchange
      rw [C.comp_assoc, hb, interchange_rl]
      -- Now: (id A ⊗ (γ_A ⊗ id B)) ; (β_A ⊗ φ)
      have hd : (C.tensor βA Dφ.φ : C.Hom [A, A, A, B] [B, A]) =
          C.comp (C.tensor (C.tensor βA (C.id [A])) (C.id [B]) : C.Hom [A, A, A, B] [A, B])
            (C.tensor (C.id []) Dφ.φ : C.Hom [A, B] [B, A]) := by
        have he : C.tensor (C.tensor βA (C.id [A])) (C.id [B]) =
            C.tensor βA (C.id [A, B]) := by
          have hta : C.tensor (C.tensor βA (C.id [A])) (C.id [B]) =
              C.tensor βA (C.tensor (C.id [A]) (C.id [B])) := C.tensor_assoc βA (C.id [A]) (C.id [B])
          rw [hta, C.tensor_id]
          rfl
        rw [he, interchange_lr]
      rw [ha, hd, ← C.comp_assoc, C.tensor_comp, C.id_comp, frob_snake_left_1 C FA,
        C.tensor_id [A] [B], C.id_comp, C.tensor_empty_left]
    rw [C.comp_assoc]
    exact h2
  have hLHS :
      C.comp (C.tensor (C.id [A, B]) (C.tensor FA.mon.unit FB.mon.unit) : C.Hom [A, B] [A, B, A, B])
        (C.comp
          (C.tensor (C.id [A])
            (C.comp (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B])) : C.Hom [B, A, B] [B, A, A, B])
              (C.comp (C.tensor Dψ.ψ Dφ.φ : C.Hom [B, A, A, B] [A, B, B, A])
                (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A])) : C.Hom [A, B, B, A] [A, B, A]))) :
            C.Hom [A, B, A, B] [A, A, B, A])
          (C.tensor βA (C.id [B, A]) : C.Hom [A, A, B, A] [B, A])) = frobMate C FA Dψ.ψ := by
    dsimp only [frobMate]
    rw [← tensor_comp_id_left, ← tensor_comp_id_left, ← C.comp_assoc, ← C.comp_assoc]
    have h1 : C.comp (C.tensor (C.id [A, B]) (C.tensor FA.mon.unit FB.mon.unit) : C.Hom [A, B] [A, B, A, B])
        (C.tensor (C.id [A]) (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B]))) : C.Hom [A, B, A, B] [A, B, A, A, B]) =
        C.tensor (C.id [A, B]) (C.tensor γA FB.mon.unit) := by
      have ha : C.tensor (C.id [A]) (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B]))) =
          C.tensor (C.id [A, B]) (C.tensor FA.comon.comul (C.id [B])) := by
        rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
      rw [ha, C.tensor_comp, C.id_comp, C.tensor_comp, C.comp_id]
    rw [h1]
    -- Now compose (id [A, B] ⊗ (γ_A ⊗ η_B)) ; (id A ⊗ (ψ ⊗ φ)) ; (id A ⊗ (id A ⊗ μ_B ⊗ id A))
    have h2 :
        C.comp (C.tensor (C.id [A, B]) (C.tensor γA FB.mon.unit) : C.Hom [A, B] [A, B, A, A, B])
          (C.comp (C.tensor (C.id [A]) (C.tensor Dψ.ψ Dφ.φ) : C.Hom [A, B, A, A, B] [A, A, B, B, A])
            (C.tensor (C.id [A]) (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A]))) : C.Hom [A, A, B, B, A] [A, A, B, A])) =
        C.comp (C.tensor (C.id [A, B]) γA : C.Hom [A, B] [A, B, A, A])
          (C.tensor (C.id [A]) (C.tensor Dψ.ψ (C.id [A])) : C.Hom [A, B, A, A] [A, A, B, A]) := by
      have hsplit : C.tensor (C.id [A, B]) (C.tensor γA FB.mon.unit) =
          C.comp (C.tensor (C.id [A, B]) γA : C.Hom [A, B] [A, B, A, A])
            (C.tensor (C.id [A, B, A, A]) FB.mon.unit : C.Hom [A, B, A, A] [A, B, A, A, B]) := by
        have h_er : C.tensor (C.id [A, B]) (C.tensor γA (C.id [])) = C.tensor (C.id [A, B]) γA := by
          congr 1
          exact C.tensor_empty_right γA
        have hb : C.tensor (C.id [A, B, A, A]) FB.mon.unit =
            C.tensor (C.id [A, B]) (C.tensor (C.id [A, A]) FB.mon.unit) := by
          rw [id_quad_mid C A B A A, ta22 C (C.id [A, B]) (C.id [A, A]) FB.mon.unit]
        rw [← h_er, hb, C.tensor_comp, C.tensor_comp]
        simp only [C.id_comp, C.comp_id, List.cons_append, List.nil_append]
      rw [hsplit, C.comp_assoc]
      congr 1
      rw [← C.comp_assoc]
      have ha : C.tensor (C.id [A, B, A, A]) FB.mon.unit =
          C.tensor (C.id [A]) (C.tensor (C.id [B, A]) (C.tensor (C.id [A]) FB.mon.unit)) := by
        rw [id_quad_l C A B A A, ta11 C (C.id [A]) (C.id [B, A, A]) FB.mon.unit]
        congr 1
        rw [id_triple_l C B A A, ta22 C (C.id [B, A]) (C.id [A]) FB.mon.unit]
      rw [ha, tensor_comp_id_left, tensor_comp_id_left]
      congr 1
      rw [C.tensor_comp, C.id_comp, hφ_unit]
      have hb : C.tensor Dψ.ψ (C.tensor FB.mon.unit (C.id [A])) =
          C.comp (C.tensor Dψ.ψ (C.id [A]) : C.Hom [B, A, A] [A, B, A])
            (C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) FB.mon.unit) (C.id [A])) : C.Hom [A, B, A] [A, B, B, A]) := by
        have hc : C.tensor (C.id [A]) (C.tensor (C.tensor (C.id [B]) FB.mon.unit) (C.id [A])) =
            C.tensor (C.id [A, B]) (C.tensor FB.mon.unit (C.id [A])) := by
          rw [id_pair C A B, ta11 C (C.id [A]) (C.id [B]) _]
          congr 1
          exact ta11 C (C.id [B]) FB.mon.unit (C.id [A])
        have hd : C.tensor Dψ.ψ (C.id [A]) =
            C.tensor Dψ.ψ (C.tensor (C.id []) (C.id [A])) := by rw [C.tensor_empty_left]
        rw [hc, interchange_lr]
      rw [hb, C.comp_assoc, tensor_comp_id_left, tensor_comp_id_right]
      have hFB : C.comp (C.tensor (C.id [B]) FB.mon.unit) FB.mon.mul = C.id [B] := FB.mon.mul_unit
      rw [hFB, C.tensor_id [B] [A]]
      simp only [List.cons_append, List.nil_append, C.tensor_id, C.comp_id]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.tensor (C.id [A]) (C.tensor Dψ.ψ Dφ.φ)),
      ← C.comp_assoc (C.tensor (C.id [A, B]) (C.tensor γA FB.mon.unit)), h2]
    exact C.comp_assoc _ _ _
  rw [← hRHS, ← hwrap, hLHS]

end Part2_Frobenius

section Part3_MatF3

private theorem f3Add_comm (a b : Fin 3) : f3Add a b = f3Add b a := by revert a b; decide
private theorem f3Add_assoc (a b c : Fin 3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by
  revert a b c; decide
private theorem f3Add_zero (a : Fin 3) : f3Add a ⟨0, by decide⟩ = a := by revert a; decide
private theorem f3Zero_add (a : Fin 3) : f3Add ⟨0, by decide⟩ a = a := by revert a; decide
private theorem f3Mul_comm (a b : Fin 3) : f3Mul a b = f3Mul b a := by revert a b; decide
private theorem f3Mul_assoc (a b c : Fin 3) : f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by
  revert a b c; decide
private theorem f3Mul_one (a : Fin 3) : f3Mul a ⟨1, by decide⟩ = a := by revert a; decide
private theorem f3One_mul (a : Fin 3) : f3Mul ⟨1, by decide⟩ a = a := by revert a; decide
private theorem f3Mul_zero (a : Fin 3) : f3Mul a ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  revert a; decide
private theorem f3Zero_mul (a : Fin 3) : f3Mul ⟨0, by decide⟩ a = ⟨0, by decide⟩ := by
  revert a; decide
private theorem f3Mul_add (a b c : Fin 3) :
    f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by revert a b c; decide
private theorem f3Add_mul (a b c : Fin 3) :
    f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by revert a b c; decide

private theorem f3Sum_congr {n : Nat} {f g : Fin n → Fin 3} (h : ∀ i, f i = g i) :
    f3Sum f = f3Sum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [f3Sum]
      rw [ih (fun i => h _), h]

private theorem f3Sum_zero (n : Nat) : f3Sum (fun _ : Fin n => (⟨0, by decide⟩ : Fin 3)) = ⟨0, by decide⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [f3Sum, ih, f3Add_zero]

private theorem f3Sum_add {n : Nat} (f g : Fin n → Fin 3) :
    f3Sum (fun i => f3Add (f i) (g i)) = f3Add (f3Sum f) (f3Sum g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [f3Sum, ih]
      rw [f3Add_assoc, f3Add_assoc]
      congr 1
      rw [← f3Add_assoc, f3Add_comm (f3Sum (fun i : Fin n => g _)), f3Add_assoc]

private theorem f3Sum_mul_left {n : Nat} (c : Fin 3) (f : Fin n → Fin 3) :
    f3Sum (fun i => f3Mul c (f i)) = f3Mul c (f3Sum f) := by
  induction n with
  | zero => exact (f3Mul_zero c).symm
  | succ n ih => simp only [f3Sum, ih, f3Mul_add]

private theorem f3Sum_mul_right {n : Nat} (f : Fin n → Fin 3) (c : Fin 3) :
    f3Sum (fun i => f3Mul (f i) c) = f3Mul (f3Sum f) c := by
  induction n with
  | zero => exact (f3Zero_mul c).symm
  | succ n ih => simp only [f3Sum, ih, f3Add_mul]

private theorem f3Sum_comm {m n : Nat} (f : Fin m → Fin n → Fin 3) :
    f3Sum (fun i => f3Sum (fun j => f i j)) = f3Sum (fun j => f3Sum (fun i => f i j)) := by
  induction m with
  | zero => simp only [f3Sum, f3Sum_zero]
  | succ m ih =>
      simp only [f3Sum, ih, ← f3Sum_add]

private theorem f3Sum_delta_left {n : Nat} (i : Fin n) (g : Fin n → Fin 3) :
    f3Sum (fun j : Fin n => f3Mul (if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩) (g j)) = g i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      simp only [f3Sum]
      by_cases hi : i.val = n
      · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        subst hieq
        have hzero : f3Sum (fun j : Fin n =>
            f3Mul (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
              then ⟨1, by decide⟩ else ⟨0, by decide⟩) (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
            ⟨0, by decide⟩ := by
          have hcon : f3Sum (fun j : Fin n =>
              f3Mul (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
                then ⟨1, by decide⟩ else ⟨0, by decide⟩) (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
              f3Sum (fun _ : Fin n => ⟨0, by decide⟩) := by
            apply f3Sum_congr
            intro j
            have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
              intro h
              have hval : n = j.val := congrArg Fin.val h
              exact Nat.ne_of_gt j.isLt hval
            rw [if_neg hne, f3Zero_mul]
          rw [hcon, f3Sum_zero]
        rw [hzero, f3Zero_add]
        simp only [ite_true, f3One_mul]
      · have hilt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) hi
        have hne : i ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => hi (congrArg Fin.val h)
        simp only [hne, ite_false, f3Zero_mul, f3Add_zero]
        have heq := ih ⟨i.val, hilt⟩ (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        rw [← heq]
        apply f3Sum_congr
        intro j
        have hiff : (i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ↔ ((⟨i.val, hilt⟩ : Fin n) = j) := by
          constructor
          · intro h; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
          · intro h; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
        by_cases h : ⟨i.val, hilt⟩ = j
        · rw [if_pos h, if_pos (hiff.2 h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]

private theorem f3Sum_delta_right {n : Nat} (f : Fin n → Fin 3) (k : Fin n) :
    f3Sum (fun j : Fin n => f3Mul (f j) (if j = k then ⟨1, by decide⟩ else ⟨0, by decide⟩)) = f k := by
  have h := f3Sum_delta_left k f
  rw [← h]
  apply f3Sum_congr
  intro j
  rw [f3Mul_comm]
  by_cases heq : j = k
  · subst heq; simp
  · have heq' : k ≠ j := fun h' => heq h'.symm
    simp [heq, heq']

private theorem f3Sum_append {a b : Nat} (f : Fin (a + b) → Fin 3) :
    f3Sum f =
      f3Add (f3Sum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
        (f3Sum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero =>
      simp only [f3Sum, f3Add_zero]
      apply f3Sum_congr
      intro i
      rfl
  | succ b ih =>
      change f3Add (f3Sum (fun i : Fin (a + b) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨a + b, Nat.lt_succ_self (a + b)⟩) = _
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), f3Add_assoc]
      rfl

private def finJoin {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val * n + b.val, by
    have h1 : a.val + 1 ≤ m := a.isLt
    have h2 : (a.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) h2⟩

private theorem finSplit_finJoin {m n : Nat} (a : Fin m) (b : Fin n) :
    finSplit (finJoin a b) = (a, b) := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  simp only [finSplit, hn, dite_false, finJoin]
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only
    rw [Nat.mul_comm a.val n, Nat.mul_add_div hpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  · dsimp only
    rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

private theorem finJoin_finSplit {m n : Nat} (i : Fin (m * n)) :
    finJoin (finSplit i).1 (finSplit i).2 = i := by
  have hn : n ≠ 0 := by
    intro h0; rw [h0, Nat.mul_zero] at i; exact Nat.not_lt_zero i.val i.isLt
  simp only [finSplit, hn, dite_false, finJoin]
  apply Fin.ext
  dsimp only
  rw [Nat.mul_comm (i.val / n) n]
  exact Nat.div_add_mod i.val n

private theorem f3Sum_cast {a b : Nat} (h : a = b) (f : Fin a → Fin 3) :
    f3Sum f = f3Sum (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem f3Sum_finSplit {m n : Nat} (f : Fin (m * n) → Fin 3) :
    f3Sum f = f3Sum (fun a : Fin m => f3Sum (fun b : Fin n => f (finJoin a b))) := by
  induction m with
  | zero =>
      exact f3Sum_cast (Nat.zero_mul n) f
  | succ m ih =>
      have hcast : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
      rw [f3Sum_cast hcast f, f3Sum_append]
      simp only [f3Sum]
      congr 1
      rw [ih]
      apply f3Sum_congr; intro a
      apply f3Sum_congr; intro b
      rfl

private def joinListDim : (L1 L2 : List Nat) →
    Fin (listDim L1) → Fin (listDim L2) → Fin (listDim (L1 ++ L2))
  | [], _, _, j => j
  | n :: ns, L2, i, j =>
      let p := finSplit (m := n) (n := listDim ns) i
      finJoin p.1 (joinListDim ns L2 p.2 j)

private theorem splitListDim_joinListDim (L1 L2 : List Nat)
    (i : Fin (listDim L1)) (j : Fin (listDim L2)) :
    splitListDim L1 L2 (joinListDim L1 L2 i j) = (i, j) := by
  induction L1 with
  | nil =>
      simp only [splitListDim, joinListDim]
      refine Prod.ext (Fin.ext ?_) rfl
      have hi : i.val < 1 := i.isLt
      change 0 = i.val
      omega
  | cons n ns ih =>
      simp only [splitListDim, joinListDim, finSplit_finJoin, ih]
      refine Prod.ext ?_ rfl
      exact finJoin_finSplit i

private theorem finSplit_mk {m n : Nat} (a : Fin m) (b : Fin n) (h : a.val * n + b.val < m * n) :
    finSplit (m := m) (n := n) ⟨a.val * n + b.val, h⟩ = (a, b) :=
  finSplit_finJoin a b

private theorem joinListDim_splitListDim (L1 L2 : List Nat)
    (i : Fin (listDim (L1 ++ L2))) :
    joinListDim L1 L2 (splitListDim L1 L2 i).1 (splitListDim L1 L2 i).2 = i := by
  induction L1 with
  | nil => rfl
  | cons n ns ih =>
      dsimp only [splitListDim, joinListDim]
      have hsp := finSplit_finJoin (finSplit (m := n) (n := listDim (ns ++ L2)) i).1
        (splitListDim ns L2 (finSplit (m := n) (n := listDim (ns ++ L2)) i).2).1
      change finJoin (finSplit (finJoin _ _)).1 (joinListDim ns L2 (finSplit (finJoin _ _)).2 _) = i
      rw [hsp]
      dsimp only
      rw [ih]
      exact finJoin_finSplit i

private theorem f3Sum_splitListDim (L1 L2 : List Nat) (f : Fin (listDim (L1 ++ L2)) → Fin 3) :
    f3Sum f = f3Sum (fun i1 : Fin (listDim L1) =>
      f3Sum (fun i2 : Fin (listDim L2) => f (joinListDim L1 L2 i1 i2))) := by
  induction L1 with
  | nil =>
      simp only [listDim, f3Sum, f3Zero_add]
      apply f3Sum_congr
      intro i2
      rfl
  | cons n ns ih =>
      have hL : f3Sum f = f3Sum (fun a : Fin n => f3Sum (fun b : Fin (listDim (ns ++ L2)) => f (finJoin a b))) :=
        f3Sum_finSplit f
      rw [hL]
      have hR : f3Sum (fun i1 : Fin (listDim (n :: ns)) =>
          f3Sum (fun i2 : Fin (listDim L2) => f (joinListDim (n :: ns) L2 i1 i2))) =
        f3Sum (fun a : Fin n => f3Sum (fun b : Fin (listDim ns) =>
          f3Sum (fun i2 : Fin (listDim L2) => f (joinListDim (n :: ns) L2 (finJoin a b) i2)))) :=
        f3Sum_finSplit (m := n) (n := listDim ns) _
      rw [hR]
      apply f3Sum_congr
      intro a
      rw [ih (fun x => f (finJoin a x))]
      apply f3Sum_congr
      intro b
      apply f3Sum_congr
      intro i2
      simp only [joinListDim, finSplit_finJoin]

private theorem joinListDim_val_assoc (L1 L2 L3 : List Nat)
    (i1 : Fin (listDim L1)) (i2 : Fin (listDim L2)) (i3 : Fin (listDim L3)) :
    (joinListDim (L1 ++ L2) L3 (joinListDim L1 L2 i1 i2) i3).val =
      (joinListDim L1 (L2 ++ L3) i1 (joinListDim L2 L3 i2 i3)).val := by
  induction L1 with
  | nil => rfl
  | cons n ns ih =>
      change (joinListDim (n :: (ns ++ L2)) L3
        (joinListDim (n :: ns) L2 i1 i2) i3).val = _
      dsimp only [joinListDim]
      rw [finSplit_finJoin]
      dsimp only [finJoin]
      have hdim : listDim ((ns ++ L2).append L3) = listDim (ns.append (L2 ++ L3)) := by
        change listDim ((ns ++ L2) ++ L3) = listDim (ns ++ (L2 ++ L3))
        rw [List.append_assoc]
      rw [ih, hdim]

private theorem list_eq_fin_val {L1 L2 : List Nat} (h : L1 = L2) (i : Fin (listDim L1)) :
    (h ▸ i : Fin (listDim L2)).val = i.val := by
  subst h; rfl

private theorem mat_cast_apply_LM {L1 L2 M1 M2 : List Nat} (hL : L1 = L2) (hM : M1 = M2)
    (f : Fin (listDim L1) → Fin (listDim M1) → Fin 3)
    (i : Fin (listDim L2)) (j : Fin (listDim M2)) :
    (hL ▸ hM ▸ f : Fin (listDim L2) → Fin (listDim M2) → Fin 3) i j =
      f (hL.symm ▸ i) (hM.symm ▸ j) := by
  subst hL; subst hM; rfl

private theorem mat_cast_apply_ML {L1 L2 M1 M2 : List Nat} (hL : L1 = L2) (hM : M1 = M2)
    (f : Fin (listDim L1) → Fin (listDim M1) → Fin 3)
    (i : Fin (listDim L2)) (j : Fin (listDim M2)) :
    (hM ▸ hL ▸ f : Fin (listDim L2) → Fin (listDim M2) → Fin 3) i j =
      f (hL.symm ▸ i) (hM.symm ▸ j) := by
  subst hL; subst hM; rfl

private theorem splitListDim_assoc (L1 L2 L3 : List Nat)
    (i : Fin (listDim (L1 ++ (L2 ++ L3)))) :
    let j : Fin (listDim ((L1 ++ L2) ++ L3)) := (List.append_assoc L1 L2 L3) ▸ i
    let p1 := splitListDim (L1 ++ L2) L3 j
    let p12 := splitListDim L1 L2 p1.1
    let q1 := splitListDim L1 (L2 ++ L3) i
    let q23 := splitListDim L2 L3 q1.2
    p12.1 = q1.1 ∧ p12.2 = q23.1 ∧ p1.2 = q23.2 := by
  intro j p1 p12 q1 q23
  have hj : joinListDim (L1 ++ L2) L3 (joinListDim L1 L2 q1.1 q23.1) q23.2 = j := by
    apply Fin.ext
    rw [joinListDim_val_assoc]
    have hq23 : joinListDim L2 L3 q23.1 q23.2 = q1.2 := joinListDim_splitListDim L2 L3 q1.2
    rw [hq23, joinListDim_splitListDim]
    have hcast : j.val = i.val := list_eq_fin_val (List.append_assoc L1 L2 L3).symm i
    exact hcast.symm
  have hsp1 := congrArg (splitListDim (L1 ++ L2) L3) hj
  rw [splitListDim_joinListDim] at hsp1
  have h12 : p1.1 = joinListDim L1 L2 q1.1 q23.1 := (congrArg Prod.fst hsp1).symm
  have h3 : p1.2 = q23.2 := (congrArg Prod.snd hsp1).symm
  have hsp2 := congrArg (splitListDim L1 L2) h12
  rw [splitListDim_joinListDim] at hsp2
  exact ⟨congrArg Prod.fst hsp2, congrArg Prod.snd hsp2, h3⟩

private theorem splitListDim_nil_right (L : List Nat) (i : Fin (listDim L)) :
    let j : Fin (listDim (L ++ [])) := (List.append_nil L).symm ▸ i
    (splitListDim L [] j).1 = i ∧ (splitListDim L [] j).2 = ⟨0, by decide⟩ := by
  intro j
  have hj : joinListDim L [] i ⟨0, by decide⟩ = j := by
    apply Fin.ext
    have hval : ∀ (L : List Nat) (i : Fin (listDim L)),
        (joinListDim L [] i ⟨0, by decide⟩).val = i.val := by
      intro L
      induction L with
      | nil =>
          intro i
          have hi : i.val < 1 := i.isLt
          dsimp only [joinListDim]
          omega
      | cons n ns ih =>
          intro i
          dsimp only [joinListDim, finJoin]
          rw [ih]
          have hdim : listDim (ns.append []) = listDim ns := by
            change listDim (ns ++ []) = listDim ns; rw [List.append_nil]
          rw [hdim]
          exact congrArg Fin.val (finJoin_finSplit i)
    rw [hval]
    exact (list_eq_fin_val (List.append_nil L).symm i).symm
  have hsp := congrArg (splitListDim L []) hj
  rw [splitListDim_joinListDim] at hsp
  exact ⟨(congrArg Prod.fst hsp).symm, (congrArg Prod.snd hsp).symm⟩

private def matF3Cat : StrictDiagramCat Nat where
  Hom L M := Fin (listDim L) → Fin (listDim M) → Fin 3
  id := matF3Id
  comp := matF3Comp
  tensor := matF3Tensor
  id_comp f := by
    funext i k
    exact f3Sum_delta_left i (fun j => f j k)
  comp_id f := by
    funext i k
    exact f3Sum_delta_right (fun j => f i j) k
  comp_assoc f g h := by
    funext i l
    dsimp only [matF3Comp]
    have h1 : f3Sum (fun k => f3Mul (f3Sum (fun j => f3Mul (f i j) (g j k))) (h k l)) =
        f3Sum (fun k => f3Sum (fun j => f3Mul (f3Mul (f i j) (g j k)) (h k l))) := by
      apply f3Sum_congr; intro k; exact (f3Sum_mul_right _ _).symm
    have h2 : f3Sum (fun j => f3Mul (f i j) (f3Sum (fun k => f3Mul (g j k) (h k l)))) =
        f3Sum (fun j => f3Sum (fun k => f3Mul (f i j) (f3Mul (g j k) (h k l)))) := by
      apply f3Sum_congr; intro j; exact (f3Sum_mul_left _ _).symm
    rw [h1, h2, f3Sum_comm]
    apply f3Sum_congr; intro j
    apply f3Sum_congr; intro k
    exact f3Mul_assoc _ _ _
  tensor_id L1 L2 := by
    funext i j
    dsimp only [matF3Tensor, matF3Id]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl, if_pos rfl, f3Mul_one]
    · have hne : ¬ ((splitListDim L1 L2 i).1 = (splitListDim L1 L2 j).1 ∧
          (splitListDim L1 L2 i).2 = (splitListDim L1 L2 j).2) := by
        rintro ⟨h1, h2⟩
        apply hij
        rw [← joinListDim_splitListDim L1 L2 i, ← joinListDim_splitListDim L1 L2 j, h1, h2]
      rw [if_neg hij]
      by_cases h1 : (splitListDim L1 L2 i).1 = (splitListDim L1 L2 j).1
      · have h2 : (splitListDim L1 L2 i).2 ≠ (splitListDim L1 L2 j).2 := fun h2 => hne ⟨h1, h2⟩
        rw [if_pos h1, if_neg h2, f3Mul_zero]
      · rw [if_neg h1, f3Zero_mul]
  tensor_comp f1 g1 f2 g2 := by
    funext i k
    dsimp only [matF3Comp, matF3Tensor]
    rw [f3Sum_splitListDim]
    have h1 : f3Sum (fun j1 => f3Sum (fun j2 =>
        f3Mul (f3Mul (f1 (splitListDim _ _ i).1 (splitListDim _ _ (joinListDim _ _ j1 j2)).1)
          (f2 (splitListDim _ _ i).2 (splitListDim _ _ (joinListDim _ _ j1 j2)).2))
        (f3Mul (g1 (splitListDim _ _ (joinListDim _ _ j1 j2)).1 (splitListDim _ _ k).1)
          (g2 (splitListDim _ _ (joinListDim _ _ j1 j2)).2 (splitListDim _ _ k).2)))) =
      f3Sum (fun j1 => f3Mul (f3Mul (f1 (splitListDim _ _ i).1 j1) (g1 j1 (splitListDim _ _ k).1))
        (f3Sum (fun j2 => f3Mul (f2 (splitListDim _ _ i).2 j2) (g2 j2 (splitListDim _ _ k).2)))) := by
      apply f3Sum_congr; intro j1
      rw [← f3Sum_mul_left]
      apply f3Sum_congr; intro j2
      rw [splitListDim_joinListDim]
      dsimp only
      rw [f3Mul_assoc, f3Mul_assoc]
      congr 1
      rw [← f3Mul_assoc, f3Mul_comm (f2 _ _), f3Mul_assoc]
    rw [h1, f3Sum_mul_right]
  tensor_assoc f g h := by
    funext i j
    have hi := splitListDim_assoc _ _ _ i
    have hj := splitListDim_assoc _ _ _ j
    rw [mat_cast_apply_LM (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (matF3Tensor (matF3Tensor f g) h) i j]
    dsimp only [matF3Tensor]
    rcases hi with ⟨hi1, hi2, hi3⟩
    rcases hj with ⟨hj1, hj2, hj3⟩
    rw [hi1, hi2, hi3, hj1, hj2, hj3, f3Mul_assoc]
  tensor_empty_left f := by
    funext i j
    dsimp only [matF3Tensor, matF3Id, splitListDim]
    simp only [ite_true, f3One_mul]
  tensor_empty_right f := by
    funext i j
    have hi := splitListDim_nil_right _ i
    have hj := splitListDim_nil_right _ j
    rw [mat_cast_apply_LM (List.append_nil _) (List.append_nil _)
      (matF3Tensor f (matF3Id [])) i j]
    dsimp only [matF3Tensor, matF3Id]
    rw [hi.1, hi.2, hj.1, hj.2]
    simp only [ite_true, f3Mul_one]

end Part3_MatF3

private def decForallFin : ∀ {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)],
    Decidable (∀ i : Fin n, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, P, inst =>
      match @decForallFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => inst ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        inst ⟨n, Nat.lt_succ_self n⟩ with
      | isTrue h1, isTrue h2 =>
          isTrue (fun i =>
            if h : i.val = n then by
              have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
              rw [hi]; exact h2
            else h1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) h⟩)
      | isFalse h1, _ => isFalse (fun h => h1 (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      | _, isFalse h2 => isFalse (fun h => h2 (h ⟨n, Nat.lt_succ_self n⟩))

private theorem forall_fin_2d {m n : Nat} (f g : Fin m → Fin n → Fin 3)
    (h : (@decForallFin m (fun i => ∀ j : Fin n, f i j = g i j)
      (fun i => @decForallFin n (fun j => f i j = g i j) (fun _ => inferInstance))).decide = true) :
    f = g := by
  funext i j
  exact (@of_decide_eq_true _
    (@decForallFin m (fun i => ∀ j : Fin n, f i j = g i j)
      (fun i => @decForallFin n (fun j => f i j = g i j) (fun _ => inferInstance))) h) i j

private theorem snake_left_kill_rad {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (F : FrobeniusObj C [A, B]) (v : C.Hom [] [A, B]) (z : C.Hom [A, B] [])
    (hrad : C.comp (C.tensor v (C.id [A, B]) : C.Hom [A, B] [A, B, A, B])
      (C.comp F.mon.mul F.comon.counit : C.Hom [A, B, A, B] []) = z) :
    v = C.comp (C.comp F.mon.unit F.comon.comul : C.Hom [] [A, B, A, B])
      (C.tensor z (C.id [A, B]) : C.Hom [A, B, A, B] [A, B]) := by
  have hsnake := frob_snake_left_2 C F
  have h1 := congrArg (C.comp v) hsnake
  rw [C.comp_id] at h1
  rw [← h1, ← C.comp_assoc]
  have h2 : C.comp v (C.tensor (C.id [A, B]) (C.comp F.mon.unit F.comon.comul) :
        C.Hom [A, B] [A, B, A, B, A, B]) =
      C.comp (C.comp F.mon.unit F.comon.comul : C.Hom [] [A, B, A, B])
        (C.tensor v (C.id [A, B, A, B]) : C.Hom [A, B, A, B] [A, B, A, B, A, B]) := by
    have ha : v = C.tensor v (C.id []) := (C.tensor_empty_right v).symm
    have hl : C.comp (C.tensor v (C.id []) : C.Hom [] [A, B])
        (C.tensor (C.id [A, B]) (C.comp F.mon.unit F.comon.comul) : C.Hom [A, B] [A, B, A, B, A, B]) =
        C.tensor v (C.comp F.mon.unit F.comon.comul) := by
      rw [C.tensor_comp, C.comp_id, C.id_comp]
    have hr : C.comp (C.tensor (C.id []) (C.comp F.mon.unit F.comon.comul) : C.Hom [] [A, B, A, B])
        (C.tensor v (C.id [A, B, A, B]) : C.Hom [A, B, A, B] [A, B, A, B, A, B]) =
        C.tensor v (C.comp F.mon.unit F.comon.comul) :=
      interchange_rl C v (C.comp F.mon.unit F.comon.comul)
    rw [C.tensor_empty_left] at hr
    have hl' := hl
    rw [← ha] at hl'
    exact hl'.trans hr.symm
  rw [h2, C.comp_assoc]
  have h3 : C.comp (C.tensor v (C.id [A, B, A, B]) : C.Hom [A, B, A, B] [A, B, A, B, A, B])
      (C.tensor (C.comp F.mon.mul F.comon.counit) (C.id [A, B]) : C.Hom [A, B, A, B, A, B] [A, B]) =
      C.tensor z (C.id [A, B]) := by
    have ha : C.tensor v (C.id [A, B, A, B]) =
        C.tensor (C.tensor v (C.id [A, B])) (C.id [A, B]) := by
      rw [id_quad_mid C A B A B]
      exact (C.tensor_assoc v (C.id [A, B]) (C.id [A, B])).symm
    rw [ha, C.tensor_comp, C.id_comp, hrad]
  rw [h3]

section Part3_4_Witnesses

/-!
### Witness 3: `A = F₃[x]/(x²)` and `B = F₃[Z/2]` with modular character `χ(g) = -1`
Indices on `[2]`: `0 ↦ 1`, `1 ↦ x` (for `A`), and `0 ↦ 1`, `1 ↦ g` (for `B`).
On `[2, 2]`: `(a, b) ↦ 2 * a + b`, so `0 = (0,0), 1 = (0,1), 2 = (1,0), 3 = (1,1)`.
-/

/-- Dual numbers `A = F₃[x]/(x²)` as a commutative Frobenius algebra on `[2]`. -/
private def mulDual : matF3Cat.Hom [2, 2] [2]
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩ -- 1 * 1 = 1
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩ -- 1 * x = x
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩ -- x * 1 = x
  | _, _ => ⟨0, by decide⟩

private def unitDual : matF3Cat.Hom [] [2]
  | _, ⟨0, _⟩ => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def comulDual : matF3Cat.Hom [2] [2, 2]
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩ -- Δ(1) = 1⊗x + x⊗1
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨1, by decide⟩ -- Δ(x) = x⊗x
  | _, _ => ⟨0, by decide⟩

private def counitDual : matF3Cat.Hom [2] []
  | ⟨1, _⟩, _ => ⟨1, by decide⟩ -- ε(x) = 1, ε(1) = 0
  | _, _ => ⟨0, by decide⟩

private def frobDual : FrobeniusObj matF3Cat [2] where
  mon :=
    { mul := mulDual
      unit := unitDual
      mul_assoc := by exact forall_fin_2d _ _ rfl
      unit_mul := by exact forall_fin_2d _ _ rfl
      mul_unit := by exact forall_fin_2d _ _ rfl }
  comon :=
    { comul := comulDual
      counit := counitDual
      comul_assoc := by exact forall_fin_2d _ _ rfl
      counit_comul := by exact forall_fin_2d _ _ rfl
      comul_counit := by exact forall_fin_2d _ _ rfl }
  frob_left := by exact forall_fin_2d _ _ rfl
  frob_right := by exact forall_fin_2d _ _ rfl

/-- Group algebra `B = F₃[Z/2]` as a commutative Frobenius algebra on `[2]`. -/
private def mulZ2 : matF3Cat.Hom [2, 2] [2]
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩ -- 1 * 1 = 1
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩ -- 1 * g = g
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩ -- g * 1 = g
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩ -- g * g = 1
  | _, _ => ⟨0, by decide⟩

private def unitZ2 : matF3Cat.Hom [] [2]
  | _, ⟨0, _⟩ => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def comulZ2 : matF3Cat.Hom [2] [2, 2]
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩ -- Δ(1) = 1⊗1 + g⊗g
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩ -- Δ(g) = 1⊗g + g⊗1
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def counitZ2 : matF3Cat.Hom [2] []
  | ⟨0, _⟩, _ => ⟨1, by decide⟩ -- ε(1) = 1, ε(g) = 0
  | _, _ => ⟨0, by decide⟩

private def frobZ2 : FrobeniusObj matF3Cat [2] where
  mon :=
    { mul := mulZ2
      unit := unitZ2
      mul_assoc := by exact forall_fin_2d _ _ rfl
      unit_mul := by exact forall_fin_2d _ _ rfl
      mul_unit := by exact forall_fin_2d _ _ rfl }
  comon :=
    { comul := comulZ2
      counit := counitZ2
      comul_assoc := by exact forall_fin_2d _ _ rfl
      counit_comul := by exact forall_fin_2d _ _ rfl
      comul_counit := by exact forall_fin_2d _ _ rfl }
  frob_left := by exact forall_fin_2d _ _ rfl
  frob_right := by exact forall_fin_2d _ _ rfl

/-- Algebra distributive law `ψ : B ⊗ A → A ⊗ B` for `g ▷ 1 = 1, g ▷ x = 2x = -x`.
Inputs `(b, a)`: `0=(1,1)↦(1,1)=0`, `1=(1,x)↦(x,1)=2`, `2=(g,1)↦(1,g)=1`, `3=(g,x)↦2(x,g)=3`. -/
private def psiTwisted : matF3Cat.Hom [2, 2] [2, 2]
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

/-- Coalgebra distributive law `φ = ψ^∨ : A ⊗ B → B ⊗ A` (with modular character `χ(g) = 2`):
Inputs `(a, b)`: `0=(1,1)↦(1,1)=0`, `1=(1,g)↦2(g,1)=2`, `2=(x,1)↦(1,x)=1`, `3=(x,g)↦(g,x)=3`. -/
private def phiTwisted : matF3Cat.Hom [2, 2] [2, 2]
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def algDistTwisted : AlgDistLaw matF3Cat frobDual.mon frobZ2.mon where
  ψ := psiTwisted
  unit_left := by exact forall_fin_2d _ _ rfl
  unit_right := by exact forall_fin_2d _ _ rfl
  mul_right := by exact forall_fin_2d _ _ rfl
  mul_left := by exact forall_fin_2d _ _ rfl

private def coalgDistTwisted : CoalgDistLaw matF3Cat frobDual.comon frobZ2.comon where
  φ := phiTwisted
  counit_left := by exact forall_fin_2d _ _ rfl
  counit_right := by exact forall_fin_2d _ _ rfl
  comul_left := by exact forall_fin_2d _ _ rfl
  comul_right := by exact forall_fin_2d _ _ rfl

private theorem part3_witness :
    ∃ (FA : FrobeniusObj matF3Cat [2]) (FB : FrobeniusObj matF3Cat [2])
      (Dψ : AlgDistLaw matF3Cat FA.mon FB.mon) (Dφ : CoalgDistLaw matF3Cat FA.comon FB.comon)
      (F : FrobeniusObj matF3Cat [2, 2]),
      F.mon.mul = smashMul matF3Cat FA.mon FB.mon Dψ.ψ ∧
      F.mon.unit = smashUnit matF3Cat FA.mon FB.mon ∧
      F.comon.comul = smashComul matF3Cat FA.comon FB.comon Dφ.φ ∧
      F.comon.counit = smashCounit matF3Cat FA.comon FB.comon ∧
      Dφ.φ = frobMate matF3Cat FA Dψ.ψ ∧
      matF3Cat.comp Dψ.ψ Dφ.φ ≠ matF3Cat.id [2, 2] ∧
      IsCommMatF3 FA.mon.mul ∧
      IsCommMatF3 FB.mon.mul ∧
      ¬ IsComm2WireMatF3 F.mon.mul := by
  have hLFB : LeftFrobBeck matF3Cat frobDual frobZ2 algDistTwisted.ψ coalgDistTwisted.φ := by
    exact forall_fin_2d _ _ rfl
  have hRFB : RightFrobBeck matF3Cat frobDual frobZ2 algDistTwisted.ψ coalgDistTwisted.φ := by
    exact forall_fin_2d _ _ rfl
  rcases (part2a_iff matF3Cat 2 2 frobDual frobZ2 algDistTwisted coalgDistTwisted).2 ⟨hLFB, hRFB⟩ with
    ⟨F, hmul, hunit, hcomul, hcounit⟩
  refine ⟨frobDual, frobZ2, algDistTwisted, coalgDistTwisted, F,
    hmul, hunit, hcomul, hcounit, ?_, ?_, ?_, ?_, ?_⟩
  · exact forall_fin_2d _ _ rfl
  · intro h
    have h22 := congrFun (congrFun h ⟨2, by decide⟩) ⟨2, by decide⟩
    have hne : matF3Comp psiTwisted phiTwisted ⟨2, by decide⟩ ⟨2, by decide⟩ ≠
        matF3Id [2, 2] ⟨2, by decide⟩ ⟨2, by decide⟩ := by decide
    exact hne h22
  · exact forall_fin_2d _ _ rfl
  · exact forall_fin_2d _ _ rfl
  · intro hcomm
    rw [hmul] at hcomm
    have hval := congrFun (congrFun hcomm ⟨6, by decide⟩) ⟨3, by decide⟩
    have hne : matF3Comp
        (fun i j =>
          let pi := splitListDim [2, 2] [2, 2] i
          let pj := splitListDim [2, 2] [2, 2] j
          if pi.1 = pj.2 ∧ pi.2 = pj.1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        (smashMul matF3Cat frobDual.mon frobZ2.mon psiTwisted) ⟨6, by decide⟩ ⟨3, by decide⟩ ≠
        smashMul matF3Cat frobDual.mon frobZ2.mon psiTwisted ⟨6, by decide⟩ ⟨3, by decide⟩ := by
      decide
    exact hne hval

/-!
### Witness 4: Obstruction — `A = F₃[x]/(x²)`, `B = F₃[y]/(y²)`, `ψ(y ⊗ x) = 0`
-/

/-- Non-invertible algebra distributive law `ψ : B ⊗ A → A ⊗ B` with `ψ(y ⊗ x) = 0`. -/
private def psiDegenerate : matF3Cat.Hom [2, 2] [2, 2]
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩ -- (1,1) ↦ (1,1)
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩ -- (1,x) ↦ (x,1)
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩ -- (y,1) ↦ (1,y)
  | _, _ => ⟨0, by decide⟩           -- (y,x) ↦ 0

private def algDistDegenerate : AlgDistLaw matF3Cat frobDual.mon frobDual.mon where
  ψ := psiDegenerate
  unit_left := by exact forall_fin_2d _ _ rfl
  unit_right := by exact forall_fin_2d _ _ rfl
  mul_right := by exact forall_fin_2d _ _ rfl
  mul_left := by exact forall_fin_2d _ _ rfl

private theorem part4_witness :
    ∃ (FA : FrobeniusObj matF3Cat [2]) (FB : FrobeniusObj matF3Cat [2])
      (Dψ : AlgDistLaw matF3Cat FA.mon FB.mon) (Mψ : MonoidObj matF3Cat [2, 2]),
      Mψ.mul = smashMul matF3Cat FA.mon FB.mon Dψ.ψ ∧
      Mψ.unit = smashUnit matF3Cat FA.mon FB.mon ∧
      IsCommMatF3 FA.mon.mul ∧
      IsCommMatF3 FB.mon.mul ∧
      (∀ F : FrobeniusObj matF3Cat [2, 2], F.mon ≠ Mψ) := by
  let Mψ : MonoidObj matF3Cat [2, 2] := smashMonoid matF3Cat frobDual.mon frobDual.mon algDistDegenerate
  refine ⟨frobDual, frobDual, algDistDegenerate, Mψ, rfl, rfl,
    by exact forall_fin_2d _ _ rfl,
    by exact forall_fin_2d _ _ rfl, ?_⟩
  intro F hFmon
  -- Extract the Frobenius pairing β = μ ; ε and copairing γ = η ; Δ
  let ε : Fin 4 → Fin 3 := fun i => F.comon.counit i ⟨0, by decide⟩
  let c0 : Fin 3 := ε ⟨1, by decide⟩
  let c1 : Fin 3 := ε ⟨3, by decide⟩
  -- Construct a nonzero vector v : Hom [] [2, 2] in the left radical of β = Mψ.mul ; ε
  let v0 : Fin 4 → Fin 3 :=
    if c1 = ⟨0, by decide⟩ then
      fun j => if j = ⟨3, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
    else
      fun j =>
        if j = ⟨1, by decide⟩ then c1
        else if j = ⟨3, by decide⟩ then ⟨(3 - c0.val) % 3, Nat.mod_lt _ (by decide)⟩
        else ⟨0, by decide⟩
  let v : matF3Cat.Hom [] [2, 2] := fun _ j => v0 j
  -- Key property 1: (v ⊗ id [2, 2]) ; β = 0 (zero morphism Hom [2, 2] [])
  have hrad : matF3Cat.comp (matF3Cat.tensor v (matF3Cat.id [2, 2]) :
        matF3Cat.Hom [2, 2] [2, 2, 2, 2])
      (matF3Cat.comp F.mon.mul F.comon.counit : matF3Cat.Hom [2, 2, 2, 2] []) =
      fun _ _ => ⟨0, by decide⟩ := by
    rw [hFmon]
    -- Show every entry vanishes by finite case split on c0, c1, and ε(0), ε(2)
    have hmul_row1 : ∀ (j k : Fin 4),
        Mψ.mul (joinListDim [2, 2] [2, 2] ⟨1, by decide⟩ j) k =
          if j = ⟨0, by decide⟩ ∧ k = ⟨1, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
      have h := forall_fin_2d (m := 4) (n := 4)
        (fun j k => Mψ.mul (joinListDim [2, 2] [2, 2] ⟨1, by decide⟩ j) k)
        (fun j k => if j = ⟨0, by decide⟩ ∧ k = ⟨1, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩) rfl
      intro j k; exact congrFun (congrFun h j) k
    have hmul_row3 : ∀ (j k : Fin 4),
        Mψ.mul (joinListDim [2, 2] [2, 2] ⟨3, by decide⟩ j) k =
          if j = ⟨0, by decide⟩ ∧ k = ⟨3, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
      have h := forall_fin_2d (m := 4) (n := 4)
        (fun j k => Mψ.mul (joinListDim [2, 2] [2, 2] ⟨3, by decide⟩ j) k)
        (fun j k => if j = ⟨0, by decide⟩ ∧ k = ⟨3, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩) rfl
      intro j k; exact congrFun (congrFun h j) k
    funext j0 z
    have hz : z = ⟨0, by decide⟩ := Fin.ext (by have hzlt : z.val < 1 := z.isLt; change z.val = 0; omega)
    subst hz
    let j : Fin (listDim [2, 2]) := j0
    have hstep0 : matF3Comp (matF3Tensor v (matF3Id [2, 2])) (matF3Comp Mψ.mul F.comon.counit) j ⟨0, by decide⟩ =
        f3Sum (fun i1 : Fin (listDim [2, 2]) =>
          f3Sum (fun j2 : Fin (listDim [2, 2]) =>
            f3Mul
              (f3Mul (v ⟨0, by decide⟩ (splitListDim [2, 2] [2, 2] (joinListDim [2, 2] [2, 2] i1 j2)).1)
                (if j = (splitListDim [2, 2] [2, 2] (joinListDim [2, 2] [2, 2] i1 j2)).2
                  then ⟨1, by decide⟩ else ⟨0, by decide⟩))
              (f3Sum (fun k : Fin (listDim [2, 2]) => f3Mul (Mψ.mul (joinListDim [2, 2] [2, 2] i1 j2) k) (ε k))))) := by
      dsimp only [matF3Comp, matF3Tensor, matF3Id, ε]
      rw [f3Sum_splitListDim [2, 2] [2, 2]]
      rfl
    change matF3Comp (matF3Tensor v (matF3Id [2, 2])) (matF3Comp Mψ.mul F.comon.counit) j ⟨0, by decide⟩ = ⟨0, by decide⟩
    rw [hstep0]
    have hinner : ∀ i1 : Fin (listDim [2, 2]),
        f3Sum (fun j2 : Fin (listDim [2, 2]) =>
          f3Mul
            (f3Mul (v ⟨0, by decide⟩ (splitListDim [2, 2] [2, 2] (joinListDim [2, 2] [2, 2] i1 j2)).1)
              (if j = (splitListDim [2, 2] [2, 2] (joinListDim [2, 2] [2, 2] i1 j2)).2
                then ⟨1, by decide⟩ else ⟨0, by decide⟩))
            (f3Sum (fun k : Fin (listDim [2, 2]) => f3Mul (Mψ.mul (joinListDim [2, 2] [2, 2] i1 j2) k) (ε k)))) =
        f3Mul (v ⟨0, by decide⟩ i1)
          (f3Sum (fun k : Fin (listDim [2, 2]) => f3Mul (Mψ.mul (joinListDim [2, 2] [2, 2] i1 j) k) (ε k))) := by
      intro i1
      have hsub : ∀ j2 : Fin (listDim [2, 2]),
          f3Mul
            (f3Mul (v ⟨0, by decide⟩ (splitListDim [2, 2] [2, 2] (joinListDim [2, 2] [2, 2] i1 j2)).1)
              (if j = (splitListDim [2, 2] [2, 2] (joinListDim [2, 2] [2, 2] i1 j2)).2
                then ⟨1, by decide⟩ else ⟨0, by decide⟩))
            (f3Sum (fun k : Fin (listDim [2, 2]) => f3Mul (Mψ.mul (joinListDim [2, 2] [2, 2] i1 j2) k) (ε k))) =
          f3Mul (if j = j2 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
            (f3Mul (v ⟨0, by decide⟩ i1)
              (f3Sum (fun k : Fin (listDim [2, 2]) => f3Mul (Mψ.mul (joinListDim [2, 2] [2, 2] i1 j2) k) (ε k)))) := by
        intro j2
        rw [splitListDim_joinListDim]
        dsimp only
        rw [f3Mul_comm (v ⟨0, by decide⟩ i1), f3Mul_assoc]
      rw [f3Sum_congr hsub]
      exact f3Sum_delta_left j _
    rw [f3Sum_congr hinner]
    let j4 : Fin 4 := j
    let mulRow : Fin 4 → Fin 3 := fun i1 =>
      f3Sum (fun k : Fin 4 => f3Mul (Mψ.mul (joinListDim [2, 2] [2, 2] i1 j4) k) (ε k))
    have hs1 : mulRow ⟨1, by decide⟩ =
        if j4 = ⟨0, by decide⟩ then c0 else ⟨0, by decide⟩ := by
      dsimp only [mulRow]
      have hcongr : ∀ k : Fin 4,
          f3Mul (Mψ.mul (joinListDim [2, 2] [2, 2] ⟨1, by decide⟩ j4) k) (ε k) =
          if j4 = ⟨0, by decide⟩ then
            f3Mul (if (⟨1, by decide⟩ : Fin 4) = k then ⟨1, by decide⟩ else ⟨0, by decide⟩) (ε k)
          else ⟨0, by decide⟩ := by
        intro k
        rw [hmul_row1 j4 k]
        by_cases hj0 : j4 = ⟨0, by decide⟩
        · rw [if_pos hj0]
          by_cases hk : (⟨1, by decide⟩ : Fin 4) = k
          · rw [if_pos hk, if_pos ⟨hj0, hk.symm⟩]
          · have hk' : ¬(j4 = ⟨0, by decide⟩ ∧ k = ⟨1, by decide⟩) := fun h => hk h.2.symm
            rw [if_neg hk, if_neg hk']
        · have hj0' : ¬(j4 = ⟨0, by decide⟩ ∧ k = ⟨1, by decide⟩) := fun h => hj0 h.1
          rw [if_neg hj0, if_neg hj0', f3Zero_mul]
      refine (f3Sum_congr hcongr).trans ?_
      by_cases hj0 : j4 = ⟨0, by decide⟩
      · simp only [hj0, ite_true]
        exact f3Sum_delta_left ⟨1, by decide⟩ ε
      · simp only [hj0, ite_false]
        exact f3Sum_zero 4
    have hs3 : mulRow ⟨3, by decide⟩ =
        if j4 = ⟨0, by decide⟩ then c1 else ⟨0, by decide⟩ := by
      dsimp only [mulRow]
      have hcongr : ∀ k : Fin 4,
          f3Mul (Mψ.mul (joinListDim [2, 2] [2, 2] ⟨3, by decide⟩ j4) k) (ε k) =
          if j4 = ⟨0, by decide⟩ then
            f3Mul (if (⟨3, by decide⟩ : Fin 4) = k then ⟨1, by decide⟩ else ⟨0, by decide⟩) (ε k)
          else ⟨0, by decide⟩ := by
        intro k
        rw [hmul_row3 j4 k]
        by_cases hj0 : j4 = ⟨0, by decide⟩
        · rw [if_pos hj0]
          by_cases hk : (⟨3, by decide⟩ : Fin 4) = k
          · rw [if_pos hk, if_pos ⟨hj0, hk.symm⟩]
          · have hk' : ¬(j4 = ⟨0, by decide⟩ ∧ k = ⟨3, by decide⟩) := fun h => hk h.2.symm
            rw [if_neg hk, if_neg hk']
        · have hj0' : ¬(j4 = ⟨0, by decide⟩ ∧ k = ⟨3, by decide⟩) := fun h => hj0 h.1
          rw [if_neg hj0, if_neg hj0', f3Zero_mul]
      refine (f3Sum_congr hcongr).trans ?_
      by_cases hj0 : j4 = ⟨0, by decide⟩
      · simp only [hj0, ite_true]
        exact f3Sum_delta_left ⟨3, by decide⟩ ε
      · simp only [hj0, ite_false]
        exact f3Sum_zero 4
    -- Expand 4-term outer sum over Fin 4
    have hsum4 : ∀ (f : Fin 4 → Fin 3),
        f3Sum f = f3Add (f3Add (f3Add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩)) (f ⟨3, by decide⟩) := by
      intro f
      dsimp only [f3Sum]
      rw [f3Zero_add]
    change f3Sum (fun i1 : Fin 4 => f3Mul (v0 i1) (mulRow i1)) = ⟨0, by decide⟩
    rw [hsum4]
    by_cases hc1 : c1 = ⟨0, by decide⟩
    · have hv0 : v0 ⟨0, by decide⟩ = ⟨0, by decide⟩ := by dsimp only [v0]; rw [if_pos hc1]; rfl
      have hv1 : v0 ⟨1, by decide⟩ = ⟨0, by decide⟩ := by dsimp only [v0]; rw [if_pos hc1]; rfl
      have hv2 : v0 ⟨2, by decide⟩ = ⟨0, by decide⟩ := by dsimp only [v0]; rw [if_pos hc1]; rfl
      have hv3 : v0 ⟨3, by decide⟩ = ⟨1, by decide⟩ := by dsimp only [v0]; rw [if_pos hc1]; rfl
      rw [hv0, hv1, hv2, hv3, hs3, hc1]
      simp only [f3Zero_mul, f3Add_zero, f3Zero_add, f3One_mul]
      split <;> rfl
    · have hv0 : v0 ⟨0, by decide⟩ = ⟨0, by decide⟩ := by dsimp only [v0]; rw [if_neg hc1]; rfl
      have hv1 : v0 ⟨1, by decide⟩ = c1 := by dsimp only [v0]; rw [if_neg hc1]; rfl
      have hv2 : v0 ⟨2, by decide⟩ = ⟨0, by decide⟩ := by dsimp only [v0]; rw [if_neg hc1]; rfl
      have hv3 : v0 ⟨3, by decide⟩ =
          ⟨(3 - c0.val) % 3, Nat.mod_lt _ (by decide)⟩ := by dsimp only [v0]; rw [if_neg hc1]; rfl
      rw [hv0, hv1, hv2, hv3, hs1, hs3]
      simp only [f3Zero_mul, f3Add_zero, f3Zero_add]
      by_cases hj0 : j4 = ⟨0, by decide⟩
      · simp only [hj0, ite_true]
        have h33 := forall_fin_2d (m := 3) (n := 3)
          (fun a b => f3Add (f3Mul b a) (f3Mul ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩ b))
          (fun _ _ => ⟨0, by decide⟩) rfl
        exact congrFun (congrFun h33 c0) c1
      · simp only [hj0, ite_false, f3Mul_zero, f3Add_zero]
  -- Key property 2: by the Frobenius snake equation, v = 0!
  have hv_eq_zero : v = fun _ _ => ⟨0, by decide⟩ := by
    rw [snake_left_kill_rad matF3Cat F v (fun _ _ => ⟨0, by decide⟩) hrad]
    funext i j
    dsimp only [matF3Cat, matF3Comp, matF3Tensor]
    rw [← f3Sum_zero 16]
    apply f3Sum_congr
    intro k
    rw [f3Sum_zero, f3Zero_mul, f3Mul_zero]
  -- Key property 3: v ≠ 0, contradiction!
  by_cases hc1 : c1 = ⟨0, by decide⟩
  · have h3 : v0 ⟨3, by decide⟩ = ⟨0, by decide⟩ :=
      congrFun (congrFun hv_eq_zero ⟨0, by decide⟩) ⟨3, by decide⟩
    dsimp only [v0] at h3
    rw [if_pos hc1] at h3
    cases h3
  · have h1 : v0 ⟨1, by decide⟩ = ⟨0, by decide⟩ :=
      congrFun (congrFun hv_eq_zero ⟨0, by decide⟩) ⟨1, by decide⟩
    dsimp only [v0] at h1
    rw [if_neg hc1] at h1
    exact hc1 h1

end Part3_4_Witnesses

end OMA.P_mo_251088

theorem OMA.solution : type_of% @OMA.S_mo_251088.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Obj C A B MA MB Dψ
    exact ⟨OMA.P_mo_251088.smashMonoid C MA MB Dψ, rfl, rfl⟩
  · intro Obj C A B CA CB Dφ
    exact ⟨OMA.P_mo_251088.smashComonoid C CA CB Dφ, rfl, rfl⟩
  · intro Obj C A B FA FB Dψ Dφ
    exact OMA.P_mo_251088.part2a_iff C A B FA FB Dψ Dφ
  · intro Obj C A B FA FB Dψ Dφ hLFB hφ
    exact OMA.P_mo_251088.part2b_mate_unique C A B FA FB Dψ Dφ hLFB hφ
  · refine ⟨OMA.P_mo_251088.matF3Cat, fun _ _ => Equiv.refl _,
      fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      OMA.P_mo_251088.part3_witness, OMA.P_mo_251088.part4_witness⟩
