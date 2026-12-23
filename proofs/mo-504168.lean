import OMAStatements.S_mo_504168

namespace OMA.P_mo_504168

open OMA.S_mo_504168

/-! ### Part 1: Forgetful-Commuting Functors `C^A → C^B` Biject with Monad Morphisms `B → A` -/

private theorem monadHom_ext {C : SmallCat} {B A : MonadOn C} {φ ψ : MonadHom B A}
    (h : ∀ X, φ.app X = ψ.app X) : φ = ψ := by
  cases φ; cases ψ; congr; funext X; exact h X

private theorem fcf_ext {C : SmallCat} {A B : MonadOn C}
    {F G : ForgetfulCommutingFunctor A B} (h : ∀ X, F.onAct X = G.onAct X) : F = G := by
  cases F; cases G; congr; funext X; exact h X

private def freeAlg {C : SmallCat} (A : MonadOn C) (X : C.Obj) : EMAlg A where
  carrier := A.obj X
  act := A.mu X
  unit := A.mu_eta_left X
  assoc := A.mu_assoc X

private def monadHomEquivFCF {C : SmallCat} (A B : MonadOn C) :
    MonadHom B A ≃ ForgetfulCommutingFunctor A B where
  toFun φ :=
    { onAct := fun X => (restrictAlg φ X).act
      onUnit := fun X => (restrictAlg φ X).unit
      onAssoc := fun X => (restrictAlg φ X).assoc
      onHom := fun {X Y} f => by
        dsimp [restrictAlg]
        rw [C.assoc, f.comm, ← C.assoc, φ.nat, C.assoc] }
  invFun F :=
    let beta (X : C.Obj) : C.Hom (B.obj (A.obj X)) (A.obj X) := F.onAct (freeAlg A X)
    have hrec : ∀ X : EMAlg A,
        C.comp X.act (C.comp (beta X.carrier) (B.map (A.eta X.carrier))) = F.onAct X := fun X => by
      let αHom : AlgHom (freeAlg A X.carrier) X := ⟨X.act, X.assoc⟩
      have h1 : C.comp X.act (beta X.carrier) = C.comp (F.onAct X) (B.map X.act) := F.onHom αHom
      rw [C.assoc, h1, ← C.assoc, ← B.map_comp, X.unit, B.map_id, C.comp_id]
    { app := fun X => C.comp (beta X) (B.map (A.eta X))
      nat := fun {X Y} f => by
        let afHom : AlgHom (freeAlg A X) (freeAlg A Y) := ⟨A.map f, A.mu_nat f⟩
        have h1 : C.comp (A.map f) (beta X) = C.comp (beta Y) (B.map (A.map f)) := F.onHom afHom
        rw [C.assoc, h1, ← C.assoc, ← B.map_comp, A.eta_nat, B.map_comp, C.assoc]
      map_eta := fun X => by
        have hu : C.comp (beta X) (B.eta (A.obj X)) = C.id (A.obj X) := F.onUnit (freeAlg A X)
        rw [← C.assoc, B.eta_nat, C.assoc, hu, C.id_comp]
      map_mu := fun X => by
        have hbeta : C.comp (A.mu X) (C.comp (beta (A.obj X)) (B.map (A.eta (A.obj X)))) =
            beta X := hrec (freeAlg A X)
        have ha : C.comp (beta X) (B.mu (A.obj X)) = C.comp (beta X) (B.map (beta X)) :=
          F.onAssoc (freeAlg A X)
        calc C.comp (C.comp (beta X) (B.map (A.eta X))) (B.mu X)
            = C.comp (beta X) (C.comp (B.map (A.eta X)) (B.mu X)) := (C.assoc _ _ _).symm
          _ = C.comp (beta X) (C.comp (B.mu (A.obj X)) (B.map (B.map (A.eta X)))) := by
                rw [B.mu_nat]
          _ = C.comp (C.comp (beta X) (B.mu (A.obj X))) (B.map (B.map (A.eta X))) :=
                C.assoc _ _ _
          _ = C.comp (C.comp (beta X) (B.map (beta X))) (B.map (B.map (A.eta X))) := by rw [ha]
          _ = C.comp (beta X) (B.map (C.comp (beta X) (B.map (A.eta X)))) := by
                rw [← C.assoc, ← B.map_comp]
          _ = C.comp (A.mu X) (C.comp (C.comp (beta (A.obj X)) (B.map (A.eta (A.obj X))))
                (B.map (C.comp (beta X) (B.map (A.eta X))))) := by
                exact (congrArg (fun u => C.comp u _) hbeta.symm).trans (C.assoc _ _ _).symm }
  left_inv φ := monadHom_ext fun X => by
    dsimp [restrictAlg, freeAlg]
    rw [← C.assoc, ← φ.nat, C.assoc, A.mu_eta_right, C.id_comp]
  right_inv F := fcf_ext fun X => by
    dsimp [restrictAlg]
    let beta (Z : C.Obj) : C.Hom (B.obj (A.obj Z)) (A.obj Z) := F.onAct (freeAlg A Z)
    let αHom : AlgHom (freeAlg A X.carrier) X := ⟨X.act, X.assoc⟩
    have h1 : C.comp X.act (beta X.carrier) = C.comp (F.onAct X) (B.map X.act) := F.onHom αHom
    change C.comp X.act (C.comp (beta X.carrier) (B.map (A.eta X.carrier))) = F.onAct X
    rw [C.assoc, h1, ← C.assoc, ← B.map_comp, X.unit, B.map_id, C.comp_id]

/-! ### Part 2: Extension of Scalars via Reflexive Coequalizers (Linton's Construction) -/

private theorem algHom_ext {C : SmallCat} {T : MonadOn C} {X Y : EMAlg T} {f g : AlgHom X Y}
    (h : f.val = g.val) : f = g := by
  cases f; cases g; dsimp at h; subst h; rfl

private theorem coeq_epi {C : SmallCat} {A B Q Z : C.Obj} {f g : C.Hom A B} {q : C.Hom B Q}
    (hq : IsCoequalizer f g q) {u₁ u₂ : C.Hom Q Z} (h : C.comp u₁ q = C.comp u₂ q) : u₁ = u₂ := by
  have hcomm : C.comp (C.comp u₂ q) f = C.comp (C.comp u₂ q) g := by
    rw [← C.assoc, hq.comm, C.assoc]
  obtain ⟨u, _, hu_uniq⟩ := hq.univ (C.comp u₂ q) hcomm
  exact (hu_uniq u₁ h).trans (hu_uniq u₂ rfl).symm

private theorem extension_of_scalars {C : SmallCat} {B A : MonadOn C} (φ : MonadHom B A)
    (Y : EMAlg B) (Q : C.Obj) (q : C.Hom (A.obj Y.carrier) Q)
    (hq : IsCoequalizer (A.map Y.act) (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))) q)
    (hAq : IsCoequalizer (A.map (A.map Y.act))
      (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier)))) (A.map q))
    (hAAq : IsCoequalizer (A.map (A.map (A.map Y.act)))
      (A.map (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))))) (A.map (A.map q))) :
    ∃ QA : EMAlg A, QA.carrier = Q ∧
      ∀ X : EMAlg A, Nonempty (AlgHom QA X ≃ AlgHom Y (restrictAlg φ X)) := by
  have hact_eq : C.comp (C.comp q (A.mu Y.carrier)) (A.map (A.map Y.act)) =
      C.comp (C.comp q (A.mu Y.carrier))
        (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier)))) := by
    calc C.comp (C.comp q (A.mu Y.carrier)) (A.map (A.map Y.act))
        = C.comp q (C.comp (A.mu Y.carrier) (A.map (A.map Y.act))) := (C.assoc _ _ _).symm
      _ = C.comp q (C.comp (A.map Y.act) (A.mu (B.obj Y.carrier))) := by rw [← A.mu_nat]
      _ = C.comp (C.comp q (A.map Y.act)) (A.mu (B.obj Y.carrier)) := C.assoc _ _ _
      _ = C.comp (C.comp q (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))))
            (A.mu (B.obj Y.carrier)) := by rw [hq.comm]
      _ = C.comp q (C.comp (A.mu Y.carrier) (C.comp (A.map (φ.app Y.carrier)) (A.mu (B.obj Y.carrier)))) := by
            rw [← C.assoc, ← C.assoc]
      _ = C.comp q (C.comp (A.mu Y.carrier) (C.comp (A.mu (A.obj Y.carrier))
            (A.map (A.map (φ.app Y.carrier))))) := by rw [A.mu_nat]
      _ = C.comp q (C.comp (C.comp (A.mu Y.carrier) (A.mu (A.obj Y.carrier)))
            (A.map (A.map (φ.app Y.carrier)))) := by rw [C.assoc (A.mu Y.carrier)]
      _ = C.comp q (C.comp (C.comp (A.mu Y.carrier) (A.map (A.mu Y.carrier)))
            (A.map (A.map (φ.app Y.carrier)))) := by rw [A.mu_assoc]
      _ = C.comp (C.comp q (A.mu Y.carrier))
            (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier)))) := by
            rw [← C.assoc (A.mu Y.carrier), ← A.map_comp, C.assoc]
  obtain ⟨actQ, hactQ, _⟩ := hAq.univ (C.comp q (A.mu Y.carrier)) hact_eq
  have hunitQ : C.comp actQ (A.eta Q) = C.id Q := coeq_epi hq (by
    rw [← C.assoc, ← A.eta_nat, C.assoc, hactQ, ← C.assoc, A.mu_eta_left, C.comp_id, C.id_comp])
  have hassocQ : C.comp actQ (A.mu Q) = C.comp actQ (A.map actQ) := coeq_epi hAAq (by
    have hL : C.comp (C.comp actQ (A.mu Q)) (A.map (A.map q)) =
        C.comp q (C.comp (A.mu Y.carrier) (A.map (A.mu Y.carrier))) := by
      rw [← C.assoc, ← A.mu_nat, C.assoc, hactQ, ← C.assoc, A.mu_assoc]
    have hR : C.comp (C.comp actQ (A.map actQ)) (A.map (A.map q)) =
        C.comp q (C.comp (A.mu Y.carrier) (A.map (A.mu Y.carrier))) := by
      rw [← C.assoc, ← A.map_comp, hactQ, A.map_comp, C.assoc, hactQ, ← C.assoc]
    exact hL.trans hR.symm)
  let QA : EMAlg A := ⟨Q, actQ, hunitQ, hassocQ⟩
  refine ⟨QA, rfl, fun X => ?_⟩
  have hinv_ex : ∀ v : AlgHom Y (restrictAlg φ X),
      ∃! u : C.Hom Q X.carrier, C.comp u q = C.comp X.act (A.map v.val) := fun v => by
    let v0 : C.Hom Y.carrier X.carrier := v.val
    have hv0 : C.comp v0 Y.act = C.comp (C.comp X.act (φ.app X.carrier)) (B.map v0) := v.comm
    refine hq.univ (C.comp X.act (A.map v0)) ?_
    calc C.comp (C.comp X.act (A.map v0)) (A.map Y.act)
        = C.comp X.act (A.map (C.comp v0 Y.act)) := by rw [← C.assoc, ← A.map_comp]
      _ = C.comp X.act (A.map (C.comp (C.comp X.act (φ.app X.carrier)) (B.map v0))) := by rw [hv0]
      _ = C.comp X.act (A.map (C.comp X.act (C.comp (A.map v0) (φ.app Y.carrier)))) := by
            rw [← C.assoc, ← φ.nat]
      _ = C.comp (C.comp X.act (A.map X.act)) (C.comp (A.map (A.map v0)) (A.map (φ.app Y.carrier))) := by
            rw [A.map_comp, A.map_comp, C.assoc]
      _ = C.comp (C.comp X.act (A.mu X.carrier)) (C.comp (A.map (A.map v0)) (A.map (φ.app Y.carrier))) := by
            rw [← X.assoc]
      _ = C.comp (C.comp X.act (A.map v0)) (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))) := by
            rw [← C.assoc, C.assoc (A.mu X.carrier), ← A.mu_nat, ← C.assoc, C.assoc X.act]
  let invVal : AlgHom Y (restrictAlg φ X) → C.Hom Q X.carrier :=
    fun v => Classical.choose (hinv_ex v)
  have hinv_spec : ∀ v, C.comp (invVal v) q = C.comp X.act (A.map (v.val : C.Hom Y.carrier X.carrier)) :=
    fun v => (Classical.choose_spec (hinv_ex v)).1
  have hto_comm : ∀ u : AlgHom QA X,
      C.comp (C.comp u.val (C.comp q (A.eta Y.carrier))) Y.act =
        C.comp (restrictAlg φ X).act (B.map (C.comp u.val (C.comp q (A.eta Y.carrier)))) := fun u => by
    let u0 : C.Hom Q X.carrier := u.val
    have hu0 : C.comp u0 actQ = C.comp X.act (A.map u0) := u.comm
    have hL : C.comp (C.comp u0 (C.comp q (A.eta Y.carrier))) Y.act =
        C.comp u0 (C.comp q (φ.app Y.carrier)) := by
      rw [← C.assoc, ← C.assoc, ← A.eta_nat, C.assoc q, hq.comm, ← C.assoc,
        ← C.assoc (A.mu Y.carrier), A.eta_nat, C.assoc (A.mu Y.carrier), A.mu_eta_left, C.id_comp]
    have hR : C.comp (C.comp X.act (φ.app X.carrier)) (B.map (C.comp u0 (C.comp q (A.eta Y.carrier)))) =
        C.comp u0 (C.comp q (φ.app Y.carrier)) := by
      rw [← C.assoc, ← φ.nat, C.assoc, A.map_comp, A.map_comp, C.assoc X.act,
        ← hu0, ← C.assoc u0, C.assoc actQ, hactQ, ← C.assoc q, A.mu_eta_right,
        C.comp_id, ← C.assoc]
    exact hL.trans hR.symm
  refine ⟨{
    toFun := fun u => ⟨C.comp u.val (C.comp q (A.eta Y.carrier)), hto_comm u⟩
    invFun := fun v => ⟨invVal v, coeq_epi hAq (by
      let v0 : C.Hom Y.carrier X.carrier := v.val
      have hs : C.comp (invVal v) q = C.comp X.act (A.map v0) := hinv_spec v
      rw [← C.assoc, hactQ, C.assoc, hs, ← C.assoc, A.mu_nat, C.assoc,
        X.assoc, ← C.assoc, ← A.map_comp, ← hs, A.map_comp, C.assoc])⟩
    left_inv := fun u => algHom_ext (coeq_epi hq (by
      let u0 : C.Hom Q X.carrier := u.val
      have hu0 : C.comp u0 actQ = C.comp X.act (A.map u0) := u.comm
      change C.comp (invVal ⟨C.comp u0 (C.comp q (A.eta Y.carrier)), _⟩) q = C.comp u0 q
      rw [hinv_spec]
      change C.comp X.act (A.map (C.comp u0 (C.comp q (A.eta Y.carrier)))) = C.comp u0 q
      rw [A.map_comp, A.map_comp, C.assoc X.act, ← hu0,
        ← C.assoc u0, C.assoc actQ, hactQ, ← C.assoc q, A.mu_eta_right, C.comp_id]))
    right_inv := fun v => algHom_ext (by
      let v0 : C.Hom Y.carrier X.carrier := v.val
      have hs : C.comp (invVal v) q = C.comp X.act (A.map v0) := hinv_spec v
      change C.comp (invVal v) (C.comp q (A.eta Y.carrier)) = v0
      rw [C.assoc, hs, ← C.assoc, A.eta_nat, C.assoc, X.unit, C.id_comp]) }⟩

end OMA.P_mo_504168

open OMA.S_mo_504168 OMA.P_mo_504168 in
theorem OMA.solution : type_of% @OMA.S_mo_504168.main :=
  ⟨fun A B => ⟨monadHomEquivFCF A B⟩,
   fun φ Y Q q hq hAq hAAq => extension_of_scalars φ Y Q q hq hAq hAAq,
   fun ψ Y K e he hDe hDDe => extension_of_scalars ψ Y K e he hDe hDDe⟩
