import OMAStatements.S_mo_504168
import Mathlib

open OMA.S_mo_504168

namespace OMA.P_mo_504168

variable {C : SmallCat} {A B : MonadOn C}

abbrev free (A : MonadOn C) (X : C.Obj) : EMAlg A :=
  ⟨A.obj X, A.mu X, A.mu_eta_left X, A.mu_assoc X⟩

abbrev freeMap (A : MonadOn C) {X Y : C.Obj} (f : C.Hom X Y) :
    AlgHom (free A X) (free A Y) := ⟨A.map f, A.mu_nat f⟩

abbrev actionHom (X : EMAlg A) : AlgHom (free A X.carrier) X :=
  ⟨X.act, X.assoc⟩

def toFunctor (φ : MonadHom B A) : ForgetfulCommutingFunctor A B where
  onAct X := (restrictAlg φ X).act
  onUnit X := (restrictAlg φ X).unit
  onAssoc X := (restrictAlg φ X).assoc
  onHom f := by
    change C.comp f.val (C.comp _ _) = C.comp (C.comp _ _) _
    rw [C.assoc, f.comm, ← C.assoc, φ.nat, C.assoc]

def recover (F : ForgetfulCommutingFunctor A B) (X : C.Obj) :
    C.Hom (B.obj X) (A.obj X) :=
  C.comp (F.onAct (free A X)) (B.map (A.eta X))

lemma recovery (F : ForgetfulCommutingFunctor A B) (X : EMAlg A) :
    C.comp X.act (recover F X.carrier) = F.onAct X := by
  unfold recover
  rw [C.assoc, F.onHom (actionHom X)]
  change C.comp (C.comp (F.onAct X) (B.map X.act)) (B.map (A.eta X.carrier)) = _
  rw [← C.assoc, ← B.map_comp, X.unit, B.map_id, C.comp_id]

def fromFunctor (F : ForgetfulCommutingFunctor A B) : MonadHom B A where
  app := recover F
  nat := by
    intro X Y f
    unfold recover
    rw [C.assoc, F.onHom (freeMap A f)]
    change C.comp (C.comp (F.onAct (free A Y)) (B.map (A.map f))) (B.map (A.eta X)) = _
    simp only [← C.assoc, ← B.map_comp, A.eta_nat]
  map_eta X := by
    unfold recover
    rw [← C.assoc, B.eta_nat, C.assoc, F.onUnit, C.id_comp]
  map_mu X := by
    change C.comp (recover F X) (B.mu X) =
      C.comp (A.mu X) (C.comp (recover F (A.obj X)) (B.map (recover F X)))
    rw [C.assoc, show C.comp (A.mu X) (recover F (A.obj X)) = F.onAct (free A X) from
      recovery F (free A X)]
    unfold recover
    rw [← C.assoc, B.mu_nat, C.assoc, F.onAssoc, ← C.assoc, ← B.map_comp]

lemma monadEq {φ ψ : MonadHom B A} (h : φ.app = ψ.app) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

lemma functorEq {F G : ForgetfulCommutingFunctor A B} (h : F.onAct = G.onAct) : F = G := by
  cases F
  cases G
  cases h
  rfl

def equiv (A B : MonadOn C) : MonadHom B A ≃ ForgetfulCommutingFunctor A B where
  toFun := toFunctor
  invFun := fromFunctor
  left_inv φ := by
    apply monadEq
    funext X
    change C.comp (C.comp (A.mu X) (φ.app (A.obj X))) (B.map (A.eta X)) = _
    rw [← C.assoc, ← φ.nat, C.assoc, A.mu_eta_right, C.id_comp]
  right_inv F := by
    apply functorEq
    funext X
    exact recovery F X

lemma cancel {P R Q Z : C.Obj} {f g : C.Hom P R} {q : C.Hom R Q}
    (H : IsCoequalizer f g q) {u v : C.Hom Q Z}
    (h : C.comp u q = C.comp v q) : u = v := by
  obtain ⟨w, hw, hu⟩ := H.univ (C.comp v q) (by simp only [← C.assoc, H.comm])
  exact (hu u h).trans (hu v rfl).symm

lemma homEq {X Y : EMAlg A} {u v : AlgHom X Y} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  cases h
  rfl

lemma freeLift_eq (X : EMAlg A) {Z : C.Obj} (h : AlgHom (free A Z) X) :
    C.comp X.act (A.map (C.comp h.val (A.eta Z))) = h.val := by
  rw [A.map_comp, C.assoc, ← h.comm]
  change C.comp (C.comp h.val (A.mu Z)) (A.map (A.eta Z)) = _
  rw [← C.assoc, A.mu_eta_right, C.comp_id]

lemma extension (φ : MonadHom B A) (Y : EMAlg B)
    (Q : C.Obj) (q : C.Hom (A.obj Y.carrier) Q)
    (H : IsCoequalizer (A.map Y.act) (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))) q)
    (H1 : IsCoequalizer (A.map (A.map Y.act))
      (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier)))) (A.map q))
    (H2 : IsCoequalizer (A.map (A.map (A.map Y.act)))
      (A.map (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))))) (A.map (A.map q))) :
    ∃ QA : EMAlg A, QA.carrier = Q ∧
      ∀ X : EMAlg A, Nonempty (AlgHom QA X ≃ AlgHom Y (restrictAlg φ X)) := by
  classical
  have hh : C.comp (C.comp q (A.mu Y.carrier)) (A.map (A.map Y.act)) =
      C.comp (C.comp q (A.mu Y.carrier)) (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier)))) := by
    rw [← C.assoc, ← A.mu_nat, C.assoc, H.comm]
    simp only [← C.assoc, A.map_comp]
    rw [A.mu_nat, C.assoc (A.mu Y.carrier), A.mu_assoc, ← C.assoc (A.mu Y.carrier)]
  obtain ⟨a, ha, _⟩ := H1.univ _ hh
  have au : C.comp a (A.eta Q) = C.id Q := by
    apply cancel H
    rw [C.id_comp, ← C.assoc, ← A.eta_nat, C.assoc, ha, ← C.assoc, A.mu_eta_left, C.comp_id]
  have aa : C.comp a (A.mu Q) = C.comp a (A.map a) := by
    apply cancel H2
    rw [← C.assoc, ← A.mu_nat, C.assoc, ha, ← C.assoc, A.mu_assoc]
    rw [← C.assoc a (A.map a), ← A.map_comp, ha, A.map_comp, C.assoc a, ha]
    simp only [← C.assoc]
  let QA : EMAlg A := ⟨Q, a, au, aa⟩
  refine ⟨QA, rfl, fun X => ⟨?_⟩⟩
  let lift (k : C.Hom Y.carrier X.carrier) := C.comp X.act (A.map k)
  have lk (k : C.Hom Y.carrier X.carrier) :
      C.comp (lift k) (A.eta Y.carrier) = k := by
    unfold lift
    rw [← C.assoc, A.eta_nat, C.assoc, X.unit, C.id_comp]
  have lm (k : C.Hom Y.carrier X.carrier) :
      C.comp (lift k) (A.mu Y.carrier) = C.comp X.act (A.map (lift k)) := by
    unfold lift
    rw [← C.assoc, A.mu_nat, C.assoc, X.assoc, ← C.assoc, ← A.map_comp]
  let forward (u : AlgHom QA X) : AlgHom Y (restrictAlg φ X) := by
    let h := C.comp u.val q
    have hm : C.comp h (A.mu Y.carrier) = C.comp X.act (A.map h) := by
      unfold h
      rw [← C.assoc, ← ha, C.assoc, u.comm]
      change C.comp (C.comp X.act (A.map u.val)) (A.map q) = _
      rw [← C.assoc, ← A.map_comp]
    let k := C.comp h (A.eta Y.carrier)
    have hk : lift k = h := freeLift_eq X (⟨h, hm⟩ : AlgHom (free A Y.carrier) X)
    have he : C.comp h (A.map Y.act) =
        C.comp h (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))) := by
      unfold h
      simp only [← C.assoc, H.comm]
    have he' := congrArg (fun t => C.comp t (A.eta (B.obj Y.carrier))) he
    simp only [← C.assoc, A.eta_nat, C.assoc (A.mu Y.carrier), A.mu_eta_left, C.id_comp] at he'
    refine ⟨k, ?_⟩
    change C.comp k Y.act = C.comp (C.comp X.act (φ.app X.carrier)) (B.map k)
    rw [← C.assoc X.act, ← φ.nat, C.assoc X.act]
    change C.comp k Y.act = C.comp (lift k) (φ.app Y.carrier)
    rw [hk]
    rw [← C.assoc]
    exact he'
  have equalizes (v : AlgHom Y (restrictAlg φ X)) :
      C.comp (lift v.val) (A.map Y.act) =
        C.comp (lift v.val) (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))) := by
    rw [C.assoc]
    erw [lm]
    unfold lift
    simp only [← C.assoc]
    erw [← A.map_comp, v.comm]
    change C.comp X.act (A.map (C.comp (C.comp X.act (φ.app X.carrier)) (B.map v.val))) = _
    simp only [← C.assoc]
    erw [← φ.nat]
    erw [C.assoc X.act (A.map v.val), A.map_comp]
  let backward (v : AlgHom Y (restrictAlg φ X)) : AlgHom QA X := by
    let u := Classical.choose (H.univ (lift v.val) (equalizes v))
    have hu : C.comp u q = lift v.val := (Classical.choose_spec (H.univ _ (equalizes v))).1
    refine ⟨u, ?_⟩
    change C.comp u a = C.comp X.act (A.map u)
    apply cancel H1
    rw [← C.assoc, ha, C.assoc, hu]
    erw [lm]
    rw [← C.assoc, ← A.map_comp, hu]
  have back_spec (v : AlgHom Y (restrictAlg φ X)) :
      C.comp (backward v).val q = lift v.val :=
    (Classical.choose_spec (H.univ _ (equalizes v))).1
  exact
    { toFun := forward
      invFun := backward
      left_inv := fun u => by
        apply homEq
        apply cancel H
        rw [back_spec]
        change lift (C.comp (C.comp u.val q) (A.eta Y.carrier)) = _
        apply freeLift_eq X (⟨C.comp u.val q, ?_⟩ : AlgHom (free A Y.carrier) X)
        change C.comp (C.comp u.val q) (A.mu Y.carrier) = C.comp X.act (A.map (C.comp u.val q))
        rw [← C.assoc, ← ha, C.assoc, u.comm]
        change C.comp (C.comp X.act (A.map u.val)) (A.map q) = _
        rw [← C.assoc, ← A.map_comp]
      right_inv := fun v => by
        apply homEq
        change C.comp (C.comp (backward v).val q) (A.eta Y.carrier) = _
        rw [back_spec]
        erw [lk] }

end OMA.P_mo_504168

open OMA.P_mo_504168

theorem OMA.solution : type_of% @OMA.S_mo_504168.main := by
  refine ⟨fun A B => ⟨equiv A B⟩, ?_, ?_⟩
  · intro C B A φ Y Q q
    exact extension φ Y Q q
  · intro C D E ψ Y K e
    exact extension ψ Y K e
