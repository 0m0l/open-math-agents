import OMAStatements.S_mo_293519
import Mathlib

-- Problem: mo-293519
-- Upstream: https://mathoverflow.net/questions/293519
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_293519

theorem cL {K : Cat21} {X Y : K.Obj} {f g h : K.Hom1 X Y} (a : K.Hom2 f g) {b c : K.Hom2 g h}
    (e : K.vcomp2 a b = K.vcomp2 a c) : b = c := by
  have e' := congrArg (K.vcomp2 (K.inv2 a)) e
  rw [← K.vcomp2_assoc, ← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2, K.id2_vcomp2] at e'
  exact e'

theorem cR {K : Cat21} {X Y : K.Obj} {f g h : K.Hom1 X Y} (a : K.Hom2 g h) {b c : K.Hom2 f g}
    (e : K.vcomp2 b a = K.vcomp2 c a) : b = c := by
  have e' := congrArg (fun k => K.vcomp2 k (K.inv2 a)) e
  simp only [K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2] at e'
  exact e'

theorem re1 {K : Cat21} {X Y : K.Obj} {f g h l : K.Hom1 X Y} {a : K.Hom2 f g} {b : K.Hom2 g h}
    {c : K.Hom2 f h} (e : K.vcomp2 a b = c) (k : K.Hom2 h l) :
    K.vcomp2 a (K.vcomp2 b k) = K.vcomp2 c k := by rw [← K.vcomp2_assoc, e]

theorem re2 {K : Cat21} {X Y : K.Obj} {f g g' h l : K.Hom1 X Y} {a : K.Hom2 f g} {b : K.Hom2 g h}
    {c : K.Hom2 f g'} {d : K.Hom2 g' h} (e : K.vcomp2 a b = K.vcomp2 c d) (k : K.Hom2 h l) :
    K.vcomp2 a (K.vcomp2 b k) = K.vcomp2 c (K.vcomp2 d k) := by
  rw [← K.vcomp2_assoc, e, K.vcomp2_assoc]

theorem ci {K : Cat21} {X Y : K.Obj} {f g h : K.Hom1 X Y} (a : K.Hom2 f g) (k : K.Hom2 f h) :
    K.vcomp2 a (K.vcomp2 (K.inv2 a) k) = k := by
  rw [← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2]

theorem ic {K : Cat21} {X Y : K.Obj} {f g h : K.Hom1 X Y} (a : K.Hom2 f g) (k : K.Hom2 g h) :
    K.vcomp2 (K.inv2 a) (K.vcomp2 a k) = k := by
  rw [← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2]

theorem sq {K : Cat21} {X Y : K.Obj} {f g g' h : K.Hom1 X Y} {x : K.Hom2 f g} {b : K.Hom2 g h}
    {a : K.Hom2 f g'} {y : K.Hom2 g' h} (e : K.vcomp2 x b = K.vcomp2 a y) :
    K.vcomp2 y (K.inv2 b) = K.vcomp2 (K.inv2 a) x := by
  apply cL a
  rw [ci, ← K.vcomp2_assoc, ← e, K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2]

theorem ilu {K : Cat21} {X Y Z : K.Obj} (f : K.Hom1 X Y) (g : K.Hom1 Y Z) :
    K.vcomp2 (K.inv2 (K.assoc (K.id1 X) f g)) (K.rwhisker (K.lunit f) g) = K.lunit (K.comp1 f g) := by
  rw [← K.lunit_comp, ic]

theorem iru {K : Cat21} {X Y Z : K.Obj} (f : K.Hom1 X Y) (g : K.Hom1 Y Z) :
    K.vcomp2 (K.lwhisker f (K.inv2 (K.runit g))) (K.inv2 (K.assoc f g (K.id1 Z)))
      = K.inv2 (K.runit (K.comp1 f g)) := by
  apply cL (K.runit (K.comp1 f g))
  rw [K.vcomp2_inv2, ← K.runit_comp, K.vcomp2_assoc,
    re1 (K.lwhisker_vcomp2 f (K.runit g) (K.inv2 (K.runit g))).symm, K.vcomp2_inv2, K.lwhisker_id2,
    K.id2_vcomp2, K.vcomp2_inv2]

theorem coreL {K : Cat21} {A B A' B' : K.Obj} {f : K.Hom1 A B} {f' : K.Hom1 A' B'}
    {p : K.Hom1 A A'} {q : K.Hom1 B B'} {i : K.Hom1 A A} {i' : K.Hom1 A' A'}
    (η : K.Hom2 (K.id1 A) i) (η' : K.Hom2 (K.id1 A') i')
    {γ : K.Hom2 (K.comp1 i f) f} {γ' : K.Hom2 (K.comp1 i' f') f'}
    (hγ : K.vcomp2 (K.rwhisker η f) γ = K.lunit f)
    (hγ' : K.vcomp2 (K.rwhisker η' f') γ' = K.lunit f')
    (N : K.Hom2 (K.comp1 f q) (K.comp1 p f')) {Ni : K.Hom2 (K.comp1 i p) (K.comp1 p i')}
    (hN : K.vcomp2 (K.rwhisker η p) Ni =
      K.vcomp2 (K.lunit p) (K.vcomp2 (K.inv2 (K.runit p)) (K.lwhisker p η'))) :
    K.vcomp2 (K.rwhisker γ q) N =
      K.vcomp2 (K.assoc i f q) (K.vcomp2 (K.lwhisker i N) (K.vcomp2 (K.inv2 (K.assoc i p f'))
        (K.vcomp2 (K.rwhisker Ni f') (K.vcomp2 (K.assoc p i' f') (K.lwhisker p γ'))))) := by
  apply cL (K.rwhisker (K.rwhisker η f) q)
  have hN' := congrArg (fun k => K.rwhisker k f') hN
  simp only [K.rwhisker_vcomp2] at hN'
  rw [← K.vcomp2_assoc, ← K.rwhisker_vcomp2, hγ]
  rw [re2 (K.assoc_nat_l η f q), re2 (K.interchange η N), re2 (sq (K.assoc_nat_l η p f')), re1 hN']
  simp only [K.vcomp2_assoc]
  rw [re2 (K.assoc_nat_m p η' f'), ← K.lwhisker_vcomp2, hγ', K.triangle, ← K.rwhisker_vcomp2,
    K.inv2_vcomp2, K.rwhisker_id2, K.vcomp2_id2, ilu, K.lunit_nat, re1 (K.lunit_comp f q)]

theorem coreR {K : Cat21} {A B A' B' : K.Obj} {f : K.Hom1 A B} {f' : K.Hom1 A' B'}
    {p : K.Hom1 A A'} {q : K.Hom1 B B'} {i : K.Hom1 B B} {i' : K.Hom1 B' B'}
    (η : K.Hom2 (K.id1 B) i) (η' : K.Hom2 (K.id1 B') i')
    {γ : K.Hom2 (K.comp1 f i) f} {γ' : K.Hom2 (K.comp1 f' i') f'}
    (hγ : K.vcomp2 (K.lwhisker f η) γ = K.runit f)
    (hγ' : K.vcomp2 (K.lwhisker f' η') γ' = K.runit f')
    (N : K.Hom2 (K.comp1 f q) (K.comp1 p f')) {Ni : K.Hom2 (K.comp1 i q) (K.comp1 q i')}
    (hN : K.vcomp2 (K.rwhisker η q) Ni =
      K.vcomp2 (K.lunit q) (K.vcomp2 (K.inv2 (K.runit q)) (K.lwhisker q η'))) :
    K.vcomp2 (K.rwhisker γ q) N =
      K.vcomp2 (K.assoc f i q) (K.vcomp2 (K.lwhisker f Ni) (K.vcomp2 (K.inv2 (K.assoc f q i'))
        (K.vcomp2 (K.rwhisker N i') (K.vcomp2 (K.assoc p f' i') (K.lwhisker p γ'))))) := by
  apply cL (K.rwhisker (K.lwhisker f η) q)
  have hN' := congrArg (fun k => K.lwhisker f k) hN
  simp only [K.lwhisker_vcomp2] at hN'
  rw [← K.vcomp2_assoc, ← K.rwhisker_vcomp2, hγ]
  rw [re2 (K.assoc_nat_m f η q), re1 hN']
  simp only [K.vcomp2_assoc]
  rw [re1 (K.triangle f q), re2 (sq (K.assoc_nat_r f q η')), re1 (iru f q),
    re2 (K.interchange N η').symm, re2 (K.assoc_nat_r p f' η'), ← K.lwhisker_vcomp2, hγ',
    K.runit_comp, K.runit_nat, ic]

theorem coreM {I : Cat} {K : Cat21} {F G : PsFunctor I K} (α β : PsNatTrans F G) (a : I.Obj)
    (m : K.Hom2 (α.app a) (β.app a)) :
    K.vcomp2 (α.nat (I.id a)) (K.rwhisker m (G.map (I.id a))) =
      K.vcomp2 (K.lwhisker (F.map (I.id a)) m) (β.nat (I.id a)) := by
  apply cL (K.rwhisker (F.unitIso a) (α.app a))
  rw [re1 (α.nat_id a), re2 (K.interchange (F.unitIso a) m), β.nat_id a]
  simp only [K.vcomp2_assoc]
  rw [← K.interchange m (G.unitIso a), re2 (K.lunit_nat m),
    re2 (sq (K.runit_nat m)).symm]

theorem lwInj {K : Cat21} {A B C : K.Obj} (p : K.Hom1 A B) (q : K.Hom1 B A)
    (e : K.Hom2 (K.comp1 q p) (K.id1 B)) {g g' : K.Hom1 B C} {x y : K.Hom2 g g'}
    (h : K.lwhisker p x = K.lwhisker p y) : x = y := by
  have h1 : K.lwhisker (K.comp1 q p) x = K.lwhisker (K.comp1 q p) y := by
    apply cR (K.assoc q p g')
    rw [K.assoc_nat_r, K.assoc_nat_r, h]
  apply cL (K.lunit g)
  rw [← K.lunit_nat, ← K.lunit_nat]
  apply cL (K.rwhisker e g)
  rw [re2 (K.interchange e x), re2 (K.interchange e y), h1]

theorem lwSurj {K : Cat21} {A B C : K.Obj} (p : K.Hom1 A B) (q : K.Hom1 B A)
    (e : K.Hom2 (K.comp1 q p) (K.id1 B)) (e' : K.Hom2 (K.comp1 p q) (K.id1 A))
    {g g' : K.Hom1 B C} (t : K.Hom2 (K.comp1 p g) (K.comp1 p g')) :
    ∃ x : K.Hom2 g g', K.lwhisker p x = t := by
  refine ⟨K.vcomp2 (K.inv2 (K.lunit g)) (K.vcomp2 (K.inv2 (K.rwhisker e g))
    (K.vcomp2 (K.assoc q p g) (K.vcomp2 (K.lwhisker q t) (K.vcomp2 (K.inv2 (K.assoc q p g'))
      (K.vcomp2 (K.rwhisker e g') (K.lunit g')))))), ?_⟩
  apply lwInj q p e'
  apply cL (K.assoc q p g)
  rw [← K.assoc_nat_r]
  apply cR (K.inv2 (K.assoc q p g'))
  apply cR (K.rwhisker e g')
  apply cR (K.lunit g')
  simp only [K.vcomp2_assoc, ci]
  rw [re2 (K.interchange e _).symm, K.lunit_nat, ci, ci]

theorem solve5 {K : Cat21} {X Y : K.Obj} {a b c d e f g : K.Hom1 X Y} (A : K.Hom2 a b)
    (B : K.Hom2 b c) (C : K.Hom2 c d) (D : K.Hom2 e f) (E : K.Hom2 f g) (R : K.Hom2 a g) :
    ∃ t : K.Hom2 d e, K.vcomp2 (K.vcomp2 A (K.vcomp2 B (K.vcomp2 C (K.vcomp2 t D)))) E = R := by
  refine ⟨K.vcomp2 (K.inv2 C) (K.vcomp2 (K.inv2 B) (K.vcomp2 (K.inv2 A) (K.vcomp2 R
    (K.vcomp2 (K.inv2 E) (K.inv2 D))))), ?_⟩
  simp only [K.vcomp2_assoc, ci, ic, K.inv2_vcomp2, K.vcomp2_id2]

theorem qex {K : Cat21} {X Y : K.Obj} {f g : K.Hom1 X Y}
    (h : Quot.mk (Hom2Rel K X Y) f = Quot.mk (Hom2Rel K X Y) g) : Nonempty (K.Hom2 f g) := by
  have h2 := congrArg (Quot.lift (fun g => Nonempty (K.Hom2 f g)) (fun a b ⟨r⟩ =>
    propext ⟨fun ⟨s⟩ => ⟨K.vcomp2 s r⟩, fun ⟨s⟩ => ⟨K.vcomp2 s (K.inv2 r)⟩⟩)) h
  exact cast h2 ⟨K.id2 f⟩

theorem natExt {C D : Cat} {F G : Functor C D} {a b : NatTrans F G}
    (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a with
  | mk a _ => cases b with
    | mk b _ =>
      have : a = b := funext h
      cases this; rfl

def forced {I : Cat} {K : Cat21} (F G : PsFunctor I K) (p : ∀ a, K.Hom1 (F.obj a) (G.obj a))
    (a : I.Obj) : K.Hom2 (K.comp1 (F.map (I.id a)) (p a)) (K.comp1 (p a) (G.map (I.id a))) :=
  K.vcomp2 (K.inv2 (K.rwhisker (F.unitIso a) (p a))) (K.vcomp2 (K.lunit (p a))
        (K.vcomp2 (K.inv2 (K.runit (p a))) (K.lwhisker (p a) (G.unitIso a))))

theorem forced_id {I : Cat} {K : Cat21} (F G : PsFunctor I K)
    (p : ∀ a, K.Hom1 (F.obj a) (G.obj a)) (a : I.Obj) :
    K.vcomp2 (K.rwhisker (F.unitIso a) (p a)) (forced F G p a) = K.vcomp2 (K.lunit (p a))
        (K.vcomp2 (K.inv2 (K.runit (p a))) (K.lwhisker (p a) (G.unitIso a))) := ci _ _

def Good (I : Cat) : Prop := ∀ (K : Cat21) (F G : PsFunctor I K)
  (p : ∀ a, K.Hom1 (F.obj a) (G.obj a))
  (n : ∀ (a b : I.Obj) (u : I.Hom a b), K.Hom2 (K.comp1 (F.map u) (p b)) (K.comp1 (p a) (G.map u))),
  ∃ α : PsNatTrans F G, ∃ h : p = α.app,
    ∀ (Q : ∀ (a b : I.Obj) (u : I.Hom a b),
        K.Hom2 (K.comp1 (F.map u) (α.app b)) (K.comp1 (α.app a) (G.map u)) → Prop),
      (∀ a, Q a a (I.id a) (α.nat (I.id a))) →
      (∀ a b u, Q a b u (h ▸ n a b u)) → ∀ a b u, Q a b u (α.nat u)

theorem full_of_good {I : Cat} (hI : Good I) (K : Cat21) : IsFull (diaFunctor K I) := by
  intro F G g
  have hp : ∀ a, ∃ p : K.Hom1 (F.obj a) (G.obj a), Quot.mk _ p = g.app a :=
    fun a => Quot.exists_rep (g.app a)
  have hn : ∀ (a b : I.Obj) (u : I.Hom a b), Nonempty (K.Hom2
      (K.comp1 (F.map u) (hp b).choose) (K.comp1 (hp a).choose (G.map u))) := by
    intro a b u
    apply qex
    have h := g.naturality u
    rw [← (hp a).choose_spec, ← (hp b).choose_spec] at h
    exact h
  obtain ⟨α, h, _⟩ := hI K F G (fun a => (hp a).choose) (fun a b u => Classical.choice (hn a b u))
  refine ⟨Quot.mk _ α, ?_⟩
  apply natExt
  intro a
  have h2 := congrFun h a
  show Quot.mk _ (α.app a) = g.app a
  rw [← h2]
  exact (hp a).choose_spec

theorem rinv_of_good {I : Cat} (hI : Good I) (K : Cat21) {F G : PsFunctor I K}
    (α : PsNatTrans F G) (q : ∀ a, K.Hom1 (G.obj a) (F.obj a))
    (e : ∀ a, K.Hom2 (K.comp1 (α.app a) (q a)) (K.id1 (F.obj a)))
    (e' : ∀ a, K.Hom2 (K.comp1 (q a) (α.app a)) (K.id1 (G.obj a))) :
    ∃ β : PsNatTrans G F, Nonempty (Modification (PsNatTrans.vcompPs α β) (PsNatTrans.idPs F)) := by
  have hn : ∀ (a b : I.Obj) (u : I.Hom a b),
      ∃ x : K.Hom2 (K.comp1 (G.map u) (q b)) (K.comp1 (q a) (F.map u)),
      K.vcomp2 (K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app _) (q _)))
        (K.vcomp2 (K.rwhisker (α.nat u) (q _))
        (K.vcomp2 (K.assoc (α.app _) (G.map u) (q _))
          (K.vcomp2 (K.lwhisker (α.app _) x)
            (K.inv2 (K.assoc (α.app _) (q _) (F.map u))))))) (K.rwhisker (e a) (F.map u)) =
      K.vcomp2 (K.lwhisker (F.map u) (e b)) ((PsNatTrans.idPs F).nat u) := by
    intro a b u
    obtain ⟨t, ht⟩ := solve5 (K.inv2 (K.assoc (F.map u) (α.app _) (q _)))
      (K.rwhisker (α.nat u) (q _)) (K.assoc (α.app _) (G.map u) (q _))
      (K.inv2 (K.assoc (α.app _) (q _) (F.map u))) (K.rwhisker (e a) (F.map u))
      (K.vcomp2 (K.lwhisker (F.map u) (e b)) ((PsNatTrans.idPs F).nat u))
    obtain ⟨x, hx⟩ := lwSurj (α.app a) (q a) (e' a) (e a) t
    exact ⟨x, by rw [hx]; exact ht⟩
  obtain ⟨β, h, hQ⟩ := hI K G F q (fun a b u => (hn a b u).choose)
  subst h
  refine ⟨β, ⟨⟨e, ?_⟩⟩⟩
  intro a b u
  exact hQ (fun a b u x => K.vcomp2 (K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app _) (β.app _)))
        (K.vcomp2 (K.rwhisker (α.nat u) (β.app _))
        (K.vcomp2 (K.assoc (α.app _) (G.map u) (β.app _))
          (K.vcomp2 (K.lwhisker (α.app _) x)
            (K.inv2 (K.assoc (α.app _) (β.app _) (F.map u))))))) (K.rwhisker (e a) (F.map u)) =
      K.vcomp2 (K.lwhisker (F.map u) (e b)) ((PsNatTrans.idPs F).nat u))
    (fun a => coreM (PsNatTrans.vcompPs α β) (PsNatTrans.idPs F) a (e a))
    (fun a b u => (hn a b u).choose_spec) a b u

theorem rinv2 {I : Cat} (hI : Good I) (K : Cat21) {F G : (CohDiag K I).Obj}
    (f : (CohDiag K I).Hom F G) (hf : IsIso ((diaFunctor K I).map f)) :
    ∃ g, (CohDiag K I).comp f g = (CohDiag K I).id F ∧ IsIso ((diaFunctor K I).map g) := by
  obtain ⟨k, h1, h2⟩ := hf
  have key : ∃ g, (CohDiag K I).comp f g = (CohDiag K I).id F := by
    induction f using Quot.ind with
    | _ α =>
    have hp : ∀ a, ∃ p : K.Hom1 (G.obj a) (F.obj a), Quot.mk _ p = k.app a :=
      fun a => Quot.exists_rep (k.app a)
    have e : ∀ a, Nonempty (K.Hom2 (K.comp1 (α.app a) (hp a).choose) (K.id1 (F.obj a))) := by
      intro a
      apply qex
      have h := congrArg (fun t => NatTrans.app t a) h1
      have h' : (HoCat K).comp (Quot.mk _ (α.app a)) (k.app a) = (HoCat K).id (F.obj a) := h
      rw [← (hp a).choose_spec] at h'
      exact h'
    have e' : ∀ a, Nonempty (K.Hom2 (K.comp1 (hp a).choose (α.app a)) (K.id1 (G.obj a))) := by
      intro a
      apply qex
      have h := congrArg (fun t => NatTrans.app t a) h2
      have h' : (HoCat K).comp (k.app a) (Quot.mk _ (α.app a)) = (HoCat K).id (G.obj a) := h
      rw [← (hp a).choose_spec] at h'
      exact h'
    obtain ⟨β, hβ⟩ := rinv_of_good hI K α (fun a => (hp a).choose)
      (fun a => Classical.choice (e a)) (fun a => Classical.choice (e' a))
    exact ⟨Quot.mk _ β, Quot.sound hβ⟩
  obtain ⟨g, hg⟩ := key
  refine ⟨g, hg, ?_⟩
  have h3 := congrArg (diaFunctor K I).map hg
  rw [(diaFunctor K I).map_comp, (diaFunctor K I).map_id] at h3
  have h4 : (diaFunctor K I).map g = k := by
    rw [← (FunctorCat I (HoCat K)).id_comp ((diaFunctor K I).map g), ← h2,
      (FunctorCat I (HoCat K)).comp_assoc, h3, (FunctorCat I (HoCat K)).comp_id]
  rw [h4]
  exact ⟨_, h2, h1⟩

theorem cons_of_good {I : Cat} (hI : Good I) (K : Cat21) : IsConservative (diaFunctor K I) := by
  intro F G f hf
  obtain ⟨g, hg, hg'⟩ := rinv2 hI K f hf
  obtain ⟨k, hk, _⟩ := rinv2 hI K g hg'
  have : f = k := by
    rw [← (CohDiag K I).comp_id f, ← hk, ← (CohDiag K I).comp_assoc, hg, (CohDiag K I).id_comp]
  subst this
  exact ⟨g, hg, hk⟩

theorem lawL {K : Cat21} {X Y Z : K.Obj} (v : K.Hom1 X Y) (w : K.Hom1 Y Z) {t : K.Hom1 X Z}
    (c : K.Hom2 (K.comp1 v w) t) :
    K.vcomp2 (K.rwhisker (K.lunit v) w) c = K.vcomp2 (K.assoc (K.id1 X) v w)
      (K.vcomp2 (K.lwhisker (K.id1 X) c) (K.lunit t)) := by
  rw [K.lunit_nat, re1 (K.lunit_comp v w)]

theorem lawR {K : Cat21} {X Y : K.Obj} (v : K.Hom1 X Y) :
    K.vcomp2 (K.rwhisker (K.runit v) (K.id1 Y)) (K.runit v) = K.vcomp2 (K.assoc v (K.id1 Y) (K.id1 Y))
      (K.vcomp2 (K.lwhisker v (K.lunit (K.id1 Y))) (K.runit v)) := by
  rw [re1 (K.triangle v (K.id1 Y))]

theorem unL {K : Cat21} {X Y : K.Obj} (v : K.Hom1 X Y) :
    K.vcomp2 (K.rwhisker (K.id2 (K.id1 X)) v) (K.lunit v) = K.lunit v := by
  rw [K.rwhisker_id2, K.id2_vcomp2]

theorem unR {K : Cat21} {X Y : K.Obj} (v : K.Hom1 X Y) :
    K.vcomp2 (K.lwhisker v (K.id2 (K.id1 Y))) (K.runit v) = K.runit v := by
  rw [K.lwhisker_id2, K.id2_vcomp2]

theorem unRi {K : Cat21} (X : K.Obj) :
    K.vcomp2 (K.lwhisker (K.id1 X) (K.id2 (K.id1 X))) (K.lunit (K.id1 X)) = K.runit (K.id1 X) := by
  rw [K.lwhisker_id2, K.id2_vcomp2, K.lunit_id1]

theorem fext {C D : Cat} {o : C.Obj → D.Obj} {m m' : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (o X) (o Y)}
    {i c i' c'} (h : ∀ X Y (u : C.Hom X Y), m u = m' u) :
    (⟨o, m, i, c⟩ : Functor C D) = ⟨o, m', i', c'⟩ := by
  have : @m = @m' := by funext X Y u; exact h X Y u
  cases this; rfl

def natA (K : Cat21) (F G : PsFunctor ParPair K) (p : ∀ a, K.Hom1 (F.obj a) (G.obj a))
    (n : ∀ (a b : Bool) (u : ParPair.Hom a b),
      K.Hom2 (K.comp1 (F.map u) (p b)) (K.comp1 (p a) (G.map u))) :
    ∀ (a b : Bool) (u : ParPair.Hom a b),
      K.Hom2 (K.comp1 (F.map u) (p b)) (K.comp1 (p a) (G.map u))
  | _, _, ParHom.id0 => forced F G p false
  | _, _, ParHom.id1 => forced F G p true
  | _, _, ParHom.d0 => n _ _ ParHom.d0
  | _, _, ParHom.d1 => n _ _ ParHom.d1

theorem goodA : Good ParPair := by
  intro K F G p n
  refine ⟨⟨p, fun {a b} u => natA K F G p n a b u, ?_, ?_⟩, rfl, ?_⟩
  · intro a
    cases a
    · exact forced_id F G p false
    · exact forced_id F G p true
  · intro a b c u v
    cases u <;> cases v <;> first
      | exact coreL (F.unitIso _) (G.unitIso _) (F.left_unit _) (G.left_unit _) _ (forced_id F G p _)
      | exact coreR (F.unitIso _) (G.unitIso _) (F.right_unit _) (G.right_unit _) _ (forced_id F G p _)
  · intro Q h1 h2 a b u
    cases u
    · exact h1 false
    · exact h1 true
    · exact h2 _ _ ParHom.d0
    · exact h2 _ _ ParHom.d1

def mapA (K : Cat21) (o : Bool → K.Obj) (r : ∀ (a b : Bool) (u : ParPair.Hom a b), K.Hom1 (o a) (o b)) :
    ∀ (a b : Bool) (u : ParPair.Hom a b), K.Hom1 (o a) (o b)
  | _, _, ParHom.id0 => K.id1 _
  | _, _, ParHom.id1 => K.id1 _
  | _, _, ParHom.d0 => r _ _ ParHom.d0
  | _, _, ParHom.d1 => r _ _ ParHom.d1

def compA (K : Cat21) (o : Bool → K.Obj) (r : ∀ (a b : Bool) (u : ParPair.Hom a b), K.Hom1 (o a) (o b))
    (a b c : Bool) (u : ParPair.Hom a b) (v : ParPair.Hom b c) :
    K.Hom2 (K.comp1 (mapA K o r a b u) (mapA K o r b c v)) (mapA K o r a c (ParPair.comp u v)) := by
  cases u <;> cases v <;> first | exact K.lunit _ | exact K.runit _

def psA (K : Cat21) (o : Bool → K.Obj) (r : ∀ (a b : Bool) (u : ParPair.Hom a b), K.Hom1 (o a) (o b)) :
    PsFunctor ParPair K where
  obj := o
  map := fun {a b} u => mapA K o r a b u
  unitIso := fun a => match a with
    | false => K.id2 _
    | true => K.id2 _
  compIso := fun {a b c} u v => compA K o r a b c u v
  left_unit := fun u => by cases u <;> exact unL _
  right_unit := fun u => by cases u <;> first | exact unRi _ | exact unR _
  assoc := fun u v w => by
    cases u <;> cases v <;> cases w <;> first | exact lawL _ _ _ | exact lawR _

theorem smA (K : Cat21) : IsSmothering (diaFunctor K ParPair) := by
  refine ⟨cons_of_good goodA K, full_of_good goodA K, ?_⟩
  intro X
  cases X with
  | mk o m i c =>
  refine ⟨psA K o (fun a b u => (Quot.exists_rep (m u)).choose), ?_⟩
  apply fext
  intro a b u
  cases u
  · exact (i false).symm
  · exact (i true).symm
  · exact (Quot.exists_rep (m (X := false) (Y := true) ParHom.d0)).choose_spec
  · exact (Quot.exists_rep (m (X := false) (Y := true) ParHom.d1)).choose_spec

def natB (K : Cat21) (F G : PsFunctor (Cat.op ParPair) K) (p : ∀ a, K.Hom1 (F.obj a) (G.obj a))
    (n : ∀ (a b : Bool) (u : (Cat.op ParPair).Hom a b),
      K.Hom2 (K.comp1 (F.map u) (p b)) (K.comp1 (p a) (G.map u))) :
    ∀ (a b : Bool) (u : (Cat.op ParPair).Hom a b),
      K.Hom2 (K.comp1 (F.map u) (p b)) (K.comp1 (p a) (G.map u))
  | _, _, ParHom.id0 => forced F G p false
  | _, _, ParHom.id1 => forced F G p true
  | _, _, ParHom.d0 => n _ _ ParHom.d0
  | _, _, ParHom.d1 => n _ _ ParHom.d1

theorem goodB : Good (Cat.op ParPair) := by
  intro K F G p n
  refine ⟨⟨p, fun {a b} u => natB K F G p n a b u, ?_, ?_⟩, rfl, ?_⟩
  · intro a
    cases a
    · exact forced_id F G p false
    · exact forced_id F G p true
  · intro a b c u v
    cases u <;> cases v <;> first
      | exact coreL (F.unitIso _) (G.unitIso _) (F.left_unit _) (G.left_unit _) _ (forced_id F G p _)
      | exact coreR (F.unitIso _) (G.unitIso _) (F.right_unit _) (G.right_unit _) _ (forced_id F G p _)
  · intro Q h1 h2 a b u
    cases u
    · exact h1 false
    · exact h1 true
    · exact h2 _ _ ParHom.d0
    · exact h2 _ _ ParHom.d1

def mapB (K : Cat21) (o : Bool → K.Obj)
    (r : ∀ (a b : Bool) (u : (Cat.op ParPair).Hom a b), K.Hom1 (o a) (o b)) :
    ∀ (a b : Bool) (u : (Cat.op ParPair).Hom a b), K.Hom1 (o a) (o b)
  | _, _, ParHom.id0 => K.id1 _
  | _, _, ParHom.id1 => K.id1 _
  | _, _, ParHom.d0 => r _ _ ParHom.d0
  | _, _, ParHom.d1 => r _ _ ParHom.d1

def compB (K : Cat21) (o : Bool → K.Obj)
    (r : ∀ (a b : Bool) (u : (Cat.op ParPair).Hom a b), K.Hom1 (o a) (o b))
    (a b c : Bool) (u : (Cat.op ParPair).Hom a b) (v : (Cat.op ParPair).Hom b c) :
    K.Hom2 (K.comp1 (mapB K o r a b u) (mapB K o r b c v))
      (mapB K o r a c ((Cat.op ParPair).comp u v)) := by
  cases u <;> cases v <;> first | exact K.lunit _ | exact K.runit _

def psB (K : Cat21) (o : Bool → K.Obj)
    (r : ∀ (a b : Bool) (u : (Cat.op ParPair).Hom a b), K.Hom1 (o a) (o b)) :
    PsFunctor (Cat.op ParPair) K where
  obj := o
  map := fun {a b} u => mapB K o r a b u
  unitIso := fun a => match a with
    | false => K.id2 _
    | true => K.id2 _
  compIso := fun {a b c} u v => compB K o r a b c u v
  left_unit := fun u => by cases u <;> exact unL _
  right_unit := fun u => by cases u <;> first | exact unRi _ | exact unR _
  assoc := fun u v w => by
    cases u <;> cases v <;> cases w <;> first | exact lawL _ _ _ | exact lawR _

theorem smB (K : Cat21) : IsSmothering (diaFunctor K (Cat.op ParPair)) := by
  refine ⟨cons_of_good goodB K, full_of_good goodB K, ?_⟩
  intro X
  cases X with
  | mk o m i c =>
  refine ⟨psB K o (fun a b u => (Quot.exists_rep (m u)).choose), ?_⟩
  apply fext
  intro a b u
  cases u
  · exact (i false).symm
  · exact (i true).symm
  · exact (Quot.exists_rep (m (X := true) (Y := false) ParHom.d0)).choose_spec
  · exact (Quot.exists_rep (m (X := true) (Y := false) ParHom.d1)).choose_spec

def K2 : Cat21 where
  Obj := Unit
  Hom1 := fun _ _ => Unit
  id1 := fun _ => ()
  comp1 := fun _ _ => ()
  Hom2 := fun _ _ => Bool
  id2 := fun _ => false
  vcomp2 := fun a b => xor a b
  inv2 := fun a => a
  id2_vcomp2 := by intros; exact Bool.false_xor _
  vcomp2_id2 := by intros; exact Bool.xor_false _
  vcomp2_assoc := by intros; exact Bool.xor_assoc _ _ _
  vcomp2_inv2 := by intros; exact Bool.xor_self _
  inv2_vcomp2 := by intros; exact Bool.xor_self _
  lwhisker := fun _ _ _ a => a
  rwhisker := fun a _ => a
  lwhisker_id2 := by intros; rfl
  rwhisker_id2 := by intros; rfl
  lwhisker_vcomp2 := by intros; rfl
  rwhisker_vcomp2 := by intros; rfl
  interchange := by intros; exact Bool.xor_comm _ _
  lunit := fun _ => false
  runit := fun _ => false
  assoc := fun _ _ _ => false
  lunit_nat := by intros; exact Bool.xor_comm _ _
  runit_nat := by intros; exact Bool.xor_comm _ _
  assoc_nat_l := by intros; exact Bool.xor_comm _ _
  assoc_nat_m := by intros; exact Bool.xor_comm _ _
  assoc_nat_r := by intros; exact Bool.xor_comm _ _
  triangle := by intros; rfl
  lunit_id1 := by intros; rfl
  lunit_comp := by intros; rfl
  runit_comp := by intros; rfl
  pentagon := by intros; rfl

def F2 : PsFunctor ParPair K2 where
  obj := fun _ => ()
  map := fun _ => ()
  unitIso := fun _ => false
  compIso := fun _ _ => false
  left_unit := by intros; rfl
  right_unit := by intros; rfl
  assoc := by intros; rfl

def n2 (x : Bool) : ∀ (a b : Bool), ParHom a b → Bool
  | _, _, ParHom.id0 => false
  | _, _, ParHom.id1 => false
  | _, _, ParHom.d0 => x
  | _, _, ParHom.d1 => false

def a2 (x : Bool) : PsNatTrans F2 F2 where
  app := fun _ => ()
  nat := fun {a b} u => n2 x a b u
  nat_id := fun a => by cases a <;> rfl
  nat_comp := fun u v => by cases u <;> cases v <;> cases x <;> rfl

def inv2B (α : PsNatTrans F2 F2) : Bool :=
  xor (α.nat (a := false) (b := true) ParHom.d0) (α.nat (a := false) (b := true) ParHom.d1)

theorem bl : ∀ a b c d m n : Bool, xor a m = xor n b → xor c m = xor n d → xor a c = xor b d := by
  decide

theorem nf : ¬ IsFaithful (diaFunctor K2 ParPair) := by
  intro h
  have h1 := h (X := F2) (Y := F2) (Quot.mk _ (a2 true)) (Quot.mk _ (a2 false)) rfl
  have h2 := congrArg (Quot.lift inv2B (fun α β ⟨m⟩ =>
    bl _ _ _ _ _ _ (m.coherence (a := false) (b := true) ParHom.d0)
      (m.coherence (a := false) (b := true) ParHom.d1))) h1
  have h3 : true = false := h2
  cases h3

structure H2 (f g : Bool) : Type where
  bit : Bool
  h : f = g

theorem hx {f g : Bool} {x y : H2 f g} (h : x.bit = y.bit) : x = y := by
  cases x; cases y; cases h; rfl

def K3 : Cat21 where
  Obj := Unit
  Hom1 := fun _ _ => Bool
  id1 := fun _ => false
  comp1 := fun a b => xor a b
  Hom2 := fun f g => H2 f g
  id2 := fun _ => ⟨false, rfl⟩
  vcomp2 := fun a b => ⟨xor a.bit b.bit, a.h.trans b.h⟩
  inv2 := fun a => ⟨a.bit, a.h.symm⟩
  id2_vcomp2 := by intros; exact hx (Bool.false_xor _)
  vcomp2_id2 := by intros; exact hx (Bool.xor_false _)
  vcomp2_assoc := by intros; exact hx (Bool.xor_assoc _ _ _)
  vcomp2_inv2 := by intros; exact hx (Bool.xor_self _)
  inv2_vcomp2 := by intros; exact hx (Bool.xor_self _)
  lwhisker := fun f _ _ a => ⟨a.bit, congrArg (fun t => xor f t) a.h⟩
  rwhisker := fun a g => ⟨a.bit, congrArg (fun t => xor t g) a.h⟩
  lwhisker_id2 := by intros; rfl
  rwhisker_id2 := by intros; rfl
  lwhisker_vcomp2 := by intros; rfl
  rwhisker_vcomp2 := by intros; rfl
  interchange := by intros; exact hx (Bool.xor_comm _ _)
  lunit := fun _ => ⟨false, Bool.false_xor _⟩
  runit := fun _ => ⟨false, Bool.xor_false _⟩
  assoc := fun f g h => ⟨f && g && h, Bool.xor_assoc _ _ _⟩
  lunit_nat := by intros; exact hx (Bool.xor_comm _ _)
  runit_nat := by intros; exact hx (Bool.xor_comm _ _)
  assoc_nat_l := by
    intro _ _ _ _ _ _ α _ _
    obtain ⟨a, rfl⟩ := α
    exact hx (Bool.xor_comm _ _)
  assoc_nat_m := by
    intro _ _ _ _ _ _ _ α _
    obtain ⟨a, rfl⟩ := α
    exact hx (Bool.xor_comm _ _)
  assoc_nat_r := by
    intro _ _ _ _ _ _ _ _ α
    obtain ⟨a, rfl⟩ := α
    exact hx (Bool.xor_comm _ _)
  triangle := by intro _ _ _ f g; apply hx; cases f <;> cases g <;> rfl
  lunit_id1 := by intros; rfl
  lunit_comp := by intro _ _ _ f g; apply hx; cases f <;> cases g <;> rfl
  runit_comp := by intro _ _ _ f g; apply hx; cases f <;> cases g <;> rfl
  pentagon := by
    intro _ _ _ _ _ f g h k
    apply hx
    cases f <;> cases g <;> cases h <;> cases k <;> rfl

def kb {X Y : K3.Obj} {f g : K3.Hom1 X Y} (a : K3.Hom2 f g) : Bool := H2.bit a

theorem kbc {X Y : K3.Obj} {f g g' : K3.Hom1 X Y} (h : g = g') (a : K3.Hom2 f g) :
    kb (hom2TargetCast h a) = kb a := by subst h; rfl

def X3 : Functor BZ2 (HoCat K3) where
  obj := fun _ => ()
  map := fun u => Quot.mk _ u
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem bl3 : ∀ m c x y u : Bool, m = true → xor u x = false → xor u y = false →
    xor c x = xor (m && m && m) (xor c y) → False := by decide

theorem bl4 : ∀ m p : Bool, xor m p = xor p true → m = true := by decide

theorem ne3 : ¬ IsEssSurj (diaFunctor K3 BZ2) := by
  intro h
  obtain ⟨F, ⟨i⟩⟩ := h X3
  have hn := i.hom.naturality (X := PUnit.unit) (Y := PUnit.unit) true
  obtain ⟨p, hp⟩ := Quot.exists_rep (i.hom.app PUnit.unit)
  rw [← hp] at hn
  obtain ⟨s⟩ := qex (K := K3) hn
  have h1 := congrArg kb (F.left_unit (a := PUnit.unit) (b := PUnit.unit) true)
  have h2 := congrArg kb (F.right_unit (a := PUnit.unit) (b := PUnit.unit) true)
  have h3 := congrArg kb (F.assoc (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit)
    (d := PUnit.unit) true true true)
  rw [kbc] at h1 h2 h3
  exact bl3 _ _ _ _ _ (bl4 _ _ (H2.h s)) h1 h2 h3

theorem glue_id {DA EI EA : Cat} (P : Functor DA DA) (hP : P = Functor.idCat DA)
    (S : Functor EI EI) (hS : S = Functor.idCat EI) (Q : Functor EA EA) (hQ : Q = Functor.idCat EA)
    (φ : Functor DA EI) (h : Functor EI EA) (X : DA.Obj)
    (a : EI.Hom (φ.obj (P.obj X)) (S.obj (φ.obj X)))
    (b : EA.Hom (h.obj (S.obj (φ.obj X))) (Q.obj (h.obj (φ.obj X))))
    (ha : HEq a (EI.id (φ.obj X))) (hb : HEq b (EA.id (h.obj (φ.obj X)))) :
    HEq (EA.comp (h.map a) b) (EA.id (h.obj (φ.obj X))) := by
  subst hP hS hQ
  have ha' : a = EI.id (φ.obj X) := eq_of_heq ha
  have hb' : b = EA.id (h.obj (φ.obj X)) := eq_of_heq hb
  rw [ha', hb']
  apply heq_of_eq
  show EA.comp (h.map (EI.id (φ.obj X))) (EA.id (h.obj (φ.obj X))) = EA.id (h.obj (φ.obj X))
  rw [EA.comp_id, h.map_id]

theorem rh {α : Sort _} {a : α} {motive : (b : α) → a = b → Type} {b : α} (h : a = b)
    (x : motive a rfl) {T : Type} {y : T} (e : HEq x y) :
    HEq (@Eq.rec α a motive x b h) y := by
  subst h; exact e

theorem glue_comp {DA DB DC IA IB IC EA EB EC : Cat}
    (Pu : Functor DB DA) (Pv : Functor DC DB) (P : Functor DC DA) (hP : P = Functor.compCat Pv Pu)
    (Su : Functor IB IA) (Sv : Functor IC IB) (S : Functor IC IA) (hS : S = Functor.compCat Sv Su)
    (Qu : Functor EB EA) (Qv : Functor EC EB) (Q : Functor EC EA) (hQ : Q = Functor.compCat Qv Qu)
    (φA : Functor DA IA) (φB : Functor DB IB) (φC : Functor DC IC)
    (hA : Functor IA EA) (hB : Functor IB EB) (hC : Functor IC EC) (X : DC.Obj)
    (au : IA.Hom (φA.obj (Pu.obj (Pv.obj X))) (Su.obj (φB.obj (Pv.obj X))))
    (av : IB.Hom (φB.obj (Pv.obj X)) (Sv.obj (φC.obj X)))
    (bu : NatTrans (Functor.compCat Su hA) (Functor.compCat hB Qu))
    (bv : EB.Hom (hB.obj (Sv.obj (φC.obj X))) (Qv.obj (hC.obj (φC.obj X))))
    (a : IA.Hom (φA.obj (P.obj X)) (S.obj (φC.obj X)))
    (b : EA.Hom (hA.obj (S.obj (φC.obj X))) (Q.obj (hC.obj (φC.obj X))))
    (ha : a = (congrArg (fun F => φA.obj (F.obj X)) hP ▸
        congrArg (fun F => F.obj (φC.obj X)) hS ▸ IA.comp au (Su.map av)))
    (hb : b = (congrArg (fun F => hA.obj (F.obj (φC.obj X))) hS ▸
        congrArg (fun F => F.obj (hC.obj (φC.obj X))) hQ ▸
          EA.comp (bu.app (Sv.obj (φC.obj X))) (Qu.map bv))) :
    EA.comp (hA.map a) b = (congrArg (fun F => hA.obj (φA.obj (F.obj X))) hP ▸
        congrArg (fun F => F.obj (hC.obj (φC.obj X))) hQ ▸
          EA.comp (EA.comp (hA.map au) (bu.app (φB.obj (Pv.obj X))))
            (Qu.map (EB.comp (hB.map av) bv))) := by
  subst hP hS hQ
  subst ha hb
  show EA.comp (hA.map (IA.comp au (Su.map av))) (EA.comp (bu.app (Sv.obj (φC.obj X))) (Qu.map bv))
    = EA.comp (EA.comp (hA.map au) (bu.app (φB.obj (Pv.obj X)))) (Qu.map (EB.comp (hB.map av) bv))
  have hn : EA.comp (hA.map (Su.map av)) (bu.app (Sv.obj (φC.obj X))) =
    EA.comp (bu.app (φB.obj (Pv.obj X))) (Qu.map (hB.map av)) := bu.naturality av
  have e1 : hA.map (IA.comp au (Su.map av)) = EA.comp (hA.map au) (hA.map (Su.map av)) :=
    hA.map_comp _ _
  have e2 : Qu.map (EB.comp (hB.map av) bv) = EA.comp (Qu.map (hB.map av)) (Qu.map bv) :=
    Qu.map_comp _ _
  rw [e1, e2]
  refine (EA.comp_assoc _ _ _).trans (Eq.trans ?_ (EA.comp_assoc _ _ _).symm)
  refine congrArg (EA.comp (hA.map au)) ?_
  exact (EA.comp_assoc _ _ _).symm.trans ((congrArg (fun t => EA.comp t (Qu.map bv)) hn).trans
    (EA.comp_assoc _ _ _))

def glueIso {DA DB IA IB EA EB : Cat} (P : Functor DB DA) (S : Functor IB IA) (Q : Functor EB EA)
    (φA : Functor DA IA) (φB : Functor DB IB) (hA : Functor IA EA) (hB : Functor IB EB)
    (a : NatIso (Functor.compCat P φA) (Functor.compCat φB S))
    (b : NatIso (Functor.compCat S hA) (Functor.compCat hB Q)) :
    NatIso (Functor.compCat P (Functor.compCat φA hA)) (Functor.compCat (Functor.compCat φB hB) Q) where
  hom := ⟨fun X => EA.comp (hA.map (a.hom.app X)) (b.hom.app (φB.obj X)), fun {X Y} f => by
    have h1 : IA.comp (φA.map (P.map f)) (a.hom.app Y) = IA.comp (a.hom.app X) (S.map (φB.map f)) :=
      a.hom.naturality f
    have h2 : EA.comp (hA.map (S.map (φB.map f))) (b.hom.app (φB.obj Y)) =
      EA.comp (b.hom.app (φB.obj X)) (Q.map (hB.map (φB.map f))) := b.hom.naturality (φB.map f)
    show EA.comp (hA.map (φA.map (P.map f))) (EA.comp (hA.map (a.hom.app Y)) (b.hom.app (φB.obj Y)))
      = EA.comp (EA.comp (hA.map (a.hom.app X)) (b.hom.app (φB.obj X))) (Q.map (hB.map (φB.map f)))
    refine (EA.comp_assoc _ _ _).symm.trans ?_
    exact (congrArg (fun t => EA.comp t (b.hom.app (φB.obj Y)))
        ((hA.map_comp _ _).symm.trans ((congrArg hA.map h1).trans (hA.map_comp _ _)))).trans
          ((EA.comp_assoc _ _ _).trans ((congrArg (EA.comp (hA.map (a.hom.app X))) h2).trans
            (EA.comp_assoc _ _ _).symm))⟩
  inv := ⟨fun X => EA.comp (b.inv.app (φB.obj X)) (hA.map (a.inv.app X)), fun {X Y} f => by
    have h1 : IA.comp (S.map (φB.map f)) (a.inv.app Y) = IA.comp (a.inv.app X) (φA.map (P.map f)) :=
      a.inv.naturality f
    have h2 : EA.comp (Q.map (hB.map (φB.map f))) (b.inv.app (φB.obj Y)) =
      EA.comp (b.inv.app (φB.obj X)) (hA.map (S.map (φB.map f))) := b.inv.naturality (φB.map f)
    show EA.comp (Q.map (hB.map (φB.map f))) (EA.comp (b.inv.app (φB.obj Y)) (hA.map (a.inv.app Y)))
      = EA.comp (EA.comp (b.inv.app (φB.obj X)) (hA.map (a.inv.app X))) (hA.map (φA.map (P.map f)))
    refine (EA.comp_assoc _ _ _).symm.trans ((congrArg (fun t => EA.comp t (hA.map (a.inv.app Y)))
      h2).trans ((EA.comp_assoc _ _ _).trans (Eq.trans ?_ (EA.comp_assoc _ _ _).symm)))
    exact congrArg (fun t => EA.comp (b.inv.app (φB.obj X)) t)
      ((hA.map_comp _ _).symm.trans ((congrArg hA.map h1).trans (hA.map_comp _ _)))⟩
  hom_inv := fun X => by
    have h1 : IA.comp (a.hom.app X) (a.inv.app X) = IA.id (φA.obj (P.obj X)) := a.hom_inv X
    have h2 : EA.comp (b.hom.app (φB.obj X)) (b.inv.app (φB.obj X)) =
      EA.id (hA.obj (S.obj (φB.obj X))) := b.hom_inv (φB.obj X)
    show EA.comp (EA.comp (hA.map (a.hom.app X)) (b.hom.app (φB.obj X)))
      (EA.comp (b.inv.app (φB.obj X)) (hA.map (a.inv.app X))) = EA.id (hA.obj (φA.obj (P.obj X)))
    refine (EA.comp_assoc _ _ _).trans ?_
    refine (congrArg (EA.comp (hA.map (a.hom.app X))) ((EA.comp_assoc _ _ _).symm.trans
      ((congrArg (fun t => EA.comp t (hA.map (a.inv.app X))) h2).trans (EA.id_comp _)))).trans ?_
    exact (hA.map_comp _ _).symm.trans ((congrArg hA.map h1).trans (hA.map_id _))
  inv_hom := fun X => by
    have h1 : IA.comp (a.inv.app X) (a.hom.app X) = IA.id (S.obj (φB.obj X)) := a.inv_hom X
    have h2 : EA.comp (b.inv.app (φB.obj X)) (b.hom.app (φB.obj X)) =
      EA.id (Q.obj (hB.obj (φB.obj X))) := b.inv_hom (φB.obj X)
    show EA.comp (EA.comp (b.inv.app (φB.obj X)) (hA.map (a.inv.app X)))
      (EA.comp (hA.map (a.hom.app X)) (b.hom.app (φB.obj X))) = EA.id (Q.obj (hB.obj (φB.obj X)))
    refine (EA.comp_assoc _ _ _).trans ?_
    refine (congrArg (EA.comp (b.inv.app (φB.obj X))) ((EA.comp_assoc _ _ _).symm.trans
      ((congrArg (fun t => EA.comp t (b.hom.app (φB.obj X))) ((hA.map_comp _ _).symm.trans
        ((congrArg hA.map h1).trans (hA.map_id _)))).trans (EA.id_comp _)))).trans ?_
    exact h2

def glue (D E : Prederivator) (I : Cat) (Φ : PrederivatorMor D (shiftPrederivator E I))
    (L : PointwiseHolim E I) : PrederivatorMor D E where
  comp := fun J => Functor.compCat (Φ.comp J) (L.holim J)
  comm := fun {A B} u => glueIso (D.pull u) ((shiftPrederivator E I).pull u) (E.pull u)
    (Φ.comp A) (Φ.comp B) (L.holim A) (L.holim B) (Φ.comm u) (L.bcIso u)
  comm_id := fun A X => by
    have h1 : HEq ((Φ.comm (Functor.idCat A)).hom.app X)
        (((shiftPrederivator E I).cat A).id ((Φ.comp A).obj X)) := by
      rw [Φ.comm_id A X]
      repeat first | exact HEq.rfl | apply rh
    have h2 : HEq ((L.bcIso (Functor.idCat A)).hom.app ((Φ.comp A).obj X))
        ((E.cat A).id ((L.holim A).obj ((Φ.comp A).obj X))) := by
      rw [L.bc_id A ((Φ.comp A).obj X)]
      repeat first | exact HEq.rfl | apply rh
    apply eq_of_heq
    refine HEq.trans (glue_id _ (D.pull_id A) _
      ((shiftPrederivator E I).pull_id A) _ (E.pull_id A) (Φ.comp A) (L.holim A) X _ _ h1 h2) ?_
    apply HEq.symm
    repeat first | exact HEq.rfl | apply rh
  comm_comp := fun {A B C} u v X => glue_comp _ _ _ (D.pull_comp u v)
    _ _ _ ((shiftPrederivator E I).pull_comp u v) _ _ _ (E.pull_comp u v)
    (Φ.comp A) (Φ.comp B) (Φ.comp C) (L.holim A) (L.holim B) (L.holim C) X
    ((Φ.comm u).hom.app ((D.pull v).obj X)) ((Φ.comm v).hom.app X) (L.bcIso u).hom
    ((L.bcIso v).hom.app ((Φ.comp C).obj X)) _ _
    (Φ.comm_comp u v X) (L.bc_comp u v ((Φ.comp C).obj X))

def Disc (T : Type) : Cat where
  Obj := T
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def constP (C : Cat) : Prederivator where
  cat := fun _ => C
  pull := fun _ => Functor.idCat C
  pull_id := fun _ => rfl
  pull_comp := fun _ _ => rfl

def cst (b : Bool) : Functor (Disc Unit) (Disc Bool) where
  obj := fun _ => b
  map := fun _ => ⟨rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def e2u : Functor (Disc Empty) (Disc Unit) where
  obj := fun _ => ()
  map := fun _ => ⟨rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

open Classical in
theorem p3b : ∃ (D E : Prederivator) (Gcomp : ∀ J : Cat, Functor (D.cat J) (E.cat J)),
      ¬ ∃ G : PrederivatorMor D E, ∀ J : Cat, G.comp J = Gcomp J := by
  refine ⟨constP (Disc Unit), constP (Disc Bool),
    fun J => cst (if Nonempty J.Obj then true else false), ?_⟩
  intro ⟨G, hG⟩
  have h := ((G.comm e2u).hom.app ()).down
  have h' : (G.comp (Disc Empty)).obj () = (G.comp (Disc Unit)).obj () := h
  rw [hG, hG] at h'
  have h1 : (if Nonempty (Disc Empty).Obj then true else false) =
    (if Nonempty (Disc Unit).Obj then true else false) := h'
  rw [if_neg (fun ⟨x⟩ => Empty.elim x), if_pos ⟨()⟩] at h1
  cases h1

def b2u : Functor BZ2 (Disc Unit) where
  obj := fun _ => ()
  map := fun _ => ⟨rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def bi (b : Bool) : Iso BZ2 PUnit.unit PUnit.unit :=
  ⟨b, b, by cases b <;> rfl, by cases b <;> rfl⟩

theorem p1b : ∃ (C D : Cat) (F : Functor C D),
      IsSmothering F ∧ ¬ IsFaithful F ∧
      ∃ (X : C.Obj) (α₁ α₂ : Iso C X X),
        α₁.hom ≠ α₂.hom ∧ F.map α₁.hom = D.id (F.obj X) ∧ F.map α₂.hom = D.id (F.obj X) := by
  refine ⟨BZ2, Disc Unit, b2u, ⟨?_, ?_, ?_⟩, ?_, PUnit.unit, bi false, bi true, ?_, rfl, rfl⟩
  · intro X Y f _
    exact ⟨f, (bi f).hom_inv, (bi f).inv_hom⟩
  · intro X Y g
    exact ⟨false, rfl⟩
  · intro Y
    exact ⟨PUnit.unit, rfl⟩
  · intro h
    have h1 : false = true := h (X := PUnit.unit) (Y := PUnit.unit) false true rfl
    cases h1
  · intro h
    have h1 : false = true := h
    cases h1

theorem p1a (C D E : Cat) (F : Functor C D) (H : Functor C E) (hF : IsWeaklySmothering F) :
      (∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (Iso D (F.obj X) Y)) ∧
      (∀ (X₁ X₂ : C.Obj) (φ : Iso D (F.obj X₁) (F.obj X₂)),
        ∃ α : Iso C X₁ X₂, F.map α.hom = φ.hom ∧ Nonempty (Iso E (H.obj X₁) (H.obj X₂))) := by
  obtain ⟨hc, hf, hs⟩ := hF
  refine ⟨hs, ?_⟩
  intro X₁ X₂ φ
  obtain ⟨f, h⟩ := hf φ.hom
  obtain ⟨g, h1, h2⟩ := hc f (by rw [h]; exact ⟨φ.inv, φ.hom_inv, φ.inv_hom⟩)
  exact ⟨⟨f, g, h1, h2⟩, h, ⟨⟨H.map f, H.map g, by rw [← H.map_comp, h1, H.map_id],
    by rw [← H.map_comp, h2, H.map_id]⟩⟩⟩


end OMA.S_mo_293519

theorem OMA.solution : type_of% @OMA.S_mo_293519.main := by
  exact ⟨OMA.S_mo_293519.p1a, OMA.S_mo_293519.p1b,
    fun K => ⟨OMA.S_mo_293519.smA K, OMA.S_mo_293519.smB K⟩,
    ⟨OMA.S_mo_293519.K2, OMA.S_mo_293519.smA _, OMA.S_mo_293519.nf⟩,
    ⟨OMA.S_mo_293519.K3, OMA.S_mo_293519.ne3⟩,
    fun D E I Φ L => ⟨OMA.S_mo_293519.glue D E I Φ L, fun _ => rfl⟩, OMA.S_mo_293519.p3b⟩
