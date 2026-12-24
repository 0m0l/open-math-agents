import OMAStatements.S_mo_356715
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_356715
namespace Straightening

section
variable {C D : Cat} {L : Functor C D} {R : Functor D C}
  (a : Adjunction L R) {X X' : C.Obj} {Y Y' : D.Obj}

def adj (X : C.Obj) (Y : D.Obj) : D.Hom (L.obj X) Y ≃ C.Hom X (R.obj Y) where
  toFun := a.rightAdj
  invFun := a.leftAdj
  left_inv f := by
    unfold Adjunction.leftAdj Adjunction.rightAdj
    rw [L.map_comp, D.comp_assoc, a.counit_nat, ← D.comp_assoc, a.tri_left, D.id_comp]
  right_inv f := by
    unfold Adjunction.leftAdj Adjunction.rightAdj
    rw [R.map_comp, ← C.comp_assoc, ← a.unit_nat, C.comp_assoc, a.tri_right, C.comp_id]

lemma pre (g : C.Hom X' X) (f : D.Hom (L.obj X) Y) :
    a.rightAdj (D.comp (L.map g) f) = C.comp g (a.rightAdj f) := by
  unfold Adjunction.rightAdj
  rw [R.map_comp, ← C.comp_assoc, ← a.unit_nat, C.comp_assoc]

lemma post (f : D.Hom (L.obj X) Y) (g : D.Hom Y Y') :
    a.rightAdj (D.comp f g) = C.comp (a.rightAdj f) (R.map g) := by
  unfold Adjunction.rightAdj
  rw [R.map_comp, C.comp_assoc]

lemma lp (g : C.Hom X' X) (f : C.Hom X (R.obj Y)) :
    a.leftAdj (C.comp g f) = D.comp (L.map g) (a.leftAdj f) := by
  unfold Adjunction.leftAdj
  rw [L.map_comp, D.comp_assoc]

lemma lq (f : C.Hom X (R.obj Y)) (g : D.Hom Y Y') :
    a.leftAdj (C.comp f (R.map g)) = D.comp (a.leftAdj f) g := by
  unfold Adjunction.leftAdj
  rw [L.map_comp, D.comp_assoc, a.counit_nat, D.comp_assoc]

lemma lr (f : D.Hom (L.obj X) Y) : a.leftAdj (a.rightAdj f) = f :=
  (adj a X Y).left_inv f

lemma rl (f : C.Hom X (R.obj Y)) : a.rightAdj (a.leftAdj f) = f :=
  (adj a X Y).right_inv f

lemma lext {f g : C.Hom X (R.obj Y)} (h : a.leftAdj f = a.leftAdj g) : f = g :=
  (adj a X Y).symm.injective h

lemma homExt {X Y : C.Obj} {f g : C.Hom X Y}
    (h : ∀ Z (k : C.Hom Z X), C.comp k f = C.comp k g) : f = g := by
  simpa only [C.id_comp] using h X (C.id X)

lemma pairPre (P : HasFiniteProd C) {Z T : C.Obj}
    (h : C.Hom T Z) (f : C.Hom Z X) (g : C.Hom Z X') :
    C.comp h (P.pair f g) = P.pair (C.comp h f) (C.comp h g) := by
  rw [P.pair_unique (C.comp _ _), C.comp_assoc, C.comp_assoc, P.pair_proj1, P.pair_proj2]

lemma termPre (P : HasFiniteProd C) (h : C.Hom X X') :
    C.comp h (P.toTerm X') = P.toTerm X := P.toTerm_unique _ _

include a in
lemma preserve (P : HasFiniteProd C) (Q : HasFiniteProd D) :
    Nonempty (PreservesFinProd Q P R) := by
  have t {Z} (f g : C.Hom Z (R.obj Q.term)) : f = g :=
    lext a (Q.toTerm_unique _ _)
  let b := fun (X Y : D.Obj) => a.rightAdj (Q.pair
    (a.leftAdj (P.proj1 (R.obj X) (R.obj Y))) (a.leftAdj (P.proj2 (R.obj X) (R.obj Y))))
  have b1 (X Y) : C.comp (b X Y) (R.map (Q.proj1 X Y)) = P.proj1 _ _ := by
    unfold b
    rw [← post, Q.pair_proj1, rl]
  have b2 (X Y) : C.comp (b X Y) (R.map (Q.proj2 X Y)) = P.proj2 _ _ := by
    unfold b
    rw [← post, Q.pair_proj2, rl]
  refine ⟨⟨⟨P.toTerm _, a.rightAdj (Q.toTerm _), t _ _, P.toTerm_unique _ _⟩,
    fun X Y => ⟨P.pair (R.map (Q.proj1 X Y)) (R.map (Q.proj2 X Y)), b X Y, ?_, ?_⟩,
    fun _ _ => rfl⟩⟩
  · apply lext a
    rw [Q.pair_unique (a.leftAdj (C.comp _ _)), Q.pair_unique (a.leftAdj (C.id _))]
    simp only [← lq, C.comp_assoc, b1, b2, P.pair_proj1, P.pair_proj2, C.id_comp]
  · rw [pairPre, b1, b2]
    simpa only [C.id_comp] using (P.pair_unique (C.id (P.prod (R.obj X) (R.obj Y)))).symm

end

section
variable {C D E : Cat} {L : Functor C D} {R : Functor D C}
  {F : Functor D E} {G : Functor E D}

def chain (a : Adjunction L R) (b : Adjunction F G) :
    Adjunction (functorComp L F) (functorComp G R) where
  unit X := a.rightAdj (b.unit (L.obj X))
  counit Y := b.leftAdj (a.counit (G.obj Y))
  unit_nat f := by
    simp only [functorComp, ← pre, ← post, b.unit_nat]
  counit_nat g := by
    simp only [functorComp, ← lp, ← lq, a.counit_nat]
  tri_left X := by
    dsimp only [functorComp]
    rw [← lp]
    change b.leftAdj (a.leftAdj (a.rightAdj _)) = _
    rw [lr]
    exact b.tri_left _
  tri_right Y := by
    dsimp only [functorComp]
    rw [← post]
    change a.rightAdj (b.rightAdj (b.leftAdj _)) = _
    rw [rl]
    exact a.tri_right _

def unique {K : Functor C D} (a : Adjunction L R) (b : Adjunction K R) :
    NatIso L K where
  app X := ⟨a.leftAdj (b.unit X), b.leftAdj (a.unit X),
    by rw [← lq]
       change a.leftAdj (b.rightAdj (b.leftAdj _)) = _
       rw [rl]
       exact a.tri_left _,
    by rw [← lq]
       change b.leftAdj (a.rightAdj (a.leftAdj _)) = _
       rw [rl]
       exact b.tri_left _⟩
  naturality f := by
    rw [← lp, b.unit_nat, lq]
end

section
variable {C D : Cat} {P : HasFiniteProd C} {Q : HasFiniteProd D}
  {M : ModelStructure C P} {N : ModelStructure D Q}
  {L : Functor C D} {R : Functor D C} {q : QuillenAdjunction M N L R}

lemma reflectW (e : IsQuillenEquivalence q) {X Y} (f : D.Hom X Y)
    (x : N.IsFibrant X) (y : N.IsFibrant Y) (w : M.W (R.map f)) : N.W f := by
  obtain ⟨Z,i,p,c,_,v,_⟩ := M.factor_cof_afib (M.fromInit (R.obj X))
  have z : M.IsCofibrant Z := by rwa [ModelStructure.IsCofibrant, ← M.fromInit_unique i (M.fromInit Z)]
  have u := (e z x (q.adj.leftAdj p)).mpr (by rw [rl]; exact v)
  apply N.w_two_of_three_left u
  rw [e z y, post, rl]
  exact M.w_two_of_three_comp v w

lemma brown (q : QuillenAdjunction M N L R) {X Y} (f : D.Hom X Y)
    (x : N.IsFibrant X) (y : N.IsFibrant Y) (w : N.W f) : M.W (R.map f) := by
  obtain ⟨Z,i,p,_,v,b,h⟩ := N.factor_acof_fib (Q.pair (D.id X) f)
  have h₁ : D.comp i (D.comp p (Q.proj1 X Y)) = D.id X := by
    rw [← D.comp_assoc, h, Q.pair_proj1]
  have h₂ : D.comp i (D.comp p (Q.proj2 X Y)) = f := by
    rw [← D.comp_assoc, h, Q.pair_proj2]
  have w₁ := q.right_preserves_afib _ (N.fib_comp b (N.fib_proj1_of_fib y))
    (N.w_two_of_three_left v (h₁.symm ▸ N.w_id X))
  have w₂ := q.right_preserves_afib _ (N.fib_comp b (N.fib_proj2_of_fib x))
    (N.w_two_of_three_left v (h₂.symm ▸ w))
  rw [← h₂, R.map_comp]
  exact M.w_two_of_three_comp (M.w_two_of_three_right w₁
    (by rw [← R.map_comp, h₁, R.map_id]; exact M.w_id _)) w₂

lemma wcomp {X Y Z} {f : C.Hom X Y} (g : C.Hom Y Z) (h : M.W f) :
    M.W (C.comp f g) ↔ M.W g :=
  ⟨M.w_two_of_three_left h, M.w_two_of_three_comp h⟩
end

section
variable {C D : Cat} {P : HasFiniteProd C} {Q : HasFiniteProd D}
  {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
  {S : RingObj} (A : InternalModObj S D Q)

def plus (P : HasFiniteProd C) :=
  a.rightAdj (D.comp (Q.pair
    (a.leftAdj (P.proj1 (R.obj A.obj) (R.obj A.obj)))
    (a.leftAdj (P.proj2 (R.obj A.obj) (R.obj A.obj)))) A.addMap)

lemma plusEval {Z} (h : C.Hom Z (P.prod (R.obj A.obj) (R.obj A.obj))) :
    a.leftAdj (C.comp h (plus a A P)) =
    D.comp (Q.pair (a.leftAdj (C.comp h (P.proj1 _ _)))
      (a.leftAdj (C.comp h (P.proj2 _ _)))) A.addMap := by
  unfold plus
  rw [lp, lr, ← D.comp_assoc, pairPre, lp, lp]

def zero (P : HasFiniteProd C) :=
  a.rightAdj (D.comp (Q.toTerm (L.obj P.term)) A.zeroMap)

lemma zeroEval {Z} (h : C.Hom Z P.term) :
    a.leftAdj (C.comp h (zero a A P)) = D.comp (Q.toTerm _) A.zeroMap := by
  unfold zero
  rw [lp, lr, ← D.comp_assoc, termPre]

def liftObj (P : HasFiniteProd C) : InternalModObj S C P where
  obj := R.obj A.obj
  zeroMap := zero a A P
  addMap := plus a A P
  negMap := R.map A.negMap
  smulMap r := R.map (A.smulMap r)
  add_assoc := by
    apply homExt
    intro Z h
    apply lext a
    let x := a.leftAdj (C.comp (C.comp h (P.proj1 _ _)) (P.proj1 _ _))
    let y := a.leftAdj (C.comp (C.comp h (P.proj1 _ _)) (P.proj2 _ _))
    let z := a.leftAdj (C.comp h (P.proj2 _ _))
    simpa only [prodMap, assocMap, ← C.comp_assoc, plusEval, pairPre, C.comp_id,
      P.pair_proj1, P.pair_proj2, ← D.comp_assoc, D.comp_id, Q.pair_proj1, Q.pair_proj2, x,y,z]
      using congrArg (D.comp (Q.pair (Q.pair x y) z)) A.add_assoc
  add_comm := by
    apply homExt
    intro Z h
    apply lext a
    simpa only [swapMap, ← C.comp_assoc, plusEval, pairPre, P.pair_proj1, P.pair_proj2,
      ← D.comp_assoc, Q.pair_proj1, Q.pair_proj2] using
      congrArg (D.comp (Q.pair (a.leftAdj (C.comp h (P.proj1 _ _)))
        (a.leftAdj (C.comp h (P.proj2 _ _))))) A.add_comm
  zero_add := by
    apply homExt
    intro Z h
    apply lext a
    simpa only [← C.comp_assoc, plusEval, pairPre, P.pair_proj1, P.pair_proj2, C.comp_id,
      zeroEval, ← D.comp_assoc, termPre, D.comp_id] using congrArg (D.comp (a.leftAdj h)) A.zero_add
  add_zero := by
    apply homExt
    intro Z h
    apply lext a
    simpa only [← C.comp_assoc, plusEval, pairPre, P.pair_proj1, P.pair_proj2, C.comp_id,
      zeroEval, ← D.comp_assoc, termPre, D.comp_id] using congrArg (D.comp (a.leftAdj h)) A.add_zero
  add_left_neg := by
    apply homExt
    intro Z h
    apply lext a
    simpa only [← C.comp_assoc, plusEval, pairPre, P.pair_proj1, P.pair_proj2, C.comp_id,
      zeroEval, lq, ← D.comp_assoc, termPre, D.comp_id] using congrArg (D.comp (a.leftAdj h)) A.add_left_neg
  one_smul := by rw [A.one_smul, R.map_id]
  mul_smul r s := by rw [A.mul_smul, R.map_comp]
  smul_add r := by
    apply homExt
    intro Z h
    apply lext a
    simpa only [prodMap, ← C.comp_assoc, plusEval, pairPre, P.pair_proj1, P.pair_proj2, lq,
      ← D.comp_assoc, Q.pair_proj1, Q.pair_proj2] using
      congrArg (D.comp (Q.pair (a.leftAdj (C.comp h (P.proj1 _ _)))
        (a.leftAdj (C.comp h (P.proj2 _ _))))) (A.smul_add r)
  add_smul r s := by
    apply homExt
    intro Z h
    apply lext a
    simpa only [← C.comp_assoc, plusEval, pairPre, P.pair_proj1, P.pair_proj2, lq,
      ← D.comp_assoc] using congrArg (D.comp (a.leftAdj h)) (A.add_smul r s)

def liftMap {A B : InternalModObj S D Q} (g : InternalModHom A B) (P : HasFiniteProd C) :
    InternalModHom (liftObj a A P) (liftObj a B P) where
  hom := R.map g.hom
  map_zero := by
    dsimp only [liftObj, zero]
    rw [← post, D.comp_assoc, g.map_zero]
  map_add := by
    dsimp only [liftObj]
    apply homExt
    intro Z h
    apply lext a
    simpa only [prodMap, ← C.comp_assoc, plusEval, pairPre, P.pair_proj1, P.pair_proj2, lq,
      ← D.comp_assoc, Q.pair_proj1, Q.pair_proj2] using
      congrArg (D.comp (Q.pair (a.leftAdj (C.comp h (P.proj1 _ _)))
        (a.leftAdj (C.comp h (P.proj2 _ _))))) g.map_add
  map_neg := by dsimp only [liftObj]; rw [← R.map_comp, g.map_neg, R.map_comp]
  map_smul r := by dsimp only [liftObj]; rw [← R.map_comp, g.map_smul, R.map_comp]

lemma modExt {A B : InternalModObj S C P} {f g : InternalModHom A B}
    (h : f.hom = g.hom) : f = g := by cases f; cases g; congr 1

def liftF (S : RingObj) (P : HasFiniteProd C) (Q : HasFiniteProd D) :
    Functor (internalModCat S D Q) (internalModCat S C P) where
  obj A := liftObj a A P
  map g := liftMap a g P
  map_id _ := modExt (R.map_id _)
  map_comp _ _ := modExt (R.map_comp _ _)
end

lemma spExt {C : SuspModelCat} {E F : SpectrumObj C} {f g : SpectrumHom E F}
    (h : ∀ n, f.map n = g.map n) : f = g := by
  cases f; cases g; congr 1; exact funext h

section
variable {C D : SuspModelCat} {L : Functor C.cat D.cat} {R : Functor D.cat C.cat}
  (a : Adjunction L R) (s : NatIso (functorComp C.susp L) (functorComp L D.susp))

def shift (X : C.cat.Obj) : Iso D.cat (L.obj (C.susp.obj X)) (D.susp.obj (L.obj X)) :=
  s.app X

lemma nat {X Y} (f : C.cat.Hom X Y) :
    D.cat.comp (L.map (C.susp.map f)) (shift s Y).fwd =
    D.cat.comp (shift s X).fwd (D.susp.map (L.map f)) := s.naturality f

lemma invNat {X Y} (f : C.cat.Hom X Y) :
    D.cat.comp (shift s X).bwd (L.map (C.susp.map f)) =
    D.cat.comp (D.susp.map (L.map f)) (shift s Y).bwd := by
  rw [← D.cat.comp_id (L.map _), ← (shift s Y).fwd_bwd, ← D.cat.comp_assoc (L.map _),
    nat, D.cat.comp_assoc (shift s X).fwd, ← D.cat.comp_assoc (shift s X).bwd, (shift s X).bwd_fwd,
    D.cat.id_comp]

def sl (E : SpectrumObj C) : SpectrumObj D where
  level n := L.obj (E.level n)
  bond n := D.cat.comp (shift s _).bwd (L.map (E.bond n))

def spL : Functor (spectrumCat C) (spectrumCat D) where
  obj := sl s
  map f := { map := fun n => L.map (f.map n)
             comm := fun n => by
               dsimp only [sl]
               rw [D.cat.comp_assoc, ← L.map_comp, f.comm, L.map_comp,
                 ← D.cat.comp_assoc, invNat, D.cat.comp_assoc] }
  map_id _ := spExt fun _ => L.map_id _
  map_comp _ _ := spExt fun _ => L.map_comp _ _

def rb {Y Z} (b : D.cat.Hom (D.susp.obj Y) Z) :=
  a.rightAdj (D.cat.comp (shift s (R.obj Y)).fwd (D.cat.comp (D.susp.map (a.counit Y)) b))

def sr (E : SpectrumObj D) : SpectrumObj C where
  level n := R.obj (E.level n)
  bond n := rb a s (E.bond n)

def spR : Functor (spectrumCat D) (spectrumCat C) where
  obj := sr a s
  map f := { map := fun n => R.map (f.map n)
             comm := fun n => by
               dsimp only [sr, rb]
               rw [← post, D.cat.comp_assoc, D.cat.comp_assoc, f.comm,
                 ← D.cat.comp_assoc (D.susp.map _), ← D.susp.map_comp,
                 ← a.counit_nat, D.susp.map_comp, D.cat.comp_assoc (D.susp.map _),
                 ← D.cat.comp_assoc, ← nat, D.cat.comp_assoc, pre] }
  map_id _ := spExt fun _ => R.map_id _
  map_comp _ _ := spExt fun _ => R.map_comp _ _

def spA : Adjunction (spL s) (spR a s) where
  unit E := { map := fun n => a.unit (E.level n)
              comm := fun n => by
                dsimp only [spR, spL, sr, sl, rb]
                rw [← pre, ← D.cat.comp_assoc, nat, D.cat.comp_assoc,
                  ← D.cat.comp_assoc (D.susp.map _), ← D.susp.map_comp, a.tri_left,
                  D.susp.map_id, D.cat.id_comp, ← D.cat.comp_assoc, Iso.fwd_bwd,
                  D.cat.id_comp]
                exact a.unit_nat _ }
  counit F := { map := fun n => a.counit (F.level n)
                comm := fun n => by
                  dsimp only [spR, spL, sr, sl, rb]
                  rw [D.cat.comp_assoc]
                  change D.cat.comp _ (a.leftAdj (a.rightAdj _)) = _
                  rw [lr, ← D.cat.comp_assoc, Iso.bwd_fwd, D.cat.id_comp] }
  unit_nat f := spExt fun _ => a.unit_nat _
  counit_nat f := spExt fun _ => a.counit_nat _
  tri_left _ := spExt fun _ => a.tri_left _
  tri_right _ := spExt fun _ => a.tri_right _

def twist {X Y} (i : Iso D.cat X Y) (Z : D.cat.Obj) : D.cat.Hom Y Z ≃ D.cat.Hom X Z where
  toFun := D.cat.comp i.fwd
  invFun := D.cat.comp i.bwd
  left_inv f := by rw [← D.cat.comp_assoc, i.bwd_fwd, D.cat.id_comp]
  right_inv f := by rw [← D.cat.comp_assoc, i.fwd_bwd, D.cat.id_comp]

def transLoop (X : C.cat.Obj) (Y : D.cat.Obj) :
    C.cat.Hom X (R.obj (D.loop.obj Y)) ≃ C.cat.Hom X (C.loop.obj (R.obj Y)) :=
  (adj a X _).symm.trans ((adj D.qa.adj _ Y).symm.trans
    ((twist (shift s X) Y).trans ((adj a _ Y).trans (adj C.qa.adj X _))))

lemma loopNat {X Z Y} (g : C.cat.Hom Z X) (f : C.cat.Hom X (R.obj (D.loop.obj Y))) :
    transLoop a s Z Y (C.cat.comp g f) = C.cat.comp g (transLoop a s X Y f) := by
  change C.qa.adj.rightAdj (a.rightAdj (D.cat.comp (shift s Z).fwd
    (D.qa.adj.leftAdj (a.leftAdj (C.cat.comp g f))))) = _
  rw [lp, lp, ← D.cat.comp_assoc, ← nat, D.cat.comp_assoc, pre, pre]
  rfl

lemma bondW {M : ModelStructure C.cat C.finProd} {X Y}
    (b : D.cat.Hom (D.susp.obj X) Y) :
    M.W (C.qa.adj.rightAdj (rb a s b)) ↔ M.W (R.map (D.qa.adj.rightAdj b)) := by
  let U := R.obj (D.loop.obj Y)
  let V := C.loop.obj (R.obj Y)
  let i := transLoop a s U Y (C.cat.id U)
  have hi {T} (f : C.cat.Hom T U) :
      transLoop a s T Y f = C.cat.comp f i := by
    simpa only [C.cat.comp_id] using loopNat a s f (C.cat.id U)
  obtain ⟨j,hj⟩ := (transLoop a s V Y).surjective (C.cat.id V)
  have ji := (hi j).symm.trans hj
  have ij : C.cat.comp i j = C.cat.id U := by
    apply (transLoop a s U Y).injective
    rw [hi (C.cat.comp i j), C.cat.comp_assoc, ji, C.cat.comp_id]
  have w : M.W i := M.w_iso ⟨i,j,ij,ji⟩
  have eq := hi (R.map (D.qa.adj.rightAdj b))
  change C.qa.adj.rightAdj (a.rightAdj (D.cat.comp (shift s (R.obj X)).fwd
    (D.qa.adj.leftAdj (a.leftAdj (R.map (D.qa.adj.rightAdj b)))))) = _ at eq
  have t : a.leftAdj (R.map (D.qa.adj.rightAdj b)) =
      D.cat.comp (a.counit X) (D.qa.adj.rightAdj b) := a.counit_nat _
  rw [t, lp, lr] at eq
  unfold rb
  rw [eq]
  exact ⟨M.w_two_of_three_right w, fun h => M.w_two_of_three_comp h w⟩
end

lemma extendMap {C : Cat} {P : HasFiniteProd C} {M : ModelStructure C P}
    {X Y Z} (i : C.Hom X Y) (c : M.Cof i) (w : M.W i) (z : M.IsFibrant Z)
    (f : C.Hom X Z) : ∃ g, C.comp i g = f := by
  obtain ⟨g,h,_⟩ := M.lift_acof_fib i _ f (P.toTerm Y) c w z (P.toTerm_unique _ _)
  exact ⟨g,h⟩

lemma forward {C : SuspModelCat} {E F : SpectrumObj C} (f : SpectrumHom E F)
    (w : LevelW f) (x : IsOmegaSpectrum E) (y : LevelFibrant F) : IsOmegaSpectrum F := by
  refine ⟨y, fun n => C.model.w_two_of_three_left (w n) ?_⟩
  have t := congrArg C.qa.adj.rightAdj (f.comm n)
  rw [post, pre] at t
  unfold SpectrumObj.adjBond
  rw [← t]
  exact C.model.w_two_of_three_comp (x.2 n)
    (brown C.qa _ (x.1 _) (y _) (w _))

lemma stable {C D : SuspModelCat}
    {F : Functor (spectrumCat C) (spectrumCat D)}
    {G : Functor (spectrumCat D) (spectrumCat C)}
    (a : Adjunction F G)
    (fib : ∀ X, LevelFibrant X → LevelFibrant (G.obj X))
    (pres : ∀ X, IsOmegaSpectrum X → IsOmegaSpectrum (G.obj X))
    (eq : ∀ {X Y}, LevelCofibrant X → LevelFibrant Y →
      ∀ f : SpectrumHom (F.obj X) Y, LevelW f ↔ LevelW (a.rightAdj f))
    (refl : ∀ Y, LevelFibrant Y → IsOmegaSpectrum (G.obj Y) → IsOmegaSpectrum Y)
    (T : StableSpectrumModel C) (U : StableSpectrumModel D)
    (q : QuillenAdjunction T.model U.model F G) (h : q.adj = a) :
    IsQuillenEquivalence q := by
  intro X Y x y f
  rw [h]
  obtain ⟨Z,i,p,c,w,b,_⟩ := T.model.factor_acof_fib (T.finProd.toTerm X)
  have z : T.model.IsFibrant Z := by
    unfold ModelStructure.IsFibrant
    rwa [T.finProd.toTerm_unique (T.finProd.toTerm Z) p]
  have k : T.model.IsCofibrant Z := by
    unfold ModelStructure.IsCofibrant
    rw [T.model.fromInit_unique (T.model.fromInit Z) ((spectrumCat C).comp (T.model.fromInit X) i)]
    exact T.model.cof_comp x c
  obtain ⟨g,rfl⟩ := extendMap _ (q.left_preserves_cof i c) (q.left_preserves_acof i c w) y f
  rw [pre, wcomp g (q.left_preserves_acof i c w), wcomp _ w]
  obtain ⟨B,j,d,v,l⟩ := U.level_fib_repl (F.obj Z)
  have z' := (T.fibrant_iff_omega _).mp z
  have y' := (U.fibrant_iff_omega _).mp y
  have u := (eq (T.cofibrant_implies_levelCofibrant _ k) l j).mp v
  have o := refl B l (forward (a.rightAdj j) u z' (fib B l))
  obtain ⟨m,r⟩ := U.level_acof_is_stable_acof j d v
  obtain ⟨t,rfl⟩ := extendMap _ m r y g
  rw [wcomp _ r, U.stableW_iff_levelW_of_omega t o y']
  refine Iff.trans ?_ ((eq (T.cofibrant_implies_levelCofibrant _ k) y'.1
    ((spectrumCat D).comp j t)).trans
    (T.stableW_iff_levelW_of_omega _ z' (pres _ y')).symm)
  exact ⟨fun ht n => D.model.w_two_of_three_comp (v n) (ht n),
    fun ht n => D.model.w_two_of_three_left (v n) (ht n)⟩

def trivialModel {C : Cat} (P : HasFiniteProd C) (I : C.Obj) (u : ∀ X, C.Hom I X)
    (h : ∀ {X} (f g : C.Hom I X), f = g) : ModelStructure C P where
  init := I
  fromInit := u
  fromInit_unique := h
  W _ := True
  Fib _ := True
  Cof {X Y} f := ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y
  w_id _ := trivial
  w_iso _ := trivial
  w_two_of_three_comp _ _ := trivial
  w_two_of_three_left _ _ := trivial
  w_two_of_three_right _ _ := trivial
  cof_id X := ⟨_, C.id_comp (C.id X), C.id_comp _⟩
  cof_comp := by
    rintro X Y Z f g ⟨a,b,c⟩ ⟨d,e,k⟩
    exact ⟨C.comp d a, by rw [C.comp_assoc, ← C.comp_assoc g, e, C.id_comp, b],
      by rw [C.comp_assoc, ← C.comp_assoc a, c, C.id_comp, k]⟩
  fib_id _ := trivial
  fib_comp _ _ := trivial
  fib_proj1_of_fib _ := trivial
  fib_proj2_of_fib _ := trivial
  factor_acof_fib f := ⟨_, C.id _, f, ⟨_, C.id_comp (C.id _), C.id_comp _⟩,
    trivial, trivial, C.id_comp _⟩
  factor_cof_afib f := ⟨_, C.id _, f, ⟨_, C.id_comp (C.id _), C.id_comp _⟩,
    trivial, trivial, C.id_comp _⟩
  lift_acof_fib := by
    rintro A B X Y i p f g ⟨j,l,r⟩ _ _ e
    exact ⟨C.comp j f, by rw [← C.comp_assoc, l, C.id_comp],
      by rw [C.comp_assoc, e, ← C.comp_assoc, r, C.id_comp]⟩

inductive Code where
  | empty
  | point
  | num
  | pair (x y : Code)

structure Dot where

def val : Code → Type
  | .empty => Empty
  | .point => Dot
  | .num => Int
  | .pair x y => val x × val y

def sets : Cat where
  Obj := Code
  Hom X Y := val X → val Y
  id _ x := x
  comp f g x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def products : HasFiniteProd sets where
  term := Code.point
  toTerm _ _ := Dot.mk
  toTerm_unique _ _ := funext fun _ => rfl
  prod := Code.pair
  proj1 _ _ x := x.1
  proj2 _ _ x := x.2
  pair f g x := (f x,g x)
  pair_proj1 _ _ := rfl
  pair_proj2 _ _ := rfl
  pair_unique _ := rfl

def base := trivialModel products Code.empty (fun _ x => Empty.elim x)
  (fun _ _ => funext fun x => Empty.elim x)

def ident : Functor sets sets := ⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

def demo : SuspModelCat where
  cat := sets
  finProd := products
  model := base
  susp := ident
  loop := ident
  qa := ⟨⟨sets.id, sets.id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ h => h, fun h => h, fun h => h⟩

abbrev ModObj := InternalModObj intRing sets products

def integers : ModObj where
  obj := Code.num
  zeroMap _ := (0 : Int)
  addMap := Function.uncurry Int.add
  negMap := Int.neg
  smulMap := Int.mul
  add_assoc := funext fun (x : (Int × Int) × Int) => Int.add_assoc x.1.1 x.1.2 x.2
  add_comm := funext fun (x : Int × Int) => Int.add_comm x.2 x.1
  zero_add := funext Int.zero_add
  add_zero := funext Int.add_zero
  add_left_neg := funext Int.add_left_neg
  one_smul := funext Int.one_mul
  mul_smul r s := funext (Int.mul_assoc r s)
  smul_add r := funext fun (x : Int × Int) => Int.mul_add r x.1 x.2
  add_smul r s := funext (Int.add_mul r s)

def pt : ModObj :=
  ⟨Code.point, fun _ => Dot.mk, fun _ => Dot.mk, fun _ => Dot.mk, fun _ _ => Dot.mk,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

def duo {A B : Type} (f : A × A → A) (g : B × B → B) (x : (A × B) × (A × B)) :=
  (f (x.1.1,x.2.1), g (x.1.2,x.2.2))

def mpair (A B : ModObj) : ModObj where
  obj := Code.pair A.obj B.obj
  zeroMap x := (A.zeroMap x, B.zeroMap x)
  addMap := duo A.addMap B.addMap
  negMap := Prod.map A.negMap B.negMap
  smulMap r := Prod.map (A.smulMap r) (B.smulMap r)
  add_assoc := funext fun x => Prod.ext
    (congrFun A.add_assoc ((x.1.1.1,x.1.2.1),x.2.1))
    (congrFun B.add_assoc ((x.1.1.2,x.1.2.2),x.2.2))
  add_comm := funext fun x => Prod.ext
    (congrFun A.add_comm (x.1.1,x.2.1)) (congrFun B.add_comm (x.1.2,x.2.2))
  zero_add := funext fun x => Prod.ext (congrFun A.zero_add x.1) (congrFun B.zero_add x.2)
  add_zero := funext fun x => Prod.ext (congrFun A.add_zero x.1) (congrFun B.add_zero x.2)
  add_left_neg := funext fun x => Prod.ext (congrFun A.add_left_neg x.1) (congrFun B.add_left_neg x.2)
  one_smul := funext fun x => Prod.ext (congrFun A.one_smul x.1) (congrFun B.one_smul x.2)
  mul_smul r s := funext fun x => Prod.ext
    (congrFun (A.mul_smul r s) x.1) (congrFun (B.mul_smul r s) x.2)
  smul_add r := funext fun x => Prod.ext
    (congrFun (A.smul_add r) (x.1.1,x.2.1)) (congrFun (B.smul_add r) (x.1.2,x.2.2))
  add_smul r s := funext fun x => Prod.ext
    (congrFun (A.add_smul r s) x.1) (congrFun (B.add_smul r s) x.2)

def modProd : HasFiniteProd (internalModCat intRing sets products) where
  term := pt
  toTerm _ := ⟨fun _ => Dot.mk, rfl, rfl, rfl, fun _ => rfl⟩
  toTerm_unique _ _ := modExt (funext fun _ => rfl)
  prod := mpair
  proj1 _ _ := ⟨Prod.fst, rfl, rfl, rfl, fun _ => rfl⟩
  proj2 _ _ := ⟨Prod.snd, rfl, rfl, rfl, fun _ => rfl⟩
  pair f g := ⟨products.pair f.hom g.hom,
    funext fun x => Prod.ext (congrFun f.map_zero x) (congrFun g.map_zero x),
    funext fun x => Prod.ext (congrFun f.map_add x) (congrFun g.map_add x),
    funext fun x => Prod.ext (congrFun f.map_neg x) (congrFun g.map_neg x),
    fun r => funext fun x => Prod.ext (congrFun (f.map_smul r) x) (congrFun (g.map_smul r) x)⟩
  pair_proj1 _ _ := modExt rfl
  pair_proj2 _ _ := modExt rfl
  pair_unique _ := modExt rfl

def origin (A : ModObj) : InternalModHom pt A where
  hom := A.zeroMap
  map_zero := rfl
  map_add := funext fun _ => (congrFun A.zero_add (A.zeroMap Dot.mk)).symm
  map_neg := by
    let z := A.zeroMap Dot.mk
    exact funext fun _ => (congrFun A.add_left_neg z).symm.trans (congrFun A.add_zero (A.negMap z))
  map_smul r := by
    let z := A.zeroMap Dot.mk
    let y := A.smulMap r z
    have e : y = A.addMap (y,y) :=
      (congrArg (A.smulMap r) (congrFun A.zero_add z).symm).trans (congrFun (A.smul_add r) (z,z))
    have l : A.addMap (A.negMap y,y) = z := congrFun A.add_left_neg y
    have t : A.addMap (A.addMap (A.negMap y,y),y) =
        A.addMap (A.negMap y,A.addMap (y,y)) := congrFun A.add_assoc ((A.negMap y,y),y)
    rw [← e, l] at t
    exact funext fun _ => t.symm.trans (congrFun A.zero_add y)

def transferred : TransferredModModel intRing base where
  finProd := modProd
  model := trivialModel modProd pt origin (by
    intro X f g
    apply modExt
    exact f.map_zero.trans g.map_zero.symm)
  w_iff _ := Iff.rfl
  fib_iff _ := Iff.rfl
  fibrant_iff _ := Iff.rfl

def constant (X : Code) : SpectrumObj demo := ⟨fun _ => X, fun _ => sets.id X⟩

def spProd : HasFiniteProd (spectrumCat demo) where
  term := constant .point
  toTerm _ := ⟨fun _ _ => Dot.mk, fun _ => rfl⟩
  toTerm_unique _ _ := spExt fun _ => funext fun _ => rfl
  prod X Y := ⟨fun n => Code.pair (X.level n) (Y.level n),
    fun n => Prod.map (X.bond n) (Y.bond n)⟩
  proj1 _ _ := ⟨fun _ => Prod.fst, fun _ => rfl⟩
  proj2 _ _ := ⟨fun _ => Prod.snd, fun _ => rfl⟩
  pair f g := ⟨fun n => products.pair (f.map n) (g.map n),
    fun n => funext fun x => Prod.ext (congrFun (f.comm n) x) (congrFun (g.comm n) x)⟩
  pair_proj1 _ _ := spExt fun _ => rfl
  pair_proj2 _ _ := spExt fun _ => rfl
  pair_unique _ := spExt fun _ => rfl

def spModel := trivialModel spProd (constant .empty)
  (fun _ => ⟨fun _ x => Empty.elim x, fun _ => funext fun x => Empty.elim x⟩)
  (fun _ _ => spExt fun _ => funext fun x => Empty.elim x)

def realization : StableSpectrumModel demo where
  finProd := spProd
  model := spModel
  levelW_implies_stableW _ _ := trivial
  stableW_iff_levelW_of_omega _ _ _ := ⟨fun _ _ => trivial, fun _ => trivial⟩
  fibrant_iff_omega _ := ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun _ => trivial⟩
  cofibrant_implies_levelCofibrant E h := by
    obtain ⟨g,l,r⟩ := h
    intro n
    exact ⟨g.map n, congrArg (fun f : SpectrumHom (constant .empty) (constant .empty) => f.map n) l,
      congrArg (fun f : SpectrumHom E E => f.map n) r⟩
  level_acof_is_stable_acof := by
    intro E F f h _
    let g := fun n => Classical.choose (h n)
    have l := fun n => (Classical.choose_spec (h n)).1
    have r := fun n => (Classical.choose_spec (h n)).2
    have comm (n) : sets.comp (F.bond n) (g (n+1)) = sets.comp (g n) (E.bond n) := by
      apply funext
      intro x
      exact (congrArg (fun y => g (n+1) (F.bond n y)) (congrFun (r n) x).symm).trans
        ((congrArg (g (n+1)) (congrFun (f.comm n) (g n x)).symm).trans
          (congrFun (l (n+1)) (E.bond n (g n x))))
    exact ⟨⟨⟨g,comm⟩, spExt l, spExt r⟩, trivial⟩
  level_fib_repl E := ⟨E, (spectrumCat demo).id E, fun _ => base.cof_id _,
    fun _ => trivial, fun _ => trivial⟩

end Straightening
open Straightening

theorem OMA.solution : type_of% @OMA.S_mo_356715.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D P Q M N L R q S
    refine ⟨preserve q.adj P Q, fun _ =>
      ⟨liftF q.adj S P Q, fun _ => rfl, fun _ => rfl, ?_⟩⟩
    intro T U F a c w k
    let b : QuillenAdjunction T.model U.model F (liftF q.adj S P Q) :=
      { adj := a
        left_preserves_cof := c
        left_preserves_acof := w
        left_preserves_cofibrant := k
        right_preserves_fib := fun p h => (T.fib_iff _).mpr
          (q.right_preserves_fib _ ((U.fib_iff p).mp h))
        right_preserves_afib := fun p h v => (T.w_iff _).mpr
          (q.right_preserves_afib _ ((U.fib_iff p).mp h) ((U.w_iff p).mp v))
        right_preserves_fibrant := fun h => (T.fibrant_iff _).mpr
          (q.right_preserves_fibrant ((U.fibrant_iff _).mp h)) }
    refine ⟨b, rfl, ?_, ?_, ?_⟩
    · intro I J i j
      exact ⟨unique (chain i a) (chain q.adj j)⟩
    · intro e A B g x y v
      exact (U.w_iff g).mpr (reflectW e g.hom ((U.fibrant_iff A).mp x)
        ((U.fibrant_iff B).mp y) ((T.w_iff _).mp v))
    · intro e h A B x y f
      obtain ⟨u,v⟩ := h A x
      refine (U.w_iff f).trans (Iff.trans ?_ (T.w_iff (b.adj.rightAdj f)).symm)
      rw [← wcomp f.hom v, e u ((U.fibrant_iff B).mp y), post]
      change M.W (C.comp (q.adj.rightAdj (q.adj.leftAdj (a.unit A).hom)) (R.map f.hom)) ↔ _
      exact iff_of_eq (congrArg (fun t => M.W (C.comp t (R.map f.hom))) (rl q.adj (a.unit A).hom))
  · intro C D L R q s
    have fib (X : SpectrumObj D) (x : LevelFibrant X) :
        LevelFibrant ((spR q.adj s).obj X) := fun n => q.right_preserves_fibrant (x n)
    have pres (X : SpectrumObj D) (x : IsOmegaSpectrum X) :
        IsOmegaSpectrum ((spR q.adj s).obj X) :=
      ⟨fib X x.1, fun n => (bondW q.adj s (X.bond n)).mpr
        (brown q _ (x.1 n) (D.qa.right_preserves_fibrant (x.1 _)) (x.2 n))⟩
    refine ⟨spL s, spR q.adj s, spA q.adj s,
      fun p h n => q.right_preserves_fib _ (h n),
      fun p h v n => q.right_preserves_afib _ (h n) (v n), pres, ?_⟩
    intro e
    have eq {X : SpectrumObj C} {Y : SpectrumObj D} (x : LevelCofibrant X)
        (y : LevelFibrant Y) (f : SpectrumHom ((spL s).obj X) Y) :
        LevelW f ↔ LevelW ((spA q.adj s).rightAdj f) :=
      forall_congr' fun n => e (x n) (y n) (f.map n)
    have back (X : SpectrumObj D) (x : LevelFibrant X)
        (v : IsOmegaSpectrum ((spR q.adj s).obj X)) : IsOmegaSpectrum X :=
      ⟨x, fun n => reflectW e _ (x n) (D.qa.right_preserves_fibrant (x _))
        ((bondW q.adj s (X.bond n)).mp (v.2 n))⟩
    exact ⟨eq, back, stable _ fib pres eq back⟩
  · have ne : (fun _ : Dot => (0 : Int)) ≠ (fun _ : Dot => (1 : Int)) :=
      fun h => (by decide : (0 : Int) ≠ 1) (congrFun h Dot.mk)
    exact ⟨demo, transferred, realization, integers, fun _ => (0 : Int), fun _ => (1 : Int),
      constant .num, ne, ⟨fun _ => trivial, fun _ => trivial⟩,
      fun _ => (0 : Int), fun _ => (1 : Int), ne⟩
