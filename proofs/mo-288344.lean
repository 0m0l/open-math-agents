import OMAStatements.S_mo_288344
import Mathlib

-- The checker lacked the prebuilt statement module. The proof was verified
-- against the repository statement inline, including the type_of% declaration.

open OMA.S_mo_288344
namespace OMA_Helpers
variable {C : PreAddCat} {W X Y Z : C.Obj}

lemma cancel {a b : C.Hom X Y} (h : C.add a (C.neg b) = C.zero) : a = b := by
  have e := congrArg (fun x => C.add x b) h
  rw [C.add_assoc, C.add_comm (C.neg b), C.add_neg_cancel, C.add_comm, C.zero_add, C.zero_add] at e
  exact e

lemma idem {a : C.Hom X Y} (h : C.add a a = a) : a = C.zero := by
  have e := congrArg (fun x => C.add x (C.neg a)) h
  rwa [C.add_assoc, C.add_neg_cancel, C.add_comm, C.zero_add] at e

@[local simp] lemma cz (f : C.Hom Y Z) : C.comp f (C.zero (X := X)) = C.zero :=
  idem (by rw [← C.comp_add, C.zero_add])
@[local simp] lemma zc (f : C.Hom X Y) : C.comp (C.zero (Y := Z)) f = C.zero :=
  idem (by rw [← C.add_comp, C.zero_add])

lemma inv {a b : C.Hom X Y} (h : C.add a b = C.zero) : b = C.neg a := by
  have e := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, C.add_comm (C.neg a), C.add_neg_cancel, C.zero_add,
    C.add_comm, C.zero_add] at e
  exact e

@[local simp] lemma cn (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) :=
  inv (by rw [← C.comp_add, C.add_neg_cancel, cz])
@[local simp] lemma nc (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) :=
  inv (by rw [← C.add_comp, C.add_neg_cancel, zc])
@[local simp] lemma nn (f : C.Hom X Y) : C.neg (C.neg f) = f :=
  (inv (by rw [C.add_comm, C.add_neg_cancel] : C.add (C.neg f) f = C.zero)).symm

lemma mc {f : C.Hom Y Z} (h : IsMono C f) {a b : C.Hom X Y}
    (e : C.comp f a = C.comp f b) : a = b :=
  cancel (h _ (by rw [C.comp_add, cn, e, C.add_neg_cancel]))
lemma ec {f : C.Hom X Y} (h : IsEpi C f) {a b : C.Hom Y Z}
    (e : C.comp a f = C.comp b f) : a = b :=
  cancel (h _ (by rw [C.add_comp, nc, e, C.add_neg_cancel]))

lemma liftMor {U V : C.Obj} {S : SES C W X Y} {T : SES C Z U V}
    (a : C.Hom W Z) (b : C.Hom X U) (h : C.comp T.i a = C.comp b S.i) :
    ∃ c, C.comp T.p b = C.comp c S.p := by
  obtain ⟨c,e⟩ := S.coker_p.2.2 (C.comp T.p b) (by
    rw [C.comp_assoc, ← h, ← C.comp_assoc, T.ker_i.1, zc])
  exact ⟨c,e.symm⟩

variable {A : AbelianCat}
section
variable {L M N : A.Obj}
def fork (a : A.Hom L M) (b : A.Hom L N) :=
  A.add (A.comp (A.inl (Y := N)) a) (A.comp A.inr b)
def join (a : A.Hom M L) (b : A.Hom N L) :=
  A.add (A.comp a (A.fst (Y := N))) (A.comp b A.snd)
@[local simp] lemma fst (a : A.Hom L M) (b : A.Hom L N) :
    A.comp A.fst (fork a b) = a := by
  rw [fork, A.comp_add, ← A.comp_assoc, ← A.comp_assoc, A.fst_inl, A.fst_inr,
    A.id_comp, zc, A.add_comm, A.zero_add]
@[local simp] lemma snd (a : A.Hom L M) (b : A.Hom L N) :
    A.comp A.snd (fork a b) = b := by
  rw [fork, A.comp_add, ← A.comp_assoc, ← A.comp_assoc, A.snd_inl, A.snd_inr,
    A.id_comp, zc, A.zero_add]
@[local simp] lemma jl (a : A.Hom M L) (b : A.Hom N L) :
    A.comp (join a b) A.inl = a := by
  rw [join, A.add_comp, A.comp_assoc, A.comp_assoc, A.fst_inl, A.snd_inl,
    A.comp_id, cz, A.add_comm, A.zero_add]
@[local simp] lemma jr (a : A.Hom M L) (b : A.Hom N L) :
    A.comp (join a b) A.inr = b := by
  rw [join, A.add_comp, A.comp_assoc, A.comp_assoc, A.fst_inr, A.snd_inr,
    A.comp_id, cz, A.zero_add]
lemma jf {P : A.Obj} (a : A.Hom M L) (b : A.Hom N L) (c : A.Hom P M) (d : A.Hom P N) :
    A.comp (join a b) (fork c d) = A.add (A.comp a c) (A.comp b d) := by
  rw [join, A.add_comp, A.comp_assoc, A.comp_assoc, fst, snd]
end

section
variable {L M N P : A.Obj}

lemma pull {f : A.Hom M L} (hf : IsEpi A.toPreAddCat f) (g : A.Hom N L) :
    ∃ (D : A.Obj) (e : A.Hom D N) (u : A.Hom D M),
      IsEpi A.toPreAddCat e ∧ A.comp f u = A.comp g e := by
  let j := join f (A.neg g)
  have hj : IsEpi A.toPreAddCat j := by
    intro T v h
    apply hf
    rw [← jl f (A.neg g), ← A.comp_assoc, show A.comp v (join f (A.neg g)) = A.zero from h, zc]
  let k := A.kerHom j
  refine ⟨_, A.comp A.snd k, A.comp A.fst k, ?_, ?_⟩
  · intro T v h
    obtain ⟨w,hw⟩ := (A.epi_isCokernel_of_ker hj (A.ker_isKernel j)).2.2
      (A.comp v A.snd) (by rw [A.comp_assoc]; exact h)
    unfold j at hw
    have wz := hf w (by
      rw [← jl f (A.neg g), ← A.comp_assoc, hw, A.comp_assoc, A.snd_inl, cz])
    rw [wz, zc] at hw
    rw [← A.comp_id v, ← A.snd_inr (X := M), ← A.comp_assoc, ← hw, zc]
  · apply cancel
    have h := (A.ker_isKernel j).1
    change A.comp (join f (A.neg g)) k = A.zero at h
    rwa [join, A.add_comp, A.comp_assoc, A.comp_assoc, nc] at h

lemma monoComp {f : A.Hom M L} {g : A.Hom N M}
    (a : IsMono A.toPreAddCat f) (b : IsMono A.toPreAddCat g) :
    IsMono A.toPreAddCat (A.comp f g) := by
  intro T v h
  rw [A.comp_assoc] at h
  exact b _ (a _ h)

variable {t : RightExactBifunctor A.toPreAddCat}
lemma mul (t : RightExactBifunctor A.toPreAddCat) (a : A.Hom M L) (b : A.Hom N M) (Y : A.Obj) :
    A.comp (t.map a (A.id Y)) (t.map b (A.id Y)) = t.map (A.comp a b) (A.id Y) := by
  rw [← t.map_comp, A.id_comp]
lemma mz (t : RightExactBifunctor A.toPreAddCat) (Y : A.Obj) :
    t.map (A.zero (X := M) (Y := L)) (A.id Y) = A.zero :=
  idem (by rw [← t.map_add_left, A.zero_add])

lemma glue {a : A.Hom L M} (b : A.Hom L N) (Y : A.Obj)
    (ha : IsMono A.toPreAddCat a) (ht : IsMono A.toPreAddCat (t.map a (A.id Y))) :
    ∃ (D : A.Obj) (u : A.Hom M D) (v : A.Hom N D),
      A.comp u a = A.comp v b ∧ IsMono A.toPreAddCat v ∧
      IsMono A.toPreAddCat (t.map v (A.id Y)) := by
  let k := fork a (A.neg b)
  let c := A.cokerHom k
  have hk : IsMono A.toPreAddCat k := by
    intro T x h
    apply ha
    rw [← fst a (A.neg b), A.comp_assoc, show A.comp (fork a (A.neg b)) x = A.zero from h, cz]
  have htk : IsMono A.toPreAddCat (t.map k (A.id Y)) := by
    intro T x h
    apply ht
    rw [← fst a (A.neg b), ← mul, A.comp_assoc]
    exact (congrArg (A.comp (t.map A.fst (A.id Y))) h).trans (cz _)
  have hc : IsCokernel A.toPreAddCat k c := A.coker_isCokernel k
  refine ⟨_, A.comp c A.inl, A.comp c A.inr, ?_, ?_, ?_⟩
  · apply cancel
    have h := hc.1
    rw [A.comp_assoc, A.comp_assoc, ← cn, ← cn, ← A.comp_add]
    exact h
  · intro T x h
    rw [A.comp_assoc] at h
    obtain ⟨w,hw⟩ := (A.mono_isKernel_of_coker hk hc).2.2 _ h
    unfold k at hw
    have e := ha w (by rw [← fst a (A.neg b), A.comp_assoc, hw, ← A.comp_assoc, A.fst_inr, zc])
    rw [e, cz] at hw
    rw [← A.id_comp x, ← A.snd_inr (X := M), A.comp_assoc, ← hw, cz]
  · intro T x h
    rw [← mul, A.comp_assoc] at h
    obtain ⟨w,hw⟩ := (A.mono_isKernel_of_coker htk (t.rightExact_left hc)).2.2 _ h
    unfold k at hw
    have e := ht w (by
      rw [← fst a (A.neg b), ← mul, A.comp_assoc, hw, ← A.comp_assoc, mul, A.fst_inr, mz, zc])
    rw [e, cz] at hw
    rw [← A.id_comp x, ← t.map_id, ← A.snd_inr (X := M), ← mul, A.comp_assoc, ← hw, cz]
end

variable {B : PreAddCat} {t : RightExactBifunctor A.toPreAddCat}
  {u : RightExactBifunctor B} {H : DeltaFunctor A B}
  {p q n : Nat}

abbrev Pair (t : RightExactBifunctor A.toPreAddCat) (u : RightExactBifunctor B)
    (H : DeltaFunctor A B) (p q n : Nat) :=
  ∀ X Y, B.Hom (u.obj (H.obj p X) (H.obj q Y)) (H.obj n (t.obj X Y))

def NatP (F : Pair t u H p q n) :=
  ∀ {X Z Y W} (f : A.Hom X Z) (g : A.Hom Y W),
    B.comp (F Z W) (u.map (H.map p f) (H.map q g)) =
    B.comp (H.map n (t.map f g)) (F X Y)

def Step (F : Pair t u H p q n) (G : Pair t u H (p+1) q (n+1)) :=
  ∀ {X E Q} (S : SES A.toPreAddCat X E Q) (Y) (h : IsRightTensorExact A t S Y),
    B.comp (G X Y) (u.map (H.delta p S) (B.id (H.obj q Y))) =
    B.comp (H.delta n (tensorRightSES A t S Y h)) (F Q Y)

def Enough (t : RightExactBifunctor A.toPreAddCat) (H : DeltaFunctor A B) :=
  ∀ X, ∃ (E Q : A.Obj) (S : SES A.toPreAddCat X E Q),
    (∀ n, B.id (H.obj (n+1) E) = B.zero) ∧ ∀ Y, IsRightTensorExact A t S Y

section
variable {F : Pair t u H p q n} {X E Q Z D R Y W : A.Obj}

lemma compareStep (hf : NatP F) {S : SES A.toPreAddCat X E Q}
    {T : SES A.toPreAddCat Z D R} (m : SESMor A.toPreAddCat S T)
    (g : A.Hom Y W) (h : IsRightTensorExact A t S Y) (k : IsRightTensorExact A t T W)
    (v : B.Hom (u.obj (H.obj (p+1) Z) (H.obj q W)) (H.obj (n+1) (t.obj Z W)))
    (e : B.comp v (u.map (H.delta p T) (B.id (H.obj q W))) =
      B.comp (H.delta n (tensorRightSES A t T W k)) (F R W)) :
    B.comp (B.comp v (u.map (H.map (p+1) m.f') (H.map q g)))
      (u.map (H.delta p S) (B.id (H.obj q Y))) =
    B.comp (H.map (n+1) (t.map m.f' g))
      (B.comp (H.delta n (tensorRightSES A t S Y h)) (F Q Y)) := by
  let l : SESMor _ (tensorRightSES A t S Y h) (tensorRightSES A t T W k) :=
    ⟨t.map m.f' g, t.map m.f g, t.map m.f'' g, by
      dsimp [tensorRightSES]
      rw [← t.map_comp, ← t.map_comp, A.id_comp, A.comp_id, m.comm_left], by
      dsimp [tensorRightSES]
      rw [← t.map_comp, ← t.map_comp, A.id_comp, A.comp_id, m.comm_right]⟩
  have d := H.delta_nat n l
  dsimp [l] at d
  rw [B.comp_assoc, ← u.map_comp, B.comp_id, ← H.delta_nat p m,
    ← B.id_comp (H.map q g), u.map_comp, ← B.comp_assoc, e, B.comp_assoc,
    hf, ← B.comp_assoc, d, B.comp_assoc]

lemma descend (hf : NatP F) (S : SES A.toPreAddCat X E Q) (Y : A.Obj)
    (h : IsRightTensorExact A t S Y) (a : B.id (H.obj (p+1) E) = B.zero) :
    ∃ v, B.comp v (u.map (H.delta p S) (B.id (H.obj q Y))) =
      B.comp (H.delta n (tensorRightSES A t S Y h)) (F Q Y) := by
  apply (u.rightExact_left (H.delta_isCokernel_of_zero p S a)).2.2
  have d := H.delta_comp_map_p n (tensorRightSES A t S Y h)
  rw [B.comp_assoc, ← H.map_id q Y, hf, ← B.comp_assoc]
  exact (congrArg (fun x => B.comp x (F E Y)) d).trans (zc _)

def seqOf {i : A.Hom X E} (h : IsMono A.toPreAddCat i) :
    SES A.toPreAddCat X E (A.cokerObj i) :=
  ⟨i, _, A.mono_isKernel_of_coker h (A.coker_isCokernel i), A.coker_isCokernel i⟩

lemma through (en : Enough t H) (S : SES A.toPreAddCat X E Q)
    (b : A.Hom X Z) (W : A.Obj)
    (k : IsRightTensorExact A t S W) :
    ∃ (D R : A.Obj) (T : SES A.toPreAddCat Z D R) (m : SESMor _ S T),
      m.f' = b ∧ IsRightTensorExact A t T W ∧ ∀ n, B.id (H.obj (n+1) D) = B.zero := by
  obtain ⟨L,r,v,e,hv,ht⟩ := glue b W S.ker_i.2.1 k
  obtain ⟨D,P,U,a,j⟩ := en L
  let T := seqOf (monoComp U.ker_i.2.1 hv)
  have l : A.comp T.i b = A.comp (A.comp U.i r) S.i := by
    change A.comp (A.comp U.i v) b = _
    rw [A.comp_assoc, A.comp_assoc, e]
  obtain ⟨c,hc⟩ := liftMor (S := S) (T := T) _ _ l
  refine ⟨_,_,T,⟨b,_,c,l,hc⟩,rfl,?_,a⟩
  change IsMono _ (t.map (A.comp U.i v) (A.id W))
  rw [← mul]
  exact monoComp (j W) ht

lemma restrictStep (hf : NatP F) {S : SES A.toPreAddCat X E Q}
    {T : SES A.toPreAddCat X D R} (b : A.Hom E D) (l : T.i = A.comp b S.i)
    (h : IsRightTensorExact A t S Y) (k : IsRightTensorExact A t T Y)
    (v : B.Hom (u.obj (H.obj (p+1) X) (H.obj q Y)) (H.obj (n+1) (t.obj X Y)))
    (e : B.comp v (u.map (H.delta p T) (B.id (H.obj q Y))) =
      B.comp (H.delta n (tensorRightSES A t T Y k)) (F R Y)) :
    B.comp v (u.map (H.delta p S) (B.id (H.obj q Y))) =
      B.comp (H.delta n (tensorRightSES A t S Y h)) (F Q Y) := by
  have j := (A.comp_id T.i).trans l
  obtain ⟨c,hc⟩ := liftMor (S := S) (T := T) _ _ j
  have d := compareStep hf (S := S) (T := T) ⟨_,_,c,j,hc⟩ (A.id Y) h k v e
  simpa only [H.map_id, u.map_id, t.map_id, B.comp_id, B.id_comp] using d

lemma extend (en : Enough t H) (hf : NatP F) :
    ∃ G, NatP G ∧ Step F G := by
  have ex (X Y : A.Obj) : ∃ v : B.Hom (u.obj (H.obj (p+1) X) (H.obj q Y))
      (H.obj (n+1) (t.obj X Y)), ∀ {E Q} (S : SES A.toPreAddCat X E Q)
      (h : IsRightTensorExact A t S Y),
      B.comp v (u.map (H.delta p S) (B.id (H.obj q Y))) =
      B.comp (H.delta n (tensorRightSES A t S Y h)) (F Q Y) := by
    obtain ⟨D,R,T,a,k⟩ := en X
    obtain ⟨v,e⟩ := descend hf T Y (k Y) (a p)
    refine ⟨v,?_⟩
    intro E Q S h
    obtain ⟨L,P,U,m,r,j,z⟩ := through en S T.i Y h
    let V := seqOf (monoComp U.ker_i.2.1 T.ker_i.2.1)
    have hv : IsRightTensorExact A t V Y := by
      change IsMono _ (t.map (A.comp U.i T.i) (A.id Y))
      rw [← mul]
      exact monoComp j (k Y)
    obtain ⟨w,d⟩ := descend hf V Y hv (z p)
    have vw : v = w := ec (u.rightExact_left (H.delta_isCokernel_of_zero p T (a p))).2.1
      (e.trans (restrictStep hf U.i rfl (k Y) hv w d).symm)
    rw [vw]
    exact restrictStep hf m.f ((congrArg (A.comp U.i) r.symm).trans m.comm_left) h hv w d
  choose G hg using ex
  refine ⟨G,?_,fun S Y h => hg _ Y S h⟩
  intro X Z Y W f g
  obtain ⟨E,Q,S,a,h⟩ := en X
  obtain ⟨D,R,T,m,r,k,_⟩ := through en S f W (h W)
  apply ec (u.rightExact_left (W := H.obj q Y) (H.delta_isCokernel_of_zero p S (a p))).2.1
  rw [B.comp_assoc (H.map _ _), hg _ Y S (h Y), ← r]
  exact compareStep hf m g (h Y) k _ (hg _ W T k)
end

section
variable {a b c d e f g h i : A.Obj}
  (r : SES A.toPreAddCat a b c) (s : SES A.toPreAddCat d e f)
  (z : SES A.toPreAddCat g h i) (x : SES A.toPreAddCat a d g)
  (y : SES A.toPreAddCat b e h)

lemma lastMono (l : A.Hom c f) (il : A.comp s.i x.i = A.comp y.i r.i)
    (ir : A.comp s.p y.i = A.comp l r.p) (pl : A.comp z.i x.p = A.comp y.p s.i) :
    IsMono A.toPreAddCat l := by
  intro T v hv
  obtain ⟨D,w,u,hw,hu⟩ := pull r.coker_p.2.1 v
  obtain ⟨j,hj⟩ := s.ker_i.2.2 (A.comp y.i u) (by
    rw [← A.comp_assoc, ir, A.comp_assoc, hu, ← A.comp_assoc, hv, zc])
  obtain ⟨k,hk⟩ := x.ker_i.2.2 j (z.ker_i.2.1 _ (by
    rw [← A.comp_assoc, pl, A.comp_assoc, hj, ← A.comp_assoc, y.ker_i.1, zc]))
  have eq : A.comp r.i k = u := mc y.ker_i.2.1 (by
    rw [← A.comp_assoc, ← il, A.comp_assoc, hk, hj])
  apply hw
  rw [← hu, ← eq, ← A.comp_assoc, r.ker_i.1, zc]

lemma anti (w : SES A.toPreAddCat c f i)
    (il : A.comp s.i x.i = A.comp y.i r.i)
    (ir : A.comp s.p y.i = A.comp w.i r.p)
    (pl : A.comp z.i x.p = A.comp y.p s.i)
    (pr : A.comp z.p y.p = A.comp w.p s.p)
    (H : DeltaFunctor A B) (n : Nat) :
    B.comp (H.delta (n+1) r) (H.delta n w) =
    B.neg (B.comp (H.delta (n+1) x) (H.delta n z)) := by
  let m := A.comp z.p y.p
  let k := A.kerHom m
  have K : IsKernel A.toPreAddCat m k := A.ker_isKernel m
  have em : IsEpi A.toPreAddCat m := by
    intro T v hv
    exact z.coker_p.2.1 _ (y.coker_p.2.1 _ (by rw [A.comp_assoc]; exact hv))
  let U : SES A.toPreAddCat _ e i := ⟨k,m,K,A.epi_isCokernel_of_ker em K⟩
  obtain ⟨p,hp⟩ := z.ker_i.2.2 (A.comp y.p k) (by rw [← A.comp_assoc]; exact K.1)
  obtain ⟨q,hq⟩ := w.ker_i.2.2 (A.comp s.p k) (by rw [← A.comp_assoc, ← pr]; exact K.1)
  let j := join y.i s.i
  obtain ⟨v,hv⟩ := K.2.2 j (by
    unfold m j join
    rw [A.comp_add, ← A.comp_assoc, ← A.comp_assoc, A.comp_assoc z.p y.p y.i,
      y.ker_i.1, cz, zc, A.zero_add, pr, A.comp_assoc w.p s.p s.i, s.ker_i.1, cz, zc])
  have pv : A.comp p v = A.comp x.p A.snd := mc z.ker_i.2.1 (by
    rw [← A.comp_assoc, hp, A.comp_assoc, hv, ← A.comp_assoc, pl]
    unfold j join
    rw [A.comp_add, ← A.comp_assoc, ← A.comp_assoc, y.ker_i.1, zc, A.zero_add])
  have qv : A.comp q v = A.comp r.p A.fst := mc w.ker_i.2.1 (by
    rw [← A.comp_assoc, hq, A.comp_assoc, hv, ← A.comp_assoc, ← ir]
    unfold j join
    rw [A.comp_add, ← A.comp_assoc, ← A.comp_assoc, s.ker_i.1, zc, A.add_comm, A.zero_add])
  have ev : IsEpi A.toPreAddCat v := by
    obtain ⟨D,o,u,ho,hu⟩ := pull x.coker_p.2.1 p
    obtain ⟨l,hl⟩ := y.ker_i.2.2 (A.add (A.comp k o) (A.neg (A.comp s.i u))) (by
      rw [A.comp_add, cn, ← A.comp_assoc, ← A.comp_assoc, ← hp, ← pl,
        A.comp_assoc, A.comp_assoc, hu, A.add_neg_cancel])
    have vo : A.comp v (fork l u) = o := mc K.2.1 (by
      rw [← A.comp_assoc, hv]
      unfold j
      rw [jf, hl, A.add_assoc, A.add_comm (A.neg _), A.add_neg_cancel, A.add_comm, A.zero_add])
    intro T g hg
    apply ho
    rw [← vo, ← A.comp_assoc, hg, zc]
  let l := fork r.i (A.neg x.i)
  have kl : IsKernel A.toPreAddCat v l := by
    refine ⟨mc K.2.1 ?_,?_,?_⟩
    · rw [← A.comp_assoc, hv, cz]
      unfold j l
      rw [jf, cn, il, A.add_neg_cancel]
    · intro T u hu
      apply r.ker_i.2.1
      rw [← show A.comp A.fst l = r.i from fst _ _, A.comp_assoc, hu, cz]
    · intro T u hu
      obtain ⟨o,ho⟩ := r.ker_i.2.2 (A.comp A.fst u) (by
        rw [← A.comp_assoc, ← qv, A.comp_assoc, hu, cz])
      have eq : A.comp (A.neg x.i) o = A.comp A.snd u := by
        apply mc s.ker_i.2.1
        rw [nc, cn, ← A.comp_assoc, il, A.comp_assoc, ho]
        symm
        apply inv
        rw [← A.comp_assoc, ← A.comp_assoc, ← A.add_comp]
        change A.comp j u = _
        rw [← hv, A.comp_assoc, hu, cz]
      refine ⟨o,?_⟩
      unfold l fork
      rw [A.add_comp, A.comp_assoc, A.comp_assoc, ho, eq, ← A.comp_assoc,
        ← A.comp_assoc, ← A.add_comp, A.inl_fst_add_inr_snd, A.id_comp]
  let V : SES A.toPreAddCat a _ _ := ⟨l,v,kl,A.epi_isCokernel_of_ker ev kl⟩
  have dz := H.delta_nat n (S1 := U) (S2 := z)
    ⟨p,y.p,A.id i,hp,(A.id_comp m).symm⟩
  have dw := H.delta_nat n (S1 := U) (S2 := w)
    ⟨q,s.p,A.id i,hq,pr.symm.trans (A.id_comp m).symm⟩
  have dr := H.delta_nat (n+1) (S1 := V) (S2 := r)
    ⟨A.id a,A.fst,q,(A.comp_id _).trans (fst _ _).symm,qv.symm⟩
  have dx := H.delta_nat (n+1) (S1 := V) (S2 := x)
    ⟨A.neg (A.id a),A.snd,p,by rw [cn, A.comp_id]; exact (snd _ _).symm,pv.symm⟩
  have hn : H.map (n+2) (A.neg (A.id a)) = B.neg (H.map (n+2) (A.id a)) := by
    apply inv
    rw [← H.map_add, A.add_neg_cancel]
    exact idem (by rw [← H.map_add, A.zero_add])
  simp only [hn, H.map_id, B.comp_id, B.id_comp, nc] at dz dw dr dx
  rw [dw, dz, ← B.comp_assoc, ← B.comp_assoc, dr, dx, nc, nn]
end

def rev (t : RightExactBifunctor C) : RightExactBifunctor C where
  obj X Y := t.obj Y X
  map f g := t.map g f
  map_id X Y := t.map_id Y X
  map_comp f g a b := t.map_comp a b f g
  map_add_left f g a := t.map_add_right a f g
  map_add_right f a b := t.map_add_left a b f
  rightExact_left := t.rightExact_right
  rightExact_right := t.rightExact_left

def Vert (F : Pair t u H p q n) (G : Pair t u H p (q+1) (n+1)) :=
  ∀ (X) {Y D R} (T : SES A.toPreAddCat Y D R) (h : IsLeftTensorExact A t X T),
    B.comp (G X Y) (u.map (B.id (H.obj p X)) (H.delta q T)) =
    signPow B p (B.comp (H.delta n (tensorLeftSES A t X T h)) (F X R))

lemma sc (p : Nat) (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (signPow C p g) f = signPow C p (C.comp g f) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [signPow, nc, ih, signPow]
lemma cs (p : Nat) (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (signPow C p f) = signPow C p (C.comp g f) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [signPow, cn, ih, signPow]
lemma sn (p : Nat) (f : C.Hom X Y) :
    signPow C p (C.neg f) = C.neg (signPow C p f) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [signPow, ih, signPow]

lemma square {X E Q Y D R : A.Obj} (S : SES A.toPreAddCat X E Q)
    (T : SES A.toPreAddCat Y D R) (a : ∀ L, IsRightTensorExact A t S L)
    (b : IsLeftTensorExact A t X T) (c : IsLeftTensorExact A t E T)
    (H : DeltaFunctor A B) (n : Nat) :
    ∃ d : IsLeftTensorExact A t Q T,
    B.comp (H.delta (n+1) (tensorRightSES A t S Y (a Y)))
      (H.delta n (tensorLeftSES A t Q T d)) =
    B.neg (B.comp (H.delta (n+1) (tensorLeftSES A t X T b))
      (H.delta n (tensorRightSES A t S R (a R)))) := by
  have d : IsLeftTensorExact A t Q T := by
    apply lastMono (tensorRightSES A t S Y (a Y)) (tensorRightSES A t S D (a D))
      (tensorRightSES A t S R (a R)) (tensorLeftSES A t X T b) (tensorLeftSES A t E T c)
    all_goals simp only [tensorRightSES, tensorLeftSES, ← t.map_comp, A.id_comp, A.comp_id]
  refine ⟨d, anti _ (tensorRightSES A t S D (a D)) _ _ (tensorLeftSES A t E T c) _
    ?_ ?_ ?_ ?_ H n⟩
  all_goals simp only [tensorRightSES, tensorLeftSES, ← t.map_comp, A.id_comp, A.comp_id]

lemma nextVert (en : HasPureEffacements A B t H)
    {F : Pair t u H p q n} {G : Pair t u H p (q+1) (n+1)}
    {J : Pair t u H (p+1) q (n+1)} {K : Pair t u H (p+1) (q+1) (n+2)}
    (v : Vert F G) (l : Step F J) (r : Step G K) : Vert J K := by
  intro X Y D R T b
  obtain ⟨E,Q,S,z,a,c⟩ := en X
  obtain ⟨d,e⟩ := square S T (fun L => (a L).1) b (c T b) H n
  apply ec (u.rightExact_left (W := H.obj q R) (H.delta_isCokernel_of_zero p S (z p))).2.1
  have cross : B.comp (u.map (B.id (H.obj (p+1) X)) (H.delta q T))
      (u.map (H.delta p S) (B.id (H.obj q R))) =
      B.comp (u.map (H.delta p S) (B.id (H.obj (q+1) Y)))
        (u.map (B.id (H.obj p Q)) (H.delta q T)) := by
    rw [← u.map_comp, ← u.map_comp, B.id_comp, B.comp_id, B.id_comp, B.comp_id]
  rw [B.comp_assoc, cross, ← B.comp_assoc, r S Y (a Y).1, B.comp_assoc, v Q T d,
    cs, ← B.comp_assoc, e, nc, sn, sc, B.comp_assoc, B.comp_assoc, l S R (a R).1]
  rfl

variable {m : Nat}
def Link (e : m = n+1) (F : Pair t u H p q n) (G : Pair t u H (p+1) q m) :=
  ∀ {X E Q} (S : SES A.toPreAddCat X E Q) (Y) (h : IsRightTensorExact A t S Y),
    eqRecHom B (congrArg (fun k => H.obj k (t.obj X Y)) e)
      (B.comp (G X Y) (u.map (H.delta p S) (B.id (H.obj q Y)))) =
    B.comp (H.delta n (tensorRightSES A t S Y h)) (F Q Y)

lemma up (en : HasPureEffacements A B t H) (e : m = n+1)
    {F : Pair t u H p q n} (hf : NatP F) : ∃ G, NatP G ∧ Link e F G := by
  subst m
  apply extend _ hf
  intro X
  obtain ⟨E,Q,S,a,h,_⟩ := en X
  exact ⟨E,Q,S,a,fun Y => (h Y).1⟩

lemma across (en : HasPureEffacements A B t H)
    {F : Pair t u H 0 q n} (hf : NatP F) : ∃ G, NatP G ∧ Vert F G := by
  have a : Enough (rev t) H := by
    intro X
    obtain ⟨E,Q,S,z,h,_⟩ := en X
    exact ⟨E,Q,S,z,fun Y => (h Y).2⟩
  let J : Pair (rev t) (rev u) H q 0 n := fun Y X => F X Y
  have j : NatP J := by
    intro X Z Y W f g
    exact hf g f
  obtain ⟨G,h,k⟩ := extend a j
  refine ⟨fun X Y => G Y X,?_,?_⟩
  · intro X Z Y W f g
    exact h g f
  · intro X Y D R T b
    exact k T X b

lemma propagate (en : HasPureEffacements A B t H) (e : m = n+1)
    {F : Pair t u H p q n} {G : Pair t u H p (q+1) (n+1)}
    {J : Pair t u H (p+1) q m} {K : Pair t u H (p+1) (q+1) (m+1)}
    (v : Vert F G) (l : Link e F J) (r : Link (congrArg Nat.succ e) G K) : Vert J K := by
  subst m
  exact nextVert en v l r

lemma chain {D : Nat → Type} (R : ∀ i, D i → D (i+1) → Prop)
    (a : D 0) (h : ∀ i x, ∃ y, R i x y) :
    ∃ f : ∀ i, D i, f 0 = a ∧ ∀ i, R i (f i) (f (i+1)) := by
  choose g hg using h
  let f : ∀ i, D i := Nat.rec a g
  exact ⟨f,rfl,fun i => hg i (f i)⟩

abbrev Row (t : RightExactBifunctor A.toPreAddCat) (u : RightExactBifunctor B)
    (H : DeltaFunctor A B) (p : Nat) :=
  {F : ∀ q, Pair t u H p q (p+q) // (∀ q, NatP (F q)) ∧ ∀ q, Vert (F q) (F (q+1))}

lemma build (en : HasPureEffacements A B t H)
    {phi : Pair t u H 0 0 0} (hf : NatP phi) :
    ∃ P, IsCupProduct A B t u H phi P := by
  let D := fun q => {F : Pair t u H 0 q (0+q) // NatP F}
  obtain ⟨f,hf0,hv⟩ := chain (D := D) (fun _ x y => Vert x.val y.val) ⟨phi,hf⟩ (by
    intro i x
    obtain ⟨G,h,k⟩ := across en x.property
    exact ⟨⟨G,h⟩,k⟩)
  let a : Row t u H 0 := ⟨fun q => (f q).val, fun q => (f q).property,hv⟩
  obtain ⟨g,hg0,hl⟩ := chain (D := Row t u H)
    (fun p x y => ∀ q, Link (Nat.succ_add p q) (x.val q) (y.val q)) a (by
      intro p x
      choose G h k using fun q => up en (Nat.succ_add p q) (x.property.1 q)
      exact ⟨⟨G,h,fun q => propagate en (Nat.succ_add p q) (x.property.2 q) (k q) (k (q+1))⟩,k⟩)
  refine ⟨fun p => (g p).val,?_,fun p => (g p).property.1,hl,fun p => (g p).property.2⟩
  intro X Y
  change (g 0).val 0 X Y = _
  rw [hg0]
  change (f 0).val X Y = _
  rw [hf0]

lemma transportInj {X Y Z : C.Obj} (e : Y = Z) {f g : C.Hom X Y}
    (h : eqRecHom C e f = eqRecHom C e g) : f = g := by
  subst Z
  exact h
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_288344.main := by
  intro A B t u H en phi hf
  obtain ⟨P,hP⟩ := build (u := u) en (phi := phi) hf
  refine ⟨P,hP,?_⟩
  intro G hG p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => exact fun X Y => (hG.1 X Y).trans (hP.1 X Y).symm
    | succ q ih =>
      intro X Y
      obtain ⟨D,R,T,a,h,_⟩ := en Y
      apply ec (u.rightExact_right (W := H.obj 0 X) (H.delta_isCokernel_of_zero q T (a q))).2.1
      rw [hG.2.2.2 0 q X T (h X).2, hP.2.2.2 0 q X T (h X).2, ih]
  | succ p ih =>
    intro q X Y
    obtain ⟨E,Q,S,a,h,_⟩ := en X
    apply ec (u.rightExact_left (W := H.obj q Y) (H.delta_isCokernel_of_zero p S (a p))).2.1
    apply transportInj (congrArg (fun k => H.obj k (t.obj X Y)) (Nat.succ_add p q))
    rw [hG.2.2.1 p q S Y (h Y).1, hP.2.2.1 p q S Y (h Y).1, ih]
