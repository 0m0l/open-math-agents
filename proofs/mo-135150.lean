import OMAStatements.S_mo_135150
import Mathlib

-- Problem: mo-135150
-- Upstream: https://mathoverflow.net/questions/135150
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace MO135150
open OMA.S_mo_135150

structure Arr (K : Grpd) where
  s : K.Obj
  t : K.Obj
  h : K.Hom s t

def arr {K H : Grpd} (F : GrpdFunctor K H) (a : Arr K) : Arr H :=
  ⟨F.obj a.s, F.obj a.t, F.map a.h⟩

theorem cast_arr (K : Grpd) {a a' b b' : K.Obj} (ha : a = a') (hb : b = b') (f : K.Hom a b) :
    (⟨a', b', K.castHom ha hb f⟩ : Arr K) = ⟨a, b, f⟩ := by
  subst ha; subst hb; rfl

theorem arr_inj {K : Grpd} {a b : K.Obj} {f g : K.Hom a b}
    (h : (⟨a, b, f⟩ : Arr K) = ⟨a, b, g⟩) : f = g :=
  eq_of_heq (Arr.mk.inj h).2.2

theorem arr_comp {C : Cat} (G : GrpdPresheaf C) {W U V : C.Obj} (f : C.Hom U V) (g : C.Hom W U)
    (a : Arr (G.val V)) :
    arr (G.res (C.comp f g)) a = arr (G.res g) (arr (G.res f) a) := by
  rcases a with ⟨x, y, u⟩
  exact (cast_arr _ (G.res_comp_obj g f x) (G.res_comp_obj g f y) _).symm.trans
    (congrArg (fun h => (⟨_, _, h⟩ : Arr (G.val W))) (G.res_comp_map g f u))

theorem arr_sq {C : Cat} (G : GrpdPresheaf C) {W U U' V : C.Obj} {f : C.Hom U V} {g : C.Hom W U}
    {f' : C.Hom U' V} {g' : C.Hom W U'} (e : C.comp f g = C.comp f' g') (a : Arr (G.val V)) :
    arr (G.res g) (arr (G.res f) a) = arr (G.res g') (arr (G.res f') a) := by
  rw [← arr_comp, ← arr_comp, e]

theorem obj_sq {C : Cat} (G : GrpdPresheaf C) {W U U' V : C.Obj} {f : C.Hom U V} {g : C.Hom W U}
    {f' : C.Hom U' V} {g' : C.Hom W U'} (e : C.comp f g = C.comp f' g') (x : (G.val V).Obj) :
    (G.res g).obj ((G.res f).obj x) = (G.res g').obj ((G.res f').obj x) := by
  rw [← G.res_comp_obj, ← G.res_comp_obj, e]

def T3 (K : Grpd) (b a c : Arr K) : Prop :=
  ∃ (x y z : K.Obj) (f : K.Hom y z) (e : K.Hom x y),
    b = ⟨y, z, f⟩ ∧ a = ⟨x, y, e⟩ ∧ c = ⟨x, z, K.comp f e⟩

theorem T3_map {K H : Grpd} (F : GrpdFunctor K H) {b a c : Arr K} (h : T3 K b a c) :
    T3 H (arr F b) (arr F a) (arr F c) := by
  obtain ⟨x, y, z, f, e, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, F.map f, F.map e, rfl, rfl, by simp only [arr, F.map_comp]⟩

theorem T3_uniq {K : Grpd} {b a c c' : Arr K} (h : T3 K b a c) (h' : T3 K b a c') : c = c' := by
  obtain ⟨x, y, z, f, e, rfl, rfl, rfl⟩ := h
  obtain ⟨x', y', z', f', e', h1, h2, h3⟩ := h'
  cases h1; cases h2; exact h3.symm

theorem T3_coc {K : Grpd} {a b b' c a' c' : K.Obj} (p0 : K.Hom b c) (p2 : K.Hom a b')
    (p1 : K.Hom a' c') (h1 : a' = a) (h2 : c' = c) (h3 : b' = b) :
    K.castHom h1 h2 p1 = K.comp p0 (K.castHom rfl h3 p2) ↔
      T3 K ⟨_, _, p0⟩ ⟨_, _, p2⟩ ⟨_, _, p1⟩ := by
  subst h1; subst h2; subst h3
  constructor
  · intro h
    exact ⟨_, _, _, p0, p2, rfl, rfl, congrArg (fun q => (⟨_, _, q⟩ : Arr K)) h⟩
  · intro h
    exact arr_inj (T3_uniq h ⟨_, _, _, p0, p2, rfl, rfl, rfl⟩)

theorem T3_compat {K : Grpd} {a b a' b' : K.Obj} (p : K.Hom a b) (q : K.Hom a' b')
    (φ : K.Hom b' b) (ha : a' = a) :
    K.comp p (K.castHom rfl ha (K.id a')) = K.comp φ q ↔
      T3 K ⟨_, _, φ⟩ ⟨_, _, q⟩ ⟨_, _, p⟩ := by
  subst ha
  have e : K.comp p (K.castHom rfl rfl (K.id a')) = p := K.comp_id p
  rw [e]
  constructor
  · intro h
    exact ⟨_, _, _, φ, q, rfl, rfl, congrArg (fun q => (⟨_, _, q⟩ : Arr K)) h⟩
  · intro h
    exact arr_inj (T3_uniq h ⟨_, _, _, φ, q, rfl, rfl, rfl⟩)

theorem id_compat {K : Grpd} {a b a' b' : K.Obj} (p : K.Hom a b) (q : K.Hom a' b')
    (ha : a' = a) (hb : b' = b) :
    K.comp p (K.castHom rfl ha (K.id a')) = K.comp (K.castHom rfl hb (K.id b')) q ↔
      (⟨_, _, p⟩ : Arr K) = ⟨_, _, q⟩ := by
  subst ha; subst hb
  have e : K.comp p (K.castHom rfl rfl (K.id a')) = p := K.comp_id p
  have e' : K.comp (K.castHom rfl rfl (K.id b')) q = q := K.id_comp q
  rw [e, e']
  exact ⟨fun h => by rw [h], arr_inj⟩

theorem T3_idem {K : Grpd} {a : Arr K} (h : T3 K a a a) : ∃ x, a = ⟨x, x, K.id x⟩ := by
  obtain ⟨x, y, z, f, e, h1, h2, h3⟩ := h
  subst h1
  cases h2
  have h4 := arr_inj h3
  refine ⟨_, congrArg (fun q => (⟨_, _, q⟩ : Arr K)) ?_⟩
  have h5 := congrArg (fun t => K.comp (K.inv e) t) h4
  simp only [← K.comp_assoc, K.inv_comp, K.id_comp] at h5
  exact h5.symm

theorem T3_id_right {K : Grpd} {b c : Arr K} {x : K.Obj} (h : T3 K b ⟨x, x, K.id x⟩ c) :
    c = b := by
  obtain ⟨x, y, z, f, e, rfl, h2, rfl⟩ := h
  cases h2
  rw [K.comp_id]

theorem hext {S : PullbackSite} {X : S.C.Obj} {G : GrpdPresheaf S.C} {H : Hypercover S X}
    {a b : HyperDescObj G H} (u v : HyperDescHom G H a b) (h : u.mor = v.mor) : u = v := by
  cases u; cases v; cases h; rfl

section
variable {S : PullbackSite} {G : GrpdPresheaf S.C} (hG : IsCechStack S G)
include hG

theorem sepA {U X : S.C.Obj} {f : S.C.Hom U X} (hf : S.isCover f) (a b : Arr (G.val X))
    (h1 : a.s = b.s) (h2 : a.t = b.t) (h : arr (G.res f) a = arr (G.res f) b) : a = b := by
  rcases a with ⟨x, y, u⟩
  rcases b with ⟨x', y', v⟩
  dsimp only at h1 h2
  subst h1; subst h2
  have e : u = v := (hG f hf).1 u v (hext _ _ (arr_inj h))
  rw [e]

theorem T3_refl {U X : S.C.Obj} {f : S.C.Hom U X} (hf : S.isCover f) (b a c : Arr (G.val X))
    (h1 : a.t = b.s) (h2 : a.s = c.s) (h3 : b.t = c.t)
    (h : T3 _ (arr (G.res f) b) (arr (G.res f) a) (arr (G.res f) c)) : T3 _ b a c := by
  rcases a with ⟨x, y, u⟩
  rcases b with ⟨y', z, v⟩
  rcases c with ⟨x', z', w⟩
  dsimp only at h1 h2 h3
  subst h1; subst h2; subst h3
  have t : T3 (G.val X) ⟨_, _, v⟩ ⟨_, _, u⟩ ⟨_, _, (G.val X).comp v u⟩ :=
    ⟨_, _, _, v, u, rfl, rfl, rfl⟩
  have e := sepA hG hf ⟨_, _, (G.val X).comp v u⟩ ⟨_, _, w⟩ rfl rfl
    (T3_uniq (T3_map (G.res f) t) h)
  rw [← e]; exact t

theorem descA {U X : S.C.Obj} {f : S.C.Hom U X} (hf : S.isCover f) (A : Arr (G.val U))
    (x y : (G.val X).Obj) (h1 : A.s = (G.res f).obj x) (h2 : A.t = (G.res f).obj y)
    (h : arr (G.res (S.pb f f).p1) A = arr (G.res (S.pb f f).p2) A) :
    ∃ v : (G.val X).Hom x y, arr (G.res f) ⟨x, y, v⟩ = A := by
  rcases A with ⟨s, t, u⟩
  dsimp only at h1 h2
  subst h1; subst h2
  obtain ⟨v, hv⟩ := (hG f hf).2.1 (x := x) (y := y) ⟨u, (id_compat _ _ _ _).2 h⟩
  exact ⟨v, congrArg (fun q => (⟨_, _, q⟩ : Arr (G.val U))) (congrArg HyperDescHom.mor hv)⟩

omit hG in
theorem liftCover {U P T : S.C.Obj} {l : S.C.Hom U P} (hl : S.isCover l) (v : S.C.Hom T P) :
    ∃ (W : S.C.Obj) (w : S.C.Hom W T) (u : S.C.Hom W U), S.isCover w ∧
      S.C.comp l u = S.C.comp v w :=
  ⟨_, (S.pb l v).p2, (S.pb l v).p1, S.base_change_cover l v hl, (S.pb l v).comm⟩

theorem hyper {X : S.C.Obj} (H : Hypercover S X) : IsGrpdEquiv (hyperRestrict G H) := by
  have hl := H.pair_cover
  have l1 := (S.pb H.aug H.aug).lift_p1 H.d0 H.d1 H.aug_comm
  have l2 := (S.pb H.aug H.aug).lift_p2 H.d0 H.d1 H.aug_comm
  generalize (S.pb H.aug H.aug).lift H.d0 H.d1 H.aug_comm = l at hl l1 l2
  refine ⟨?_, ?_, ?_⟩
  · intro x y a b h
    have h' : (G.res H.aug).map a = (G.res H.aug).map b :=
      congrArg (HyperDescHom.mor (H := H)) h
    exact (hG H.aug H.aug_cover).1 a b (hext _ _ h')
  · intro x y k
    have k1 := (id_compat _ _ _ _).1 k.compat
    obtain ⟨v, hv⟩ := descA hG H.aug_cover ⟨_, _, k.mor⟩ x y rfl rfl (by
      refine sepA hG hl _ _ (obj_sq G (S.pb H.aug H.aug).comm x)
        (obj_sq G (S.pb H.aug H.aug).comm y) ?_
      rw [← arr_comp, ← arr_comp, l1, l2]
      exact k1)
    exact ⟨v, hext _ _ (arr_inj hv)⟩
  · intro D
    have co := (T3_coc _ _ _ _ _ _).1 D.cocycle
    have gen : ∀ {T : S.C.Obj} (u0 u1 u2 : S.C.Hom T H.U1),
        S.C.comp H.d0 u0 = S.C.comp H.d0 u1 →
        S.C.comp H.d1 u1 = S.C.comp H.d1 u2 →
        S.C.comp H.d0 u2 = S.C.comp H.d1 u0 →
        T3 _ (arr (G.res u0) ⟨_, _, D.phi⟩) (arr (G.res u2) ⟨_, _, D.phi⟩)
          (arr (G.res u1) ⟨_, _, D.phi⟩) := by
      intro T u0 u1 u2 h1 h2 h3
      obtain ⟨W, w, h, hw, e0, e1, e2⟩ := H.level2 u0 u1 u2 h1 h2 h3
      refine T3_refl hG hw _ _ _ (obj_sq G h3 _) (obj_sq G h2.symm _) (obj_sq G h1 _) ?_
      rw [← arr_sq G e0, ← arr_sq G e1, ← arr_sq G e2]
      exact T3_map (G.res h) co
    obtain ⟨x0, hx0⟩ := T3_idem (gen H.s0 H.s0 H.s0 rfl rfl (H.d0_s0.trans H.d1_s0.symm))
    have glue : ∀ {T : S.C.Obj} (q1 q2 : S.C.Hom T H.U1), S.C.comp l q1 = S.C.comp l q2 →
        arr (G.res q1) ⟨_, _, D.phi⟩ = arr (G.res q2) ⟨_, _, D.phi⟩ := by
      intro T q1 q2 hq
      have hd0 : S.C.comp H.d0 q1 = S.C.comp H.d0 q2 := by
        rw [← l1, S.C.comp_assoc, S.C.comp_assoc, hq]
      have hd1 : S.C.comp H.d1 q1 = S.C.comp H.d1 q2 := by
        rw [← l2, S.C.comp_assoc, S.C.comp_assoc, hq]
      have t := gen q1 q2 (S.C.comp H.s0 (S.C.comp H.d1 q1)) hd0
        (by rw [← S.C.comp_assoc, H.d1_s0, S.C.id_comp, hd1])
        (by rw [← S.C.comp_assoc, H.d0_s0, S.C.id_comp])
      rw [arr_comp G H.s0, hx0] at t
      have e : arr (G.res (S.C.comp H.d1 q1)) ⟨x0, x0, (G.val H.U0).id x0⟩ =
          ⟨_, _, (G.val T).id ((G.res (S.C.comp H.d1 q1)).obj x0)⟩ := by
        simp only [arr, GrpdFunctor.map_id]
      rw [e] at t
      exact (T3_id_right t).symm
    obtain ⟨v, hv⟩ := descA hG hl ⟨_, _, D.phi⟩
      ((G.res (S.pb H.aug H.aug).p2).obj D.obj) ((G.res (S.pb H.aug H.aug).p1).obj D.obj)
      (by rw [← G.res_comp_obj, l2]) (by rw [← G.res_comp_obj, l1])
      (glue _ _ (S.pb l l).comm)
    have genB : ∀ {T : S.C.Obj} (v0 v1 v2 : S.C.Hom T (S.pb H.aug H.aug).P),
        S.C.comp (S.pb H.aug H.aug).p1 v0 = S.C.comp (S.pb H.aug H.aug).p1 v1 →
        S.C.comp (S.pb H.aug H.aug).p2 v1 = S.C.comp (S.pb H.aug H.aug).p2 v2 →
        S.C.comp (S.pb H.aug H.aug).p1 v2 = S.C.comp (S.pb H.aug H.aug).p2 v0 →
        T3 _ (arr (G.res v0) ⟨_, _, v⟩) (arr (G.res v2) ⟨_, _, v⟩)
          (arr (G.res v1) ⟨_, _, v⟩) := by
      intro T v0 v1 v2 h1 h2 h3
      obtain ⟨W0, w0, u0, c0, e0⟩ := liftCover hl v0
      obtain ⟨W1, w1, u1, c1, e1⟩ := liftCover hl (S.C.comp v1 w0)
      obtain ⟨W2, w2, u2, c2, e2⟩ := liftCover hl (S.C.comp v2 (S.C.comp w0 w1))
      have f0 : S.C.comp l (S.C.comp u0 (S.C.comp w1 w2)) =
          S.C.comp v0 (S.C.comp w0 (S.C.comp w1 w2)) := by
        rw [← S.C.comp_assoc, e0, S.C.comp_assoc]
      have f1 : S.C.comp l (S.C.comp u1 w2) = S.C.comp v1 (S.C.comp w0 (S.C.comp w1 w2)) := by
        rw [← S.C.comp_assoc, e1]; simp only [S.C.comp_assoc]
      have f2 : S.C.comp l u2 = S.C.comp v2 (S.C.comp w0 (S.C.comp w1 w2)) := by
        rw [e2]; simp only [S.C.comp_assoc]
      have hw := S.comp_cover (S.comp_cover c2 c1) c0
      generalize S.C.comp w0 (S.C.comp w1 w2) = w at f0 f1 f2 hw
      generalize S.C.comp u0 (S.C.comp w1 w2) = r0 at f0
      generalize S.C.comp u1 w2 = r1 at f1
      refine T3_refl hG hw _ _ _ (obj_sq G h3 _) (obj_sq G h2.symm _) (obj_sq G h1 _) ?_
      rw [← arr_sq G f0, ← arr_sq G f1, ← arr_sq G f2, hv]
      refine gen r0 r1 u2 ?_ ?_ ?_
      · rw [← l1, S.C.comp_assoc, S.C.comp_assoc, f0, f1, ← S.C.comp_assoc, h1, S.C.comp_assoc]
      · rw [← l2, S.C.comp_assoc, S.C.comp_assoc, f1, f2, ← S.C.comp_assoc, h2, S.C.comp_assoc]
      · rw [← l1, ← l2, S.C.comp_assoc, S.C.comp_assoc, f0, f2, ← S.C.comp_assoc, h3,
          S.C.comp_assoc]
    let K := cechHypercover S H.aug H.aug_cover
    obtain ⟨x, ⟨m⟩⟩ := (hG H.aug H.aug_cover).2.2
      { obj := D.obj
        phi := v
        cocycle := (T3_coc _ _ _ _ _ _).2 (genB K.δ0 K.δ1 K.δ2 K.face01 K.face12 K.face20) }
    have t := T3_map (G.res l) ((T3_compat _ _ _ _).1 m.compat)
    refine ⟨x, ⟨⟨m.mor, (T3_compat _ _ _ _).2 ?_⟩⟩⟩
    have t' : T3 _ (arr (G.res l) ⟨_, _, v⟩)
        (arr (G.res l) (arr (G.res (S.pb H.aug H.aug).p2) ⟨_, _, m.mor⟩))
        (arr (G.res l) (arr (G.res (S.pb H.aug H.aug).p1) ⟨_, _, m.mor⟩)) := t
    rw [hv, ← arr_comp, ← arr_comp, l1, l2] at t'
    exact t'

end

theorem cosk (G : Grpd) : Is2Coskeletal3 (nerve3 G) := by
  rintro ⟨⟨a1, a2, a3, a12, a23, a13, ac⟩, ⟨b0, b2, b3, b02, b23, b03, bc⟩,
    ⟨c0, c1, c3, c01, c13, c03, cc⟩, ⟨d0, d1, d2, d01, d12, d02, dc⟩, h1, h2, h3, h4, h5, h6⟩
  dsimp only [nerve3] at h1 h2 h3 h4 h5 h6
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, dc, ac, bc, cc⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨s0, s1, s2, s3, e01, e12, e23, e02, e13, e03, _, _, _, _⟩ k1 k2 k3 k4
  dsimp only [nerve3] at k1 k2 k3 k4
  cases k1; cases k2; cases k3; cases k4
  rfl

theorem sphere : ¬ Is2Coskeletal3 sphere2Bdry := by
  intro h
  obtain ⟨s, _⟩ := h
    ⟨⟨(1, 2, 3), by decide⟩, ⟨(0, 2, 3), by decide⟩, ⟨(0, 1, 3), by decide⟩,
      ⟨(0, 1, 2), by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Empty.elim s

end MO135150

theorem OMA.solution : type_of% @OMA.S_mo_135150.main := by
  refine ⟨fun S G => ⟨fun h _ H => MO135150.hyper h H, fun h _ _ f hf => h _⟩,
    MO135150.cosk, MO135150.sphere⟩
