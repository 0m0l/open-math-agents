import OMAStatements.S_mo_322970
import Mathlib

-- Problem: mo-322970
-- Upstream: https://mathoverflow.net/questions/322970
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P322970
open OMA.S_mo_322970

theorem add_right_neg (A : AbGroup) (x : A.G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem eq_of_sub (A : AbGroup) {x y : A.G} (h : A.add x (A.neg y) = A.zero) : x = y := by
  have : A.add (A.add x (A.neg y)) y = y := by rw [h, A.zero_add]
  rw [A.add_assoc, A.add_left_neg, A.add_zero] at this
  exact this

theorem neg_uniq (A : AbGroup) {x y : A.G} (h : A.add x y = A.zero) : A.neg y = x := by
  have e : A.add (A.add x y) (A.neg y) = A.neg y := by rw [h, A.zero_add]
  rw [A.add_assoc, add_right_neg, A.add_zero] at e
  exact e.symm

theorem neg_zero (A : AbGroup) : A.neg A.zero = A.zero := neg_uniq A (A.add_zero _)

theorem neg_neg (A : AbGroup) (x : A.G) : A.neg (A.neg x) = x := neg_uniq A (add_right_neg A x)

theorem add4 (A : AbGroup) (a b c d : A.G) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc c]

theorem neg_add (A : AbGroup) (x y : A.G) : A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply neg_uniq
  rw [add4, A.add_left_neg, A.add_left_neg, A.add_zero]

theorem recomb (A : AbGroup) (x y : A.G) : A.add x (A.add y (A.neg x)) = y := by
  rw [A.add_comm y, ← A.add_assoc, add_right_neg, A.zero_add]

theorem inj_of_ker {A B : AbGroup} (f : AbHom A B) (h : ∀ x, f.toFun x = B.zero → x = A.zero) :
    IsInjective f := by
  intro x y e
  apply eq_of_sub
  apply h
  rw [f.map_add, f.map_neg, e, add_right_neg]

theorem ker_of_inj {A B : AbGroup} {f : AbHom A B} (h : IsInjective f) {x : A.G}
    (e : f.toFun x = B.zero) : x = A.zero := h _ _ (by rw [e, f.map_zero])

theorem five {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    {a : AbHom A1 A2} {b : AbHom A2 A3} {c : AbHom A3 A4} {d : AbHom A4 A5}
    {a' : AbHom B1 B2} {b' : AbHom B2 B3} {c' : AbHom B3 B4} {d' : AbHom B4 B5}
    {f1 : AbHom A1 B1} {f2 : AbHom A2 B2} {f3 : AbHom A3 B3} {f4 : AbHom A4 B4} {f5 : AbHom A5 B5}
    (e1 : IsExactAt a b) (e2 : IsExactAt b c) (e3 : IsExactAt c d)
    (e1' : IsExactAt a' b') (e2' : IsExactAt b' c') (e3' : IsExactAt c' d')
    (s1 : ∀ x, a'.toFun (f1.toFun x) = f2.toFun (a.toFun x))
    (s2 : ∀ x, b'.toFun (f2.toFun x) = f3.toFun (b.toFun x))
    (s3 : ∀ x, c'.toFun (f3.toFun x) = f4.toFun (c.toFun x))
    (s4 : ∀ x, d'.toFun (f4.toFun x) = f5.toFun (d.toFun x))
    (h1 : IsSurjective f1) (h2 : IsBijective f2) (h4 : IsBijective f4) (h5 : IsInjective f5) :
    IsBijective f3 := by
  constructor
  · apply inj_of_ker
    intro x hx
    have h := s3 x
    rw [hx, c'.map_zero] at h
    obtain ⟨y, rfl⟩ := e2.2 x (ker_of_inj h4.1 h.symm)
    have h := s2 y
    rw [hx] at h
    obtain ⟨z, hz⟩ := e1'.2 _ h
    obtain ⟨t, rfl⟩ := h1 z
    rw [s1] at hz
    rw [← h2.1 _ _ hz, e1.1]
  · intro y
    obtain ⟨u, hu⟩ := h4.2 (c'.toFun y)
    have h := s4 u
    rw [hu, e3'.1 y] at h
    obtain ⟨x, hx⟩ := e3.2 u (ker_of_inj h5 h.symm)
    have h : c'.toFun (B3.add y (B3.neg (f3.toFun x))) = B4.zero := by
      rw [c'.map_add, c'.map_neg, s3, hx, hu, add_right_neg]
    obtain ⟨z, hz⟩ := e2'.2 _ h
    obtain ⟨t, rfl⟩ := h2.2 z
    refine ⟨A3.add x (b.toFun t), ?_⟩
    rw [f3.map_add, ← s2, hz, recomb]

theorem bij_zero {A B : AbGroup} (f : AbHom A B) (hA : IsZeroAb A) (hB : IsZeroAb B) :
    IsBijective f :=
  ⟨fun x y _ => by rw [hA x, hA y], fun y => ⟨A.zero, by rw [hB y, f.map_zero]⟩⟩

theorem part2 (E : ExtComparison) (hE : HasLeftEffaceability E) :
    ∀ (k : Nat) (M N : E.Obj), IsBijective (E.eta k M N) := by
  intro k
  induction k with
  | zero => exact E.eta_zero_bij
  | succ k ih =>
    intro M N
    obtain ⟨K, P, hS, hz⟩ := hE M
    obtain ⟨iB, pB, dB, iB1, iA, pA, dA, iA1, _, b2, b3, _, a2, a3, _, s2, s3, s4⟩ :=
      E.lesLeft hS N k
    have zB := (hz N k).1
    have zA := (hz N k).2
    exact five (d := AbHom.id _) (d' := AbHom.id _) b2 b3
      ⟨fun x => zB _, fun y _ => ⟨(E.extB (k+1) M N).zero, by rw [zB y, iB1.map_zero]⟩⟩
      a2 a3
      ⟨fun x => zA _, fun y _ => ⟨(E.extA (k+1) M N).zero, by rw [zA y, iA1.map_zero]⟩⟩
      s2 s3 s4 (fun x => rfl) (ih P N).2 (ih K N) (bij_zero _ zB zA) (bij_zero _ zB zA).1

theorem part3 (E : ExtComparison) (ClassC : E.Obj → Prop)
    (hC : ∀ (k : Nat) (M C : E.Obj), ClassC C → IsBijective (E.eta k M C))
    {r : Nat} {N : E.Obj} (h : HasFiniteRightRes E ClassC r N) :
    ∀ (k : Nat) (M : E.Obj), IsBijective (E.eta k M N) := by
  induction h with
  | zero h => exact fun k M => hC k M _ h
  | succ h hS _ ih =>
    intro k M
    cases k with
    | zero => exact E.eta_zero_bij _ _
    | succ k =>
      obtain ⟨iB, pB, dB, iB1, pB1, iA, pA, dA, iA1, pA1, _, b2, b3, b4, _, a2, a3, a4,
        _, s2, s3, s4, s5⟩ := E.lesRight hS M k
      exact five b2 b3 b4 a2 a3 a4 s2 s3 s4 s5 (hC k M _ h).2 (ih k M) (hC (k+1) M _ h)
        (ih (k+1) M).1

/-! Triangulated part -/

theorem zero_comp (C : TriangulatedCat) {X Y Z : C.Obj} (f : (C.hom X Y).G) :
    C.comp (C.hom Y Z).zero f = (C.hom X Z).zero := by
  rw [← C.precompHom_toFun, AbHom.map_zero]

theorem comp_zero (C : TriangulatedCat) {X Y Z : C.Obj} (f : (C.hom Y Z).G) :
    C.comp f (C.hom X Y).zero = (C.hom X Z).zero := by
  rw [← C.postcompHom_toFun, AbHom.map_zero]

theorem add_comp (C : TriangulatedCat) {X Y Z : C.Obj} (g h : (C.hom Y Z).G) (f : (C.hom X Y).G) :
    C.comp ((C.hom Y Z).add g h) f = (C.hom X Z).add (C.comp g f) (C.comp h f) := by
  simp only [← C.precompHom_toFun, AbHom.map_add]

theorem neg_comp (C : TriangulatedCat) {X Y Z : C.Obj} (g : (C.hom Y Z).G) (f : (C.hom X Y).G) :
    C.comp ((C.hom Y Z).neg g) f = (C.hom X Z).neg (C.comp g f) := by
  simp only [← C.precompHom_toFun, AbHom.map_neg]

theorem comp_add (C : TriangulatedCat) {X Y Z : C.Obj} (f : (C.hom Y Z).G) (g h : (C.hom X Y).G) :
    C.comp f ((C.hom X Y).add g h) = (C.hom X Z).add (C.comp f g) (C.comp f h) := by
  simp only [← C.postcompHom_toFun, AbHom.map_add]

theorem comp_neg (C : TriangulatedCat) {X Y Z : C.Obj} (f : (C.hom Y Z).G) (g : (C.hom X Y).G) :
    C.comp f ((C.hom X Y).neg g) = (C.hom X Z).neg (C.comp f g) := by
  simp only [← C.postcompHom_toFun, AbHom.map_neg]

theorem contra (C : TriangulatedCat) {X Y Z : C.Obj} {u : (C.hom X Y).G} {v : (C.hom Y Z).G}
    {w : (C.hom Z (C.shift 1 X)).G} (h : C.DistTri u v w) (W : C.Obj) :
    ((∀ g : (C.hom Z W).G, C.comp (C.comp g v) u = (C.hom X W).zero) ∧
     (∀ g : (C.hom Y W).G, C.comp g u = (C.hom X W).zero → ∃ k : (C.hom Z W).G, C.comp k v = g)) ∧
    ((∀ g : (C.hom (C.shift 1 X) W).G, C.comp (C.comp g w) v = (C.hom Y W).zero) ∧
     (∀ g : (C.hom Z W).G, C.comp g v = (C.hom Y W).zero →
        ∃ k : (C.hom (C.shift 1 X) W).G, C.comp k w = g)) ∧
    ((∀ g : (C.hom Y W).G, C.comp ((C.shiftHom 1 X W).toFun (C.comp g u)) w
        = (C.hom Z (C.shift 1 W)).zero) ∧
     (∀ g : (C.hom X W).G, C.comp ((C.shiftHom 1 X W).toFun g) w = (C.hom Z (C.shift 1 W)).zero →
        ∃ k : (C.hom Y W).G, C.comp k u = g)) := by
  have := C.hom_contra_exact h W
  simpa only [IsExactAt, AbHom.comp, C.precompHom_toFun] using this

theorem cov (C : TriangulatedCat) {X Y Z : C.Obj} {u : (C.hom X Y).G} {v : (C.hom Y Z).G}
    {w : (C.hom Z (C.shift 1 X)).G} (h : C.DistTri u v w) (W : C.Obj) :
    ((∀ g : (C.hom W X).G, C.comp v (C.comp u g) = (C.hom W Z).zero) ∧
     (∀ g : (C.hom W Y).G, C.comp v g = (C.hom W Z).zero → ∃ k : (C.hom W X).G, C.comp u k = g)) ∧
    ((∀ g : (C.hom W Y).G, C.comp w (C.comp v g) = (C.hom W (C.shift 1 X)).zero) ∧
     (∀ g : (C.hom W Z).G, C.comp w g = (C.hom W (C.shift 1 X)).zero →
        ∃ k : (C.hom W Y).G, C.comp v k = g)) ∧
    ((∀ g : (C.hom W Z).G, C.comp ((C.shiftHom 1 X Y).toFun u) (C.comp w g)
        = (C.hom W (C.shift 1 Y)).zero) ∧
     (∀ g : (C.hom W (C.shift 1 X)).G,
        C.comp ((C.shiftHom 1 X Y).toFun u) g = (C.hom W (C.shift 1 Y)).zero →
        ∃ k : (C.hom W Z).G, C.comp w k = g)) := by
  have := C.hom_cov_exact h W
  simpa only [IsExactAt, AbHom.comp, C.postcompHom_toFun] using this

/-! cast lemmas -/

theorem cast_bij (C : TriangulatedCat) {A A' B B' : C.Obj} (e : A = A') (e2 : B = B')
    {S T U : AbGroup} (m : AbHom S (C.hom A B)) (s : AbHom T S) (t : AbHom T U)
    (q : AbHom U (C.hom A' B'))
    (hs : IsBijective s) (hq : IsBijective q)
    (h : ∀ f, e2 ▸ e ▸ (m.toFun (s.toFun f)) = q.toFun (t.toFun f)) :
    IsBijective t ↔ IsBijective m := by
  subst e; subst e2
  have h : ∀ f, m.toFun (s.toFun f) = q.toFun (t.toFun f) := h
  constructor
  · intro ht
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := hs.2 x
      obtain ⟨y, rfl⟩ := hs.2 y
      rw [h, h] at hxy
      rw [ht.1 _ _ (hq.1 _ _ hxy)]
    · intro y
      obtain ⟨y, rfl⟩ := hq.2 y
      obtain ⟨y, rfl⟩ := ht.2 y
      exact ⟨_, h y⟩
  · intro hm
    constructor
    · intro x y hxy
      apply hs.1; apply hm.1
      rw [h, h, hxy]
    · intro y
      obtain ⟨x, hx⟩ := hm.2 (q.toFun y)
      obtain ⟨x, rfl⟩ := hs.2 x
      rw [h] at hx
      exact ⟨x, hq.1 _ _ hx⟩

theorem bij_shift {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2) (k : Int)
    (X Y : C1.Obj) : IsBijective (Φ.mapHom X Y) ↔
      IsBijective (Φ.mapHom (C1.shift k X) (C1.shift k Y)) :=
  cast_bij C2 (Φ.shift_comm k X) (Φ.shift_comm k Y) _ _ _ _
    (C1.shiftHom_bij k X Y) (C2.shiftHom_bij k _ _) (Φ.map_shiftHom k X Y)

theorem cast1 (C : TriangulatedCat) {Z A A' W : C.Obj} (e : A = A') (w : (C.hom Z A).G)
    (k : (C.hom A' W).G) : ∃ k' : (C.hom A W).G, C.comp k (e ▸ w) = C.comp k' w := by
  subst e; exact ⟨k, rfl⟩

theorem cast2 (C : TriangulatedCat) {Z A A' B B' : C.Obj} (e : A = A') (e2 : B = B')
    (w : (C.hom Z A).G) (m : (C.hom A B).G) (t : (C.hom A' B').G) (h : e2 ▸ e ▸ m = t)
    (h0 : C.comp t (e ▸ w) = (C.hom Z B').zero) : C.comp m w = (C.hom Z B).zero := by
  subst e; subst e2; subst h; exact h0

theorem cast3 (C : TriangulatedCat) {Z A A' W : C.Obj} (e : A = A') (w : (C.hom Z A).G)
    (g : (C.hom W Z).G) (h : C.comp (e ▸ w) g = (C.hom W A').zero) :
    C.comp w g = (C.hom W A).zero := by
  subst e; exact h

theorem cast4 (C : TriangulatedCat) {Z A A' B B' : C.Obj} (e : A = A') (e2 : B = B')
    (w : (C.hom Z B).G) (m : (C.hom A B).G) (t : (C.hom A' B').G) (h : e2 ▸ e ▸ m = t)
    (z : (C.hom A' Z).G) (h0 : C.comp (e2 ▸ w) z = t) : ∃ z' : (C.hom A Z).G, C.comp w z' = m := by
  subst e; subst e2; subst h; exact ⟨z, h0⟩

theorem cast5 (C : TriangulatedCat) {Z A A' : C.Obj} (e : A = A') (t : (C.hom Z A').G) :
    ∃ m : (C.hom Z A).G, e ▸ m = t := by
  subst e; exact ⟨t, rfl⟩

theorem stepX {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2) {X Y Z W : C1.Obj}
    {u : (C1.hom X Y).G} {v : (C1.hom Y Z).G} {w : (C1.hom Z (C1.shift 1 X)).G}
    (h : C1.DistTri u v w) (h1 : IsBijective (Φ.mapHom (C1.shift 1 X) W))
    (h2 : IsBijective (Φ.mapHom Z W)) (h4 : IsBijective (Φ.mapHom X W))
    (h5 : IsBijective (Φ.mapHom Z (C1.shift 1 W))) : IsBijective (Φ.mapHom Y W) := by
  have T := contra C1 h W
  have T' := contra C2 (Φ.map_distTri h) (Φ.obj W)
  constructor
  · apply inj_of_ker
    intro g hg
    have a : C1.comp g u = (C1.hom X W).zero := by
      apply ker_of_inj h4.1
      rw [Φ.map_comp, hg, zero_comp]
    obtain ⟨k, rfl⟩ := T.1.2 g a
    rw [Φ.map_comp] at hg
    obtain ⟨l, hl⟩ := T'.2.1.2 _ hg
    obtain ⟨l', hl'⟩ := cast1 C2 (Φ.shift_comm 1 X) ((Φ.mapHom _ _).toFun w) l
    rw [hl'] at hl
    obtain ⟨l1, rfl⟩ := h1.2 l'
    rw [← Φ.map_comp] at hl
    rw [← h2.1 _ _ hl, T.2.1.1]
  · intro g
    obtain ⟨f, hf⟩ := h4.2 (C2.comp g ((Φ.mapHom X Y).toFun u))
    have a := T'.2.2.1 g
    rw [← hf] at a
    have b := cast2 C2 (Φ.shift_comm 1 X) (Φ.shift_comm 1 W) _ _ _ (Φ.map_shiftHom 1 X W f) a
    rw [← Φ.map_comp] at b
    obtain ⟨g1, rfl⟩ := T.2.2.2 f (ker_of_inj h5.1 b)
    rw [Φ.map_comp] at hf
    obtain ⟨k, hk⟩ := T'.1.2 ((C2.hom _ _).add g ((C2.hom _ _).neg ((Φ.mapHom _ _).toFun g1)))
      (by rw [add_comp, neg_comp, hf, add_right_neg])
    obtain ⟨k, rfl⟩ := h2.2 k
    refine ⟨(C1.hom _ _).add g1 (C1.comp k v), ?_⟩
    rw [AbHom.map_add, Φ.map_comp, hk, recomb]

theorem stepY {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2) {X Y Z W : C1.Obj}
    {u : (C1.hom X Y).G} {v : (C1.hom Y Z).G} {w : (C1.hom Z (C1.shift 1 X)).G}
    (h : C1.DistTri u v w) (h1 : IsBijective (Φ.mapHom (C1.shift 1 W) Z))
    (h2 : IsBijective (Φ.mapHom W X)) (h4 : IsBijective (Φ.mapHom W Z))
    (h5 : IsBijective (Φ.mapHom W (C1.shift 1 X))) : IsBijective (Φ.mapHom W Y) := by
  have T := cov C1 h W
  have T' := cov C2 (Φ.map_distTri h) (Φ.obj W)
  constructor
  · apply inj_of_ker
    intro g hg
    have a : C1.comp v g = (C1.hom W Z).zero := by
      apply ker_of_inj h4.1
      rw [Φ.map_comp, hg, comp_zero]
    obtain ⟨f, rfl⟩ := T.1.2 g a
    rw [Φ.map_comp] at hg
    have hg2 := congrArg (C2.shiftHom 1 _ _).toFun hg
    rw [C2.shiftHom_comp, AbHom.map_zero] at hg2
    obtain ⟨z, hz⟩ := (cov C2 (Φ.map_distTri h) (C2.shift 1 (Φ.obj W))).2.2.2 _ hg2
    obtain ⟨z', hz'⟩ := cast4 C2 (Φ.shift_comm 1 W) (Φ.shift_comm 1 X) _ _ _
      (Φ.map_shiftHom 1 W X f) z hz
    obtain ⟨z1, rfl⟩ := h1.2 z'
    rw [← Φ.map_comp] at hz'
    have e := ((bij_shift Φ 1 W X).1 h2).1 _ _ hz'
    have e2 := (cov C1 h (C1.shift 1 W)).2.2.1 z1
    rw [e, ← C1.shiftHom_comp] at e2
    exact ker_of_inj (C1.shiftHom_bij 1 _ _).1 e2
  · intro g
    obtain ⟨f, hf⟩ := h4.2 (C2.comp ((Φ.mapHom Y Z).toFun v) g)
    have a := T'.2.1.1 g
    rw [← hf] at a
    have b := cast3 C2 (Φ.shift_comm 1 X) _ _ a
    rw [← Φ.map_comp] at b
    obtain ⟨g1, rfl⟩ := T.2.1.2 f (ker_of_inj h5.1 b)
    rw [Φ.map_comp] at hf
    obtain ⟨k, hk⟩ := T'.1.2 ((C2.hom _ _).add g ((C2.hom _ _).neg ((Φ.mapHom _ _).toFun g1)))
      (by rw [comp_add, comp_neg, hf, add_right_neg])
    obtain ⟨k, rfl⟩ := h2.2 k
    refine ⟨(C1.hom _ _).add g1 (C1.comp u k), ?_⟩
    rw [AbHom.map_add, Φ.map_comp, hk, recomb]

theorem shift_split (C : TriangulatedCat) (a k : Int) (N : C.Obj) :
    C.shift k N = C.shift a (C.shift (k - a) N) := by
  rw [C.shift_add]; congr 1; omega

theorem shift_back (C : TriangulatedCat) (N : C.Obj) : N = C.shift 1 (C.shift (-1) N) := by
  rw [C.shift_add]; exact (C.shift_zero N).symm

theorem ffX {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2) (Heart1 : C1.Obj → Prop)
    (H : ∀ (M N : C1.Obj), Heart1 M → Heart1 N → ∀ k : Int,
        IsBijective (Φ.mapHom M (C1.shift k N))) {d : Nat} {X : C1.Obj}
    (hX : GenByTrunc C1 Heart1 d X) :
    ∀ N, Heart1 N → ∀ k : Int, IsBijective (Φ.mapHom X (C1.shift k N)) := by
  induction hX with
  | base M a hM =>
    intro N hN k
    rw [shift_split C1 a k N]
    exact (bij_shift Φ a _ _).1 (H M N hM hN _)
  | step h _ _ ihX ihZ =>
    intro N hN k
    refine stepX Φ h ?_ (ihZ N hN k) (ihX N hN k) ?_
    · rw [shift_split C1 1 k N]
      exact (bij_shift Φ 1 _ _).1 (ihX N hN _)
    · rw [C1.shift_add]; exact ihZ N hN _

theorem ffY {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2) (Heart1 : C1.Obj → Prop)
    (H : ∀ N, Heart1 N → ∀ (k : Int) (W : C1.Obj), IsBijective (Φ.mapHom W (C1.shift k N)))
    {d : Nat} {Y : C1.Obj} (hY : GenByTrunc C1 Heart1 d Y) :
    ∀ W, IsBijective (Φ.mapHom W Y) := by
  induction hY with
  | base M a hM => exact H M hM a
  | step h _ _ ihX ihZ =>
    intro W
    refine stepY Φ h (ihZ _) (ihX _) (ihZ _) ?_
    rw [shift_back C1 W]
    exact (bij_shift Φ 1 _ _).1 (ihX _)

theorem esurj {C1 C2 : TriangulatedCat} (Φ : TriangulatedFunctor C1 C2)
    (Heart2 : C2.Obj → Prop)
    (H : ∀ Y : C2.Obj, Heart2 Y → ∃ M : C1.Obj, TriIso C2 (Φ.obj M) Y)
    (F : ∀ X Y : C1.Obj, IsBijective (Φ.mapHom X Y))
    {d : Nat} {Y : C2.Obj} (hY : GenByTrunc C2 Heart2 d Y) :
    ∃ X : C1.Obj, TriIso C2 (Φ.obj X) Y := by
  induction hY with
  | base M a hM =>
    obtain ⟨N, f, g, h1, h2⟩ := H M hM
    refine ⟨C1.shift a N, ?_⟩
    rw [Φ.shift_comm]
    refine ⟨(C2.shiftHom a _ _).toFun f, (C2.shiftHom a _ _).toFun g, ?_, ?_⟩
    · rw [← C2.shiftHom_comp, h1, C2.shiftHom_id]
    · rw [← C2.shiftHom_comp, h2, C2.shiftHom_id]
  | @step d X Y Z u v w h _ _ ihX ihZ =>
    obtain ⟨X', fx, gx, x1, x2⟩ := ihX
    obtain ⟨Z', fz, gz, z1, z2⟩ := ihZ
    obtain ⟨m, hm⟩ := cast5 C2 (Φ.shift_comm 1 X')
      (C2.comp ((C2.shiftHom 1 _ _).toFun gx) (C2.comp w fz))
    obtain ⟨w1, rfl⟩ := (F _ _).2 m
    obtain ⟨Y', u', v', h'⟩ := C1.cone_exists w1
    refine ⟨Y', Φ.cone_iso_of_ends (Φ.map_distTri h') h fx gx x1 x2 fz gz z1 z2 ?_⟩
    rw [hm, ← C2.comp_assoc, ← C2.shiftHom_comp, x2, C2.shiftHom_id, C2.comp_id_left]

/-! Cech -/

theorem abSum_congr (A : AbGroup) (m : Nat) (f g : Fin m → A.G) (h : ∀ i, f i = g i) :
    abSum A m f = abSum A m g := by rw [funext h]

theorem abSum_first (A : AbGroup) (m : Nat) (f : Fin (m + 1) → A.G) :
    abSum A (m + 1) f = A.add (f ⟨0, Nat.succ_pos m⟩)
      (abSum A m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  induction m with
  | zero => simp only [abSum]; rw [A.zero_add, A.add_zero]
  | succ m ih =>
    rw [abSum, ih, A.add_assoc]
    rfl

theorem abSum_neg (A : AbGroup) (m : Nat) (f : Fin m → A.G) :
    abSum A m (fun i => A.neg (f i)) = A.neg (abSum A m f) := by
  induction m with
  | zero => exact (neg_zero A).symm
  | succ m ih => simp only [abSum]; rw [neg_add, ih]

theorem altSign_succ (A : AbGroup) (j : Nat) (x : A.G) :
    altSign A (j + 1) x = A.neg (altSign A j x) := by
  unfold altSign
  by_cases h : j % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega), neg_neg]

theorem omit_prepend {r p : Nat} (i0 : Fin (r + 1)) (tup : Fin (p + 2) → Fin (r + 1))
    (j : Fin (p + 2)) :
    (fun i => prependCoord i0 tup (omitCoord ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i)) =
      prependCoord i0 (fun i => tup (omitCoord j i)) := by
  funext i
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => simp [omitCoord, prependCoord]; rfl
  | succ i =>
    by_cases h : i < j.val
    · simp [omitCoord, prependCoord, h]
    · simp [omitCoord, prependCoord, h]

theorem cech1 (A : AbGroup) (r p : Nat) (i0 : Fin (r + 1)) (f : CechCochain A r (p + 1))
    (tup : Fin (p + 2) → Fin (r + 1)) :
    A.add (cechDiff A r p (cechHomotopy A r p i0 f) tup)
      (cechHomotopy A r (p + 1) i0 (cechDiff A r (p + 1) f) tup) = f tup := by
  have e : cechHomotopy A r (p + 1) i0 (cechDiff A r (p + 1) f) tup =
      A.add (f tup) (A.neg (cechDiff A r p (cechHomotopy A r p i0 f) tup)) := by
    unfold cechHomotopy cechDiff
    rw [abSum_first, ← abSum_neg]
    congr 1
    apply abSum_congr
    intro j
    rw [altSign_succ]
    congr 2
    exact congrArg f (omit_prepend i0 tup j)
  rw [e, recomb]

theorem cech0 (A : AbGroup) (r : Nat) (i0 : Fin (r + 1)) (f : CechCochain A r 0)
    (tup : Fin 1 → Fin (r + 1)) :
    A.add (cechAug A r (f (fun _ => i0)) tup)
      (cechHomotopy A r 0 i0 (cechDiff A r 0 f) tup) = f tup := by
  have e : cechHomotopy A r 0 i0 (cechDiff A r 0 f) tup =
      A.add (f tup) (A.neg (f (fun _ => i0))) := by
    unfold cechHomotopy cechDiff
    rw [abSum_first, abSum_first]
    have e1 : (fun i => prependCoord i0 tup (omitCoord (⟨0, by omega⟩ : Fin 2) i)) = tup := by
      funext i
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := by omega
      rfl
    have e2 : (fun i => prependCoord i0 tup (omitCoord (⟨1, by omega⟩ : Fin 2) i))
        = fun _ => i0 := by
      funext i
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := by omega
      rfl
    show A.add (f (fun i => prependCoord i0 tup (omitCoord (⟨0, by omega⟩ : Fin 2) i)))
      (A.add (A.neg (f (fun i => prependCoord i0 tup (omitCoord (⟨1, by omega⟩ : Fin 2) i))))
        A.zero) = _
    rw [e1, e2, A.add_zero]
  rw [e]
  exact recomb A _ _

/-! Cusp -/

theorem cauchy_ind (s : Nat) (b : Nat → Int) (n k : Nat) :
    cauchySum (fun i => if i = s then 1 else 0) b n k = if s ≤ k then b (n - s) else 0 := by
  induction k with
  | zero =>
    by_cases h : s = 0
    · subst h; simp [cauchySum]
    · have : ¬ (0 = s) := fun e => h e.symm
      simp [cauchySum, h, this]
  | succ k ih =>
    simp only [cauchySum, ih]
    by_cases h : k + 1 = s
    · subst h
      have : ¬ (k + 1 ≤ k) := by omega
      simp [this]
    · by_cases h2 : s ≤ k
      · have : s ≤ k + 1 := by omega
        simp [h, h2, this]
      · have : ¬ s ≤ k + 1 := by omega
        simp [h, h2, this]

theorem mulX (q : CuspPoly) (n : Nat) :
    (cuspMul cuspX q).coeff n = if 2 ≤ n then q.coeff (n - 2) else 0 := cauchy_ind 2 _ n n

theorem mulY (q : CuspPoly) (n : Nat) :
    (cuspMul cuspY q).coeff n = if 3 ≤ n then q.coeff (n - 3) else 0 := cauchy_ind 3 _ n n

theorem cusp_eq (n : Nat) :
    (cuspMul cuspY cuspY).coeff n = (cuspMul cuspX (cuspMul cuspX cuspX)).coeff n := by
  rw [mulY, mulX, mulX]
  simp only [cuspX, cuspY]
  repeat' split
  all_goals first | rfl | omega

theorem euler_sum (a b : Nat → Int) (n k : Nat) (h : k ≤ n) :
    (n : Int) * cauchySum a b n k =
      cauchySum a (fun i => (i : Int) * b i) n k + cauchySum (fun i => (i : Int) * a i) b n k := by
  induction k with
  | zero => simp only [cauchySum]; grind
  | succ k ih =>
    have ih := ih (by omega)
    have e : ((n - (k + 1) : Nat) : Int) = (n : Int) - ((k + 1 : Nat) : Int) := by omega
    simp only [cauchySum]
    rw [e, Int.mul_add, ih]
    grind

/-! Integers into a group -/

theorem int_step (P : Int → Prop) (h0 : P 0) (h1 : ∀ n, P n → P (n + 1))
    (h2 : ∀ n, P (n + 1) → P n) : ∀ n, P n := by
  have a : ∀ m : Nat, P m := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih => exact h1 _ ih
  have b : ∀ m : Nat, P (-(m : Int)) := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      apply h2
      have : -((m + 1 : Nat) : Int) + 1 = -(m : Int) := by omega
      rw [this]; exact ih
  intro n
  by_cases h : 0 ≤ n
  · have := a n.toNat
    rwa [Int.toNat_of_nonneg h] at this
  · have := b (-n).toNat
    rwa [Int.toNat_of_nonneg (by omega), Int.neg_neg] at this

def nm (A : AbGroup) (e : A.G) : Nat → A.G
  | 0 => A.zero
  | n + 1 => A.add (nm A e n) e

def zm (A : AbGroup) (e : A.G) : Int → A.G
  | Int.ofNat n => nm A e n
  | Int.negSucc n => A.neg (nm A e (n + 1))

theorem zm_succ (A : AbGroup) (e : A.G) (n : Int) : zm A e (n + 1) = A.add (zm A e n) e := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      show A.zero = A.add (A.neg (A.add A.zero e)) e
      rw [A.zero_add, A.add_left_neg]
    | succ n =>
      have : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [this]
      show A.neg (nm A e (n + 1)) = A.add (A.neg (A.add (nm A e (n + 1)) e)) e
      rw [neg_add, A.add_assoc, A.add_left_neg, A.add_zero]

theorem add_cancel (A : AbGroup) {x y e : A.G} (h : A.add x e = A.add y e) : x = y := by
  have := congrArg (fun t => A.add t (A.neg e)) h
  simpa only [A.add_assoc, add_right_neg, A.add_zero] using this

theorem zm_add (A : AbGroup) (e : A.G) (m n : Int) :
    zm A e (m + n) = A.add (zm A e m) (zm A e n) := by
  refine int_step (fun n => zm A e (m + n) = A.add (zm A e m) (zm A e n)) ?_ ?_ ?_ n
  · show zm A e (m + 0) = A.add _ A.zero
    rw [Int.add_zero, A.add_zero]
  · intro n h
    show zm A e (m + (n + 1)) = _
    rw [← Int.add_assoc, zm_succ, zm_succ, h, A.add_assoc]
  · intro n h
    have h : zm A e (m + (n + 1)) = A.add (zm A e m) (zm A e (n + 1)) := h
    rw [← Int.add_assoc, zm_succ, zm_succ, ← A.add_assoc] at h
    exact add_cancel A h

def zmHom (A : AbGroup) (e : A.G) : AbHom intAb A where
  toFun := zm A e
  map_zero := rfl
  map_add := zm_add A e
  map_neg x := by
    symm
    apply neg_uniq
    exact (zm_add A e (Int.neg x) x).symm.trans (congrArg (zm A e) (Int.add_left_neg x))

theorem zm_sec (A : AbGroup) (p : AbHom A intAb) (e : A.G) (h : p.toFun e = (1 : Int)) (x : Int) :
    p.toFun (zm A e x) = x := by
  have s : ∀ n, p.toFun (zm A e (n + 1)) = (show Int from p.toFun (zm A e n)) + 1 := by
    intro n
    rw [zm_succ, p.map_add, h]; rfl
  refine int_step (fun x => p.toFun (zm A e x) = x) p.map_zero ?_ ?_ x
  · intro n hn
    show p.toFun (zm A e (n + 1)) = n + 1
    rw [s]
    exact congrArg (fun t : Int => t + 1) hn
  · intro n hn
    have hn : p.toFun (zm A e (n + 1)) = n + 1 := hn
    rw [s] at hn
    exact (Int.add_left_inj 1).1 hn

theorem split6 (E : QuiverRep) (p : QuiverHom E repS0) (hE : InThickB E)
    (hp : IsSurjective p.f0) :
    ∃ s : QuiverHom repS0 E, ∀ x : intAb.G, p.f0.toFun (s.f0.toFun x) = x := by
  obtain ⟨e, he⟩ := hp (1 : Int)
  refine ⟨⟨zmHom E.V0 e, AbHom.zero _ _, AbHom.zero _ _, ?_, ?_⟩, zm_sec E.V0 p.f0 e he⟩
  · intro x; exact (hE _).symm
  · intro x; exact E.b.map_zero.symm

theorem zinj {B : AbGroup} (f : AbHom zeroAb B) : IsInjective f := fun _ _ _ => rfl

end P322970

open OMA.S_mo_322970 P322970 in
theorem OMA.solution : type_of% @OMA.S_mo_322970.main := by
  refine ⟨?_, part2, ?_, fun A r i0 => ⟨cech0 A r i0, fun p => cech1 A r p i0⟩,
    ⟨cusp_eq, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ?_, split6, ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro C1 C2 Φ H1 H2 g1 g2 hs hb
    have F : ∀ X Y : C1.Obj, IsBijective (Φ.mapHom X Y) := by
      intro X Y
      obtain ⟨d, hd⟩ := g1 Y
      refine ffY Φ H1 ?_ hd X
      intro N hN k W
      obtain ⟨d, hd⟩ := g1 W
      exact ffX Φ H1 hb hd N hN k
    refine ⟨F, fun Y => ?_⟩
    obtain ⟨d, hd⟩ := g2 Y
    exact esurj Φ H2 (fun Y hY => (hs Y hY).imp fun _ h => h.2) F hd
  · intro E ClassC hC hr k M N
    obtain ⟨r, h⟩ := hr N
    exact part3 E ClassC hC h k M
  · intro p q hp hq
    have hp : p.coeff 0 = 0 := hp
    have hq : q.coeff 0 = 0 := hq
    constructor <;> simp [cuspMul, cauchySum, hp, hq, p.vanish_one, q.vanish_one]
  · intro a b
    exact ⟨⟨fun n => if n = 2 then a else if n = 3 then b else 0, rfl⟩, rfl, rfl, rfl⟩
  · intro p q n
    exact Int.mul_add _ _ _
  · intro p q n
    exact euler_sum p.coeff q.coeff n n (Nat.le_refl n)
  · decide
  · intro U W Q i p h hU hQ y
    obtain ⟨x, rfl⟩ := h.2.1.2.1.2 y (hQ _)
    rw [hU x, i.f1.map_zero]
  · exact zinj _
  · exact ⟨fun _ => rfl, fun y _ => ⟨PUnit.unit, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun y h => ⟨PUnit.unit, h.symm⟩⟩
  · exact fun y => ⟨y, rfl⟩
  · exact zinj _
  · exact ⟨fun _ => rfl, fun y h => ⟨PUnit.unit, h.symm⟩⟩
  · exact ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
  · exact fun y => ⟨(0 : Int), rfl⟩
  · exact fun _ _ h => h
  · exact ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun y _ => ⟨(0 : Int), rfl⟩⟩
  · exact fun y => ⟨PUnit.unit, rfl⟩
  · intro B g hB hs
    obtain ⟨x, hx⟩ := hs (1 : Int)
    have h := g.comm_a x
    rw [hB (B.a.toFun x), g.f1.map_zero] at h
    have hx : g.f0.toFun x = (1 : Int) := hx
    have h : (0 : Int) = g.f0.toFun x := h
    rw [hx] at h
    exact absurd h (by decide)
