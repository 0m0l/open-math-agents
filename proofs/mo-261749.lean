import OMAStatements.S_mo_261749
import Mathlib

-- Problem: mo-261749
-- Upstream: https://mathoverflow.net/questions/261749
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol
open OMA.S_mo_261749

theorem dual_ext {k : Type} [CommRing k] {A : AssocAlg k} {f g : DualElem A}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  simp only [DualElem.mk.injEq]
  funext x
  exact h x

theorem mod_cancel {k : Type} [CommRing k] {Λ : AssocAlg k} (X : LeftMod Λ) (x : X.Carrier)
    (h : X.add x x = x) : x = X.zero := by
  have h1 := congrArg (X.add (X.neg x)) h
  rw [← X.add_assoc, X.neg_add_cancel, X.zero_add] at h1
  exact h1

theorem act_zero {k : Type} [CommRing k] {Λ : AssocAlg k} (X : LeftMod Λ) (r : Λ.Carrier) :
    X.act r X.zero = X.zero := by
  apply mod_cancel
  rw [← X.act_add, X.zero_add]

theorem zero_act {k : Type} [CommRing k] {Λ : AssocAlg k} (X : LeftMod Λ) (x : X.Carrier) :
    X.act Λ.zero x = X.zero := by
  apply mod_cancel
  rw [← X.add_act, Λ.zero_add]

theorem hom_zero {k : Type} [CommRing k] {Λ : AssocAlg k} {X Y : LeftMod Λ} (f : ModHom X Y) :
    f.toFun X.zero = Y.zero := by
  apply mod_cancel
  rw [← f.map_add, X.zero_add]

theorem splitG {k : Type} [CommRing k] {Λ : AssocAlg k} {M E N : LeftMod Λ}
    (ses : ShortExactSeq M E N) (n0 : N.Carrier) (e : E.Carrier)
    (he : ses.proj.toFun e = n0)
    (hgen : ∀ n, ∃ l, N.act l n0 = n)
    (hwd : ∀ l m, N.act l n0 = N.act m n0 → E.act l e = E.act m e) : IsSplit ses := by
  refine ⟨⟨fun n => E.act (Classical.choose (hgen n)) e, ?_, ?_⟩, ?_⟩
  · intro x y
    show E.act (Classical.choose (hgen (N.add x y))) e =
      E.add (E.act (Classical.choose (hgen x)) e) (E.act (Classical.choose (hgen y)) e)
    rw [← E.add_act]
    apply hwd
    rw [Classical.choose_spec (hgen (N.add x y)), N.add_act, Classical.choose_spec (hgen x),
      Classical.choose_spec (hgen y)]
  · intro r x
    show E.act (Classical.choose (hgen (N.act r x))) e =
      E.act r (E.act (Classical.choose (hgen x)) e)
    rw [← E.mul_act]
    apply hwd
    rw [Classical.choose_spec (hgen (N.act r x)), N.mul_act, Classical.choose_spec (hgen x)]
  · intro n
    show ses.proj.toFun (E.act (Classical.choose (hgen n)) e) = n
    rw [ses.proj.map_act, he, Classical.choose_spec (hgen n)]

theorem part2 {k : Type} [CommRing k] (Λ : AssocAlg k) (e : Λ.Carrier) (he : Λ.mul e e = e)
    (M E : LeftMod Λ) (ses : ShortExactSeq M E (projMod Λ e)) : IsSplit ses := by
  obtain ⟨ε, hε⟩ := ses.proj_surjective ⟨e, he⟩
  refine splitG ses ⟨e, he⟩ (E.act e ε) ?_ ?_ ?_
  · rw [ses.proj.map_act, hε]
    exact Subtype.ext he
  · intro n
    exact ⟨n.1, Subtype.ext n.2⟩
  · intro l m h
    have h' : Λ.mul l e = Λ.mul m e := congrArg Subtype.val h
    rw [← E.mul_act, ← E.mul_act, h']

theorem frob_eq {k : Type} [CommRing k] (A : AssocAlg k) (x y : A.Carrier × DualElem A) :
    frobForm A x y = y.2.toFun x.1 + x.2.toFun y.1 := by
  show y.2.toFun (A.mul A.one x.1) + x.2.toFun (A.mul y.1 A.one) = _
  rw [A.one_mul, A.mul_one]

theorem part1 {k : Type} [CommRing k] (A : AssocAlg k) :
      (∀ x y, frobForm A x y = frobForm A y x) ∧
      (∀ x y z, frobForm A (trivMul A x y) z = frobForm A x (trivMul A y z)) ∧
      (∀ c x y, frobForm A ((trivialExt A).smul c x) y = c * frobForm A x y) ∧
      (∀ x y z, frobForm A ((trivialExt A).add x y) z = frobForm A x z + frobForm A y z) ∧
      (DualSeparates A →
        ∀ x, (∀ y, frobForm A x y = 0) → x = (trivialExt A).zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [frob_eq, frob_eq, add_comm]
  · intro x y z
    rw [frob_eq, frob_eq]
    show z.2.toFun (A.mul x.1 y.1) + (y.2.toFun (A.mul z.1 x.1) + x.2.toFun (A.mul y.1 z.1)) =
      (z.2.toFun (A.mul x.1 y.1) + y.2.toFun (A.mul z.1 x.1)) + x.2.toFun (A.mul y.1 z.1)
    rw [add_assoc]
  · intro c x y
    rcases x with ⟨a, f⟩
    show y.2.toFun (A.mul A.one (A.smul c a)) + c * f.toFun (A.mul y.1 A.one) =
      c * (y.2.toFun (A.mul A.one a) + f.toFun (A.mul y.1 A.one))
    rw [A.one_mul, A.mul_one, A.one_mul, y.2.map_smul, mul_add]
  · intro x y z
    rcases x with ⟨a, f⟩
    rcases y with ⟨b, g⟩
    show z.2.toFun (A.mul A.one (A.add a b)) +
        (f.toFun (A.mul z.1 A.one) + g.toFun (A.mul z.1 A.one)) =
      (z.2.toFun (A.mul A.one a) + f.toFun (A.mul z.1 A.one)) +
        (z.2.toFun (A.mul A.one b) + g.toFun (A.mul z.1 A.one))
    rw [A.one_mul, A.one_mul, A.one_mul, A.mul_one, z.2.map_add, add_assoc, add_assoc,
      ← add_assoc (z.2.toFun b) (f.toFun z.1), add_comm (z.2.toFun b) (f.toFun z.1), add_assoc]
  · intro hsep x hx
    rcases x with ⟨a, f⟩
    have hf : ∀ b, f.toFun b = 0 := by
      intro b
      have h := hx (b, dualZero A)
      rw [frob_eq] at h
      have h' : 0 + f.toFun b = 0 := h
      rwa [zero_add] at h'
    have ha : a = A.zero := by
      apply hsep
      intro g
      have h := hx (A.zero, g)
      rw [frob_eq] at h
      have h' : g.toFun a + f.toFun A.zero = 0 := h
      rwa [hf, add_zero] at h'
    exact Prod.ext ha (dual_ext hf)

/-! Part 3 -/

theorem hzA1 (k : Type) [CommRing k] (f : DualElem (pathAlgA1 k)) : f.toFun (0 : k) = 0 := by
  have h2 : f.toFun ((0 : k) * 0) = 0 * f.toFun (0 : k) := f.map_smul 0 (0 : k)
  have h3 : f.toFun ((0 : k) * 0) = f.toFun (0 : k) := congrArg f.toFun (mul_zero (0 : k))
  exact h3.symm.trans (h2.trans (zero_mul _))

theorem mlc (k : Type) [CommRing k] (a b c : k) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem keyA1 (k : Type) [CommRing k] (a v w : k) (f : DualElem (pathAlgA1 k)) :
    a * v * w = v * (w * a) + f.toFun ((0 : k) * w) := by
  have h3 : f.toFun ((0 : k) * w) = 0 :=
    (congrArg f.toFun (zero_mul w)).trans (hzA1 k f)
  refine Eq.trans ?_ (congrArg (v * (w * a) + ·) h3).symm
  rw [add_zero, mul_comm w a, mul_assoc a v w, mul_comm v (a * w), mul_assoc a w v, mul_comm w v]

theorem exA1 (k : Type) [CommRing k] (f : DualElem (pathAlgA1 k)) (w : k) :
    f.toFun (1 : k) * w = f.toFun w := by
  have h : f.toFun (w * 1) = w * f.toFun (1 : k) := f.map_smul w (1 : k)
  have h3 : f.toFun (w * 1) = f.toFun w := congrArg f.toFun (mul_one w)
  exact (mul_comm _ _).trans (h.symm.trans h3)

theorem cancel1 (k : Type) [CommRing k] (x y : k) (h : x * 1 = y * 1) : x = y := by
  rwa [mul_one, mul_one] at h

theorem cancel2 (k : Type) [CommRing k] (a b c d : k) (h : a * 1 + b * 0 = c * 1 + d * 0) :
    a = c := by
  rwa [mul_one, mul_one, mul_zero, mul_zero, add_zero, add_zero] at h

theorem mzero (k : Type) [CommRing k] (a : k) : (0 : k) = a * 0 := (mul_zero a).symm

theorem zadd (k : Type) [CommRing k] : (0 : k) = 0 + 0 := (zero_add 0).symm

theorem amul (k : Type) [CommRing k] (a b c : k) : (a + b) * c = a * c + b * c := add_mul a b c

theorem zmul (k : Type) [CommRing k] (a : k) : (0 : k) * a = 0 := zero_mul a

theorem mone (k : Type) [CommRing k] (a : k) : a * 1 = a := mul_one a

theorem finA1 (k : Type) [CommRing k] (h1 : (1 : k) ≠ 0) (b a : k) (hb : b = 0)
    (ha : a = 1) (h : (0 : k) = b + 1 * (a * 1)) : False := by
  simp only [hb, ha, mul_one, zero_add] at h
  exact h1 h.symm

def vF (k : Type) [CommRing k] (v : k) : DualElem (pathAlgA1 k) where
  toFun := fun x : k => v * x
  map_add x y := mul_add v x y
  map_smul c x := mlc k v c x

theorem sepA1 (k : Type) [CommRing k] : DualSeparates (pathAlgA1 k) := by
  intro a h
  have key : ∀ x : k, (1 : k) * x = 0 → x = 0 := fun x hx => by rwa [one_mul] at hx
  exact key a (h (vF k 1))

def regMod {k : Type} [CommRing k] (Λ : AssocAlg k) : LeftMod Λ where
  Carrier := Λ.Carrier
  zero := Λ.zero
  add := Λ.add
  neg := Λ.neg
  act := Λ.mul
  add_assoc := Λ.add_assoc
  add_comm := Λ.add_comm
  zero_add := Λ.zero_add
  neg_add_cancel := Λ.neg_add_cancel
  act_add := Λ.left_distrib
  add_act := Λ.right_distrib
  mul_act := Λ.mul_assoc
  one_act := Λ.one_mul

def injA1 (k : Type) [CommRing k] :
    ModHom (simpleA1 k) (regMod (trivialExt (pathAlgA1 k))) where
  toFun v := ((0 : k), vF k v)
  map_add x y := Prod.ext (zadd k) (dual_ext fun w => amul k x y w)
  map_act r v := Prod.ext (mzero k r.1) (dual_ext fun w => keyA1 k r.1 v w r.2)

def projA1 (k : Type) [CommRing k] :
    ModHom (regMod (trivialExt (pathAlgA1 k))) (simpleA1 k) where
  toFun x := x.1
  map_add _ _ := rfl
  map_act _ _ := rfl

def sesA1 (k : Type) [CommRing k] :
    ShortExactSeq (simpleA1 k) (regMod (trivialExt (pathAlgA1 k))) (simpleA1 k) :=
  ⟨injA1 k, projA1 k,
    fun x y h => cancel1 k x y
      (congrArg (fun p : (trivialExt (pathAlgA1 k)).Carrier => p.2.toFun (1 : k)) h),
    fun n => ⟨(n, dualZero _), rfl⟩,
    fun e => by
      constructor
      · intro h
        exact ⟨e.2.toFun (1 : k), Prod.ext h.symm (dual_ext fun w => exA1 k e.2 w)⟩
      · rintro ⟨m, rfl⟩
        rfl⟩

theorem notRigidA1 (k : Type) [CommRing k] (h1 : (1 : k) ≠ 0) : ¬ IsRigid (simpleA1 k) := by
  intro hR
  obtain ⟨s, hs⟩ := hR _ (sesA1 k)
  have hmap := s.map_act ((0 : k), vF k 1) (1 : k)
  have h01 : (simpleA1 k).act ((0 : k), vF k 1) (1 : k) = (simpleA1 k).zero := zero_mul (1 : k)
  have hmap2 := ((hom_zero s).symm.trans (congrArg s.toFun h01).symm).trans hmap
  have h2 := congrArg (fun p : (trivialExt (pathAlgA1 k)).Carrier => p.2.toFun (1 : k)) hmap2
  exact finA1 k h1 ((s.toFun (1 : k)).2.toFun ((1 : k) * 0)) (s.toFun (1 : k)).1
    ((congrArg (s.toFun (1 : k)).2.toFun (mul_zero (1 : k))).trans (hzA1 k _)) (hs (1 : k)) h2

/-! Part 4 -/

def cd0 (k : Type) [CommRing k] : DualElem (pathAlgA2 k) where
  toFun w := w.a0
  map_add _ _ := rfl
  map_smul _ _ := rfl

def cd1 (k : Type) [CommRing k] : DualElem (pathAlgA2 k) where
  toFun w := w.a1
  map_add _ _ := rfl
  map_smul _ _ := rfl

def cd2 (k : Type) [CommRing k] : DualElem (pathAlgA2 k) where
  toFun w := w.a2
  map_add _ _ := rfl
  map_smul _ _ := rfl

def cd2s (k : Type) [CommRing k] (c : k) : DualElem (pathAlgA2 k) where
  toFun w := w.a2 * c
  map_add x y := add_mul x.a2 y.a2 c
  map_smul d x := mul_assoc d x.a2 c

def sc (k : Type) [CommRing k] (c : k) : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨c, c, 0⟩, dualZero (pathAlgA2 k))

def al (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨0, 0, 1⟩, dualZero (pathAlgA2 k))

def d0 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨0, 0, 0⟩, cd0 k)

def d1 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨0, 0, 0⟩, cd1 k)

def d2 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨0, 0, 0⟩, cd2 k)

theorem sepA2 (k : Type) [CommRing k] : DualSeparates (pathAlgA2 k) := by
  intro a h
  rcases a with ⟨a0, a1, a2⟩
  have h0 : a0 = 0 := h (cd0 k)
  have h1 : a1 = 0 := h (cd1 k)
  have h2 : a2 = 0 := h (cd2 k)
  show (⟨a0, a1, a2⟩ : ElemA2 k) = ⟨0, 0, 0⟩
  rw [h0, h1, h2]

theorem L11a (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_1 k) (idemA2_1 k) = idemA2_1 k := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_1]
  · simp [trivialExt, trivMul, idemA2_1, dualAdd, dualLeftAct, dualRightAct, dualZero]

theorem L11b (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_2 k) (idemA2_2 k) = idemA2_2 k := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_2]
  · simp [trivialExt, trivMul, idemA2_2, dualAdd, dualLeftAct, dualRightAct, dualZero]

theorem L3 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_2 k) (al k) = al k := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_2, al]
  · simp [trivialExt, trivMul, idemA2_2, al, dualAdd, dualLeftAct, dualRightAct, dualZero]

theorem L4 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (d2 k) (al k) = d0 k := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, d2, al, d0]
  · simp [trivialExt, trivMul, pathAlgA2, d2, al, d0, cd0, cd2, dualAdd, dualLeftAct,
      dualRightAct, dualZero]

theorem L5 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_1 k) (d0 k) = d0 k := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_1, d0]
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_1, d0, cd0, dualAdd, dualLeftAct,
      dualRightAct, dualZero]

theorem L6 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (al k) (d0 k) = (trivialExt (pathAlgA2 k)).zero := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, al, d0]
  · simp [trivialExt, trivMul, pathAlgA2, al, d0, cd0, dualAdd, dualLeftAct,
      dualRightAct, dualZero]

theorem L7 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_2 k) (d1 k) = d1 k := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_2, d1]
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_2, d1, cd1, dualAdd, dualLeftAct,
      dualRightAct, dualZero]

theorem L8 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (d2 k) (d1 k) = (trivialExt (pathAlgA2 k)).zero := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, d2, d1]
  · simp [trivialExt, trivMul, pathAlgA2, d2, d1, cd1, cd2, dualAdd, dualLeftAct,
      dualRightAct, dualZero]

theorem L9 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_1 k) (d2 k) = d2 k := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_1, d2]
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_1, d2, cd2, dualAdd, dualLeftAct,
      dualRightAct, dualZero]

theorem L10 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (al k) (d2 k) = d1 k := by
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, al, d2, d1]
  · simp [trivialExt, trivMul, pathAlgA2, al, d2, d1, cd1, cd2, dualAdd, dualLeftAct,
      dualRightAct, dualZero]

theorem L1 (k : Type) [CommRing k] (l : (trivialExt (pathAlgA2 k)).Carrier) :
    (trivialExt (pathAlgA2 k)).mul l (idemA2_1 k) =
      (trivialExt (pathAlgA2 k)).add
        ((trivialExt (pathAlgA2 k)).add
          ((trivialExt (pathAlgA2 k)).mul (sc k l.1.a0) (idemA2_1 k))
          ((trivialExt (pathAlgA2 k)).mul (sc k l.1.a2)
            ((trivialExt (pathAlgA2 k)).mul (al k) (idemA2_1 k))))
        ((trivialExt (pathAlgA2 k)).mul (sc k (l.2.toFun ⟨1, 0, 0⟩))
          ((trivialExt (pathAlgA2 k)).mul (d0 k) (idemA2_1 k))) := by
  rcases l with ⟨⟨l0, l1, l2⟩, lf⟩
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_1, al, sc, d0]
  · have h : lf.toFun ⟨w.a0, 0, 0⟩ = w.a0 * lf.toFun ⟨1, 0, 0⟩ :=
      (congrArg lf.toFun (show (⟨w.a0, 0, 0⟩ : ElemA2 k) = ⟨w.a0 * 1, w.a0 * 0, w.a0 * 0⟩ by
        simp)).trans (lf.map_smul w.a0 ⟨1, 0, 0⟩)
    simp [trivialExt, trivMul, pathAlgA2, idemA2_1, al, sc, d0, cd0, dualAdd, dualLeftAct,
      dualRightAct, dualZero, h]

theorem L2 (k : Type) [CommRing k] (l : (trivialExt (pathAlgA2 k)).Carrier) :
    (trivialExt (pathAlgA2 k)).mul l (idemA2_2 k) =
      (trivialExt (pathAlgA2 k)).add
        ((trivialExt (pathAlgA2 k)).add
          ((trivialExt (pathAlgA2 k)).mul (sc k l.1.a1) (idemA2_2 k))
          ((trivialExt (pathAlgA2 k)).mul (sc k (l.2.toFun ⟨0, 0, 1⟩))
            ((trivialExt (pathAlgA2 k)).mul (d2 k) (idemA2_2 k))))
        ((trivialExt (pathAlgA2 k)).mul (sc k (l.2.toFun ⟨0, 1, 0⟩))
          ((trivialExt (pathAlgA2 k)).mul (d1 k) (idemA2_2 k))) := by
  rcases l with ⟨⟨l0, l1, l2⟩, lf⟩
  refine Prod.ext ?_ (dual_ext fun w => ?_)
  · simp [trivialExt, trivMul, pathAlgA2, idemA2_2, sc, d1, d2]
  · have h : lf.toFun ⟨0, w.a1, w.a2⟩ =
        w.a2 * lf.toFun ⟨0, 0, 1⟩ + w.a1 * lf.toFun ⟨0, 1, 0⟩ :=
      (congrArg lf.toFun (show (⟨0, w.a1, w.a2⟩ : ElemA2 k) =
          ⟨w.a2 * 0 + w.a1 * 0, w.a2 * 0 + w.a1 * 1, w.a2 * 1 + w.a1 * 0⟩ by simp)).trans
        ((lf.map_add ((pathAlgA2 k).smul w.a2 ⟨0, 0, 1⟩) ((pathAlgA2 k).smul w.a1 ⟨0, 1, 0⟩)).trans
          ((congrArg (· + lf.toFun ((pathAlgA2 k).smul w.a1 ⟨0, 1, 0⟩))
              (lf.map_smul w.a2 ⟨0, 0, 1⟩)).trans
            (congrArg (w.a2 * lf.toFun ⟨0, 0, 1⟩ + ·) (lf.map_smul w.a1 ⟨0, 1, 0⟩))))
    simp [trivialExt, trivMul, pathAlgA2, idemA2_2, sc, d1, d2, cd1, cd2, dualAdd, dualLeftAct,
      dualRightAct, dualZero, h]

theorem rigid_S1 (k : Type) [CommRing k] : IsRigid (simpleA2_1 k) := by
  intro E ses
  obtain ⟨ε, hε⟩ := ses.proj_surjective (1 : k)
  obtain ⟨e, hpe, he⟩ : ∃ e, @Eq (simpleA2_1 k).Carrier (ses.proj.toFun e) (1 : k) ∧
      E.act (idemA2_1 k) e = e :=
    ⟨E.act (idemA2_1 k) ε, by rw [ses.proj.map_act, hε]; exact mul_one (1 : k),
      by rw [← E.mul_act, L11a k]⟩
  have hα : E.act (al k) e = E.zero := by
    have hp : ses.proj.toFun (E.act (al k) e) = (simpleA2_1 k).zero := by
      rw [ses.proj.map_act, hpe]; exact zero_mul (1 : k)
    obtain ⟨m, hm⟩ := (ses.exact _).1 hp
    have hz : (simpleA2_1 k).act (idemA2_2 k) m = (simpleA2_1 k).zero := zmul k m
    rw [← L3 k, E.mul_act, ← hm, ← ses.inj.map_act, hz, hom_zero]
  have hd0 : E.act (d0 k) e = E.zero := by
    rw [← L4 k, E.mul_act, hα, act_zero]
  refine splitG ses (1 : k) e hpe (fun n => ⟨sc k n, mone k n⟩) ?_
  intro l m h
  have h' : l.1.a0 = m.1.a0 := cancel1 k l.1.a0 m.1.a0 h
  rw [← he, ← E.mul_act, ← E.mul_act, L1 k l, L1 k m]
  simp only [E.add_act, E.mul_act, he, hα, hd0, act_zero]
  rw [h']

theorem rigid_S2 (k : Type) [CommRing k] : IsRigid (simpleA2_2 k) := by
  intro E ses
  obtain ⟨ε, hε⟩ := ses.proj_surjective (1 : k)
  obtain ⟨e, hpe, he⟩ : ∃ e, @Eq (simpleA2_2 k).Carrier (ses.proj.toFun e) (1 : k) ∧
      E.act (idemA2_2 k) e = e :=
    ⟨E.act (idemA2_2 k) ε, by rw [ses.proj.map_act, hε]; exact mul_one (1 : k),
      by rw [← E.mul_act, L11b k]⟩
  have hd2 : E.act (d2 k) e = E.zero := by
    have hp : ses.proj.toFun (E.act (d2 k) e) = (simpleA2_2 k).zero := by
      rw [ses.proj.map_act, hpe]; exact zero_mul (1 : k)
    obtain ⟨m, hm⟩ := (ses.exact _).1 hp
    have hz : (simpleA2_2 k).act (idemA2_1 k) m = (simpleA2_2 k).zero := zmul k m
    rw [← L9 k, E.mul_act, ← hm, ← ses.inj.map_act, hz, hom_zero]
  have hd1 : E.act (d1 k) e = E.zero := by
    rw [← L10 k, E.mul_act, hd2, act_zero]
  refine splitG ses (1 : k) e hpe (fun n => ⟨sc k n, mone k n⟩) ?_
  intro l m h
  have h' : l.1.a1 = m.1.a1 := cancel1 k l.1.a1 m.1.a1 h
  rw [← he, ← E.mul_act, ← E.mul_act, L2 k l, L2 k m]
  simp only [E.add_act, E.mul_act, he, hd2, hd1, act_zero]
  rw [h']

theorem rigid_M12 (k : Type) [CommRing k] : IsRigid (uniserial12 k) := by
  intro E ses
  obtain ⟨ε, hε⟩ := ses.proj_surjective ((1 : k), (0 : k))
  obtain ⟨e, hpe, he⟩ : ∃ e, @Eq (uniserial12 k).Carrier (ses.proj.toFun e) ((1 : k), (0 : k)) ∧
      E.act (idemA2_1 k) e = e :=
    ⟨E.act (idemA2_1 k) ε, by
      rw [ses.proj.map_act, hε]
      exact Prod.ext (mul_one (1 : k)) (by show (0 : k) * 1 + 0 * 0 = 0; simp),
      by rw [← E.mul_act, L11a k]⟩
  have hd0 : E.act (d0 k) e = E.zero := by
    have hp : ses.proj.toFun (E.act (d0 k) e) = (uniserial12 k).zero := by
      rw [ses.proj.map_act, hpe]
      exact Prod.ext (zero_mul (1 : k)) (by show (0 : k) * 1 + 0 * 0 = 0; simp)
    obtain ⟨⟨m1, m2⟩, hm⟩ := (ses.exact _).1 hp
    have hm2 : (uniserial12 k).act (idemA2_1 k) (m1, m2) = (m1, m2) :=
      ses.inj_injective _ _ (((((ses.inj.map_act _ _).trans
        (congrArg (E.act (idemA2_1 k)) hm)).trans (E.mul_act _ _ _).symm).trans
        (congrArg (fun r => E.act r e) (L5 k))).trans hm.symm)
    have hm1 : (uniserial12 k).act (al k) (m1, m2) = (uniserial12 k).zero :=
      ses.inj_injective _ _ ((((((ses.inj.map_act _ _).trans
        (congrArg (E.act (al k)) hm)).trans (E.mul_act _ _ _).symm).trans
        (congrArg (fun r => E.act r e) (L6 k))).trans (zero_act E e)).trans
        (hom_zero ses.inj).symm)
    have a : (0 : k) * m1 + 0 * m2 = m2 := congrArg Prod.snd hm2
    have b : (1 : k) * m1 + 0 * m2 = 0 := congrArg Prod.snd hm1
    rw [zero_mul, zero_mul, add_zero] at a
    rw [one_mul, zero_mul, add_zero] at b
    have hm0 : ((m1, m2) : (uniserial12 k).Carrier) = (uniserial12 k).zero := Prod.ext b a.symm
    exact hm.symm.trans ((congrArg ses.inj.toFun hm0).trans (hom_zero ses.inj))
  refine splitG ses ((1 : k), (0 : k)) e hpe
    (fun n => ⟨(⟨n.1, 0, n.2⟩, dualZero _),
      Prod.ext (mone k n.1) (by show n.2 * 1 + 0 * 0 = n.2; simp)⟩) ?_
  intro l m h
  have h0 : l.1.a0 = m.1.a0 := cancel1 k l.1.a0 m.1.a0 (congrArg Prod.fst h)
  have h2 : l.1.a2 = m.1.a2 := cancel2 k l.1.a2 l.1.a1 m.1.a2 m.1.a1 (congrArg Prod.snd h)
  rw [← he, ← E.mul_act, ← E.mul_act, L1 k l, L1 k m]
  simp only [E.add_act, E.mul_act, he, hd0, act_zero]
  rw [h0, h2]

theorem rigid_M21 (k : Type) [CommRing k] : IsRigid (uniserial21 k) := by
  intro E ses
  obtain ⟨ε, hε⟩ := ses.proj_surjective ((1 : k), (0 : k))
  obtain ⟨e, hpe, he⟩ : ∃ e, @Eq (uniserial21 k).Carrier (ses.proj.toFun e) ((1 : k), (0 : k)) ∧
      E.act (idemA2_2 k) e = e :=
    ⟨E.act (idemA2_2 k) ε, by
      rw [ses.proj.map_act, hε]
      exact Prod.ext (mul_one (1 : k)) (by show (0 : k) * 1 + 0 * 0 = 0; simp),
      by rw [← E.mul_act, L11b k]⟩
  have hd1 : E.act (d1 k) e = E.zero := by
    have hp : ses.proj.toFun (E.act (d1 k) e) = (uniserial21 k).zero := by
      rw [ses.proj.map_act, hpe]
      exact Prod.ext (zero_mul (1 : k)) (by show (0 : k) * 1 + 0 * 0 = 0; simp)
    obtain ⟨⟨m1, m2⟩, hm⟩ := (ses.exact _).1 hp
    have hm2 : (uniserial21 k).act (idemA2_2 k) (m1, m2) = (m1, m2) :=
      ses.inj_injective _ _ (((((ses.inj.map_act _ _).trans
        (congrArg (E.act (idemA2_2 k)) hm)).trans (E.mul_act _ _ _).symm).trans
        (congrArg (fun r => E.act r e) (L7 k))).trans hm.symm)
    have hm1 : (uniserial21 k).act (d2 k) (m1, m2) = (uniserial21 k).zero :=
      ses.inj_injective _ _ ((((((ses.inj.map_act _ _).trans
        (congrArg (E.act (d2 k)) hm)).trans (E.mul_act _ _ _).symm).trans
        (congrArg (fun r => E.act r e) (L8 k))).trans (zero_act E e)).trans
        (hom_zero ses.inj).symm)
    have a : (0 : k) * m1 + 0 * m2 = m2 := congrArg Prod.snd hm2
    have b : (1 : k) * m1 + 0 * m2 = 0 := congrArg Prod.snd hm1
    rw [zero_mul, zero_mul, add_zero] at a
    rw [one_mul, zero_mul, add_zero] at b
    have hm0 : ((m1, m2) : (uniserial21 k).Carrier) = (uniserial21 k).zero := Prod.ext b a.symm
    exact hm.symm.trans ((congrArg ses.inj.toFun hm0).trans (hom_zero ses.inj))
  refine splitG ses ((1 : k), (0 : k)) e hpe
    (fun n => ⟨(⟨0, n.1, 0⟩, cd2s k n.2),
      Prod.ext (mone k n.1) (by show 1 * n.2 * 1 + 0 * 0 = n.2; simp)⟩) ?_
  intro l m h
  have h1 : l.1.a1 = m.1.a1 := cancel1 k l.1.a1 m.1.a1 (congrArg Prod.fst h)
  have h2 : l.2.toFun ⟨0, 0, 1⟩ = m.2.toFun ⟨0, 0, 1⟩ :=
    cancel2 k (l.2.toFun ⟨0, 0, 1⟩) l.1.a0 (m.2.toFun ⟨0, 0, 1⟩) m.1.a0 (congrArg Prod.snd h)
  rw [← he, ← E.mul_act, ← E.mul_act, L2 k l, L2 k m]
  simp only [E.add_act, E.mul_act, he, hd1, act_zero]
  rw [h1, h2]

end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_mo_261749.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ A
    exact OMA.Sol.part1 A
  · intro k _ Λ e he M E ses
    exact OMA.Sol.part2 Λ e he M E ses
  · intro k _ h1
    exact ⟨OMA.Sol.sepA1 k, OMA.Sol.notRigidA1 k h1⟩
  · intro k _
    exact ⟨OMA.Sol.sepA2 k, OMA.Sol.rigid_S1 k, OMA.Sol.rigid_S2 k, OMA.Sol.rigid_M12 k,
      OMA.Sol.rigid_M21 k,
      fun E ses => OMA.Sol.part2 _ _ (OMA.Sol.L11a k) _ E ses,
      fun E ses => OMA.Sol.part2 _ _ (OMA.Sol.L11b k) _ E ses⟩
