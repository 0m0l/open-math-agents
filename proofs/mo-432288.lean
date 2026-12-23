import OMAStatements.S_mo_432288
import Mathlib

-- Problem: mo-432288
-- Upstream: https://mathoverflow.net/questions/432288
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_432288
open OMA.S_mo_432288
variable {k A B : CommRingObj} {i : AlgHom k A} {M N P : ModObj A}

def comp (g : ModHom N P) (f : ModHom M N) : ModHom M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul a x := by rw [f.map_smul, g.map_smul]

def ident (M : ModObj A) : ModHom M M := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

lemma mz (M : ModObj A) (a : A.carrier) : M.smul a M.zero = M.zero := by
  have h := M.smul_add a M.zero M.zero
  rw [M.zero_add] at h
  have e := congrArg (M.add (M.neg (M.smul a M.zero))) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at e
  exact e.symm

lemma z (f : ModHom M N) : f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have e := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at e
  exact e.symm

def post (D : KDeriv k A i M) (f : ModHom M N) : KDeriv k A i N where
  toFun a := f.toFun (D.toFun a)
  map_add a b := by rw [D.map_add, f.map_add]
  map_mul a b := by rw [D.map_mul, f.map_add, f.map_smul, f.map_smul]
  map_base c := by rw [D.map_base, z]

lemma de (W : KahlerDiff k A i) (f g : ModHom W.mod N)
    (h : ∀ a, f.toFun (W.d.toFun a) = g.toFun (W.d.toFun a)) :
    ∀ x, f.toFun x = g.toFun x := fun x =>
  (W.lift_uniq N (post W.d g) f h x).trans
    (W.lift_uniq N (post W.d g) g (fun _ => rfl) x).symm

variable {p : AlgHom A B} {U V : ModObj B}

def res (p : AlgHom A B) (f : ModHom U V) :
    ModHom (restrictMod p U) (restrictMod p V) :=
  ⟨f.toFun, f.map_add, fun a => f.map_smul (p.toFun a)⟩

lemma be (W : KahlerDiff k A i) (T : BaseChange p W.mod) (f g : ModHom T.mod V)
    (h : ∀ a, f.toFun (T.unit.toFun (W.d.toFun a)) =
      g.toFun (T.unit.toFun (W.d.toFun a))) : ∀ x, f.toFun x = g.toFun x := by
  let u := comp (res p g) T.unit
  have e := de W (comp (res p f) T.unit) u h
  exact fun x => (T.lift_uniq V u f e x).trans
    (T.lift_uniq V u g (fun _ => rfl) x).symm

def along (W : KahlerDiff k A i) (p : AlgHom A A)
    (hp : ∀ c, p.toFun (i.toFun c) = i.toFun c) :
    KDeriv k A i (restrictMod p W.mod) where
  toFun a := W.d.toFun (p.toFun a)
  map_add a b := by rw [p.map_add, W.d.map_add]; rfl
  map_mul a b := by rw [p.map_mul, W.d.map_mul]; rfl
  map_base c := by rw [hp, W.d.map_base]; rfl

def undo (W : KahlerDiff k A i) (p q : AlgHom A A)
    (hq : ∀ c, q.toFun (i.toFun c) = i.toFun c)
    (hpq : ∀ a, p.toFun (q.toFun a) = a)
    (f : ModHom W.mod (restrictMod p N)) : KDeriv k A i N where
  toFun a := f.toFun (W.d.toFun (q.toFun a))
  map_add a b := by rw [q.map_add, W.d.map_add, f.map_add]; rfl
  map_mul a b := by
    rw [q.map_mul, W.d.map_mul, f.map_add, f.map_smul, f.map_smul]
    simp only [restrictMod, hpq]
  map_base c := by rw [hq, W.d.map_base, z]; rfl

end OMA.Aux_mo_432288

open OMA.S_mo_432288 OMA.Aux_mo_432288

theorem OMA.solution : type_of% @OMA.S_mo_432288.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A i W G T
    have pq (g : G.G) (a : A.carrier) :
        (G.pull g).toFun ((G.pull (G.inv g)).toFun a) = a := by
      rw [← G.pull_mul, G.inv_mul_cancel, G.pull_one]
    have qp (g : G.G) (a : A.carrier) :
        (G.pull (G.inv g)).toFun ((G.pull g).toFun a) = a := by
      rw [← G.pull_mul, G.mul_inv_cancel, G.pull_one]
    let F := fun g => W.lift (T g).mod
      (undo W _ _ (G.pull_base (G.inv g)) (pq g) (T g).unit)
    let D := fun g => (T g).lift W.mod
      (W.lift _ (along W _ (G.pull_base g)))
    have df (g : G.G) (a : A.carrier) :
        (D g).toFun ((T g).unit.toFun (W.d.toFun a)) =
        W.d.toFun ((G.pull g).toFun a) := by
      unfold D
      rw [(T g).lift_comp, W.lift_comp]
      rfl
    have ff (g : G.G) (a : A.carrier) :
        (F g).toFun (W.d.toFun a) =
        (T g).unit.toFun (W.d.toFun ((G.pull (G.inv g)).toFun a)) :=
      W.lift_comp _ _ _
    have left (g : G.G) : ∀ x, (D g).toFun ((F g).toFun x) = x := by
      apply de W (comp (D g) (F g)) (ident _)
      intro a
      simp only [comp, ident, id, ff, df, pq]
    have right (g : G.G) : ∀ x, (F g).toFun ((D g).toFun x) = x := by
      apply be W (T g) (comp (F g) (D g)) (ident _)
      intro a
      simp only [comp, ident, id, df, ff, qp]
      rfl
    have inj (g : G.G) : Function.Injective (D g).toFun :=
      Function.LeftInverse.injective (right g)
    have unit : ∀ x, (D G.one).toFun ((T G.one).unit.toFun x) = x := by
      let u : ModHom W.mod W.mod := {
        toFun := fun x => (D G.one).toFun ((T G.one).unit.toFun x)
        map_add := fun x y => by
          rw [(T G.one).unit.map_add]
          exact (D G.one).map_add _ _
        map_smul := fun a x => by
          rw [(T G.one).unit.map_smul]
          simpa only [restrictMod, G.pull_one] using
            (D G.one).map_smul ((G.pull G.one).toFun a) ((T G.one).unit.toFun x)
      }
      apply de W u (ident _)
      intro a
      simp only [u, ident, id, df, G.pull_one]
    refine ⟨F, D, left, right, df, ff, unit, fun x => inj _ ((left _ x).trans
      (unit x).symm), ?_, ?_, ?_, ?_⟩
    · intro g h
      let u := fun t => comp (res (G.pull t) (D t)) (T t).unit
      let v : ModHom W.mod (restrictMod (G.pull (G.mul g h)) W.mod) := {
        toFun := fun x => (u h).toFun ((u g).toFun x)
        map_add := fun x y => by
          rw [(u g).map_add]
          exact (u h).map_add _ _
        map_smul := fun a x => by
          rw [(u g).map_smul]
          change (u h).toFun (W.mod.smul ((G.pull g).toFun a) _) =
            W.mod.smul ((G.pull (G.mul g h)).toFun a) _
          rw [G.pull_mul]
          exact (u h).map_smul _ _
      }
      apply de W (u (G.mul g h)) v
      intro a
      simp only [u, v, comp, res, df, G.pull_mul]
      rfl
    · intro g h
      apply de W (F (G.mul g h)) (comp (cocyclePullback G T g h (F g)) (F h))
      intro a
      apply inj (G.mul g h)
      simp only [comp, cocyclePullback, ff, BaseChange.lift_comp, df,
        G.pull_mul, pq]
      rw [← G.pull_mul, pq]
    · intro g f hf
      exact be W (T g) f (D g) fun a => (hf a).trans (df g a).symm
    · intro g f hf x
      exact inj g ((hf x).trans (left g x).symm)
  · intro k H A B i j p s r t rt tr rh rp pk W Y P S b hb hb2
    have th (h : H.carrier) : t.toFun (j.toFun h) = j.toFun h := by
      exact (congrArg t.toFun (rh h).symm).trans (tr _)
    let derive := fun (l : OMA.S_mo_432288.AlgHom A B)
        (hl : ∀ c, ∃ h, l.toFun (i.toFun c) = j.toFun h) =>
      (show KDeriv k A i (restrictMod l Y.mod) from {
        toFun := fun a => Y.d.toFun (l.toFun a)
        map_add := fun a d => by rw [l.map_add, Y.d.map_add]; rfl
        map_mul := fun a d => by rw [l.map_mul, Y.d.map_mul]; rfl
        map_base := fun c => by
          obtain ⟨h, e⟩ := hl c
          rw [e, Y.d.map_base]
          rfl
      })
    have sk (c : k.carrier) : ∃ h, s.toFun (i.toFun c) = j.toFun h := by
      obtain ⟨h, e⟩ := pk c
      exact ⟨h, by rw [← rp, e, rh]⟩
    let C := P.lift Y.mod (W.lift _ (derive p pk))
    let E := S.lift Y.mod (W.lift _ (derive s sk))
    have hc (a : A.carrier) : C.toFun (P.unit.toFun (W.d.toFun a)) =
        Y.d.toFun (p.toFun a) := by
      unfold C
      rw [P.lift_comp, W.lift_comp]
    have he (a : A.carrier) : E.toFun (S.unit.toFun (W.d.toFun a)) =
        Y.d.toFun (s.toFun a) := by
      unfold E
      rw [S.lift_comp, W.lift_comp]
    have cb : ∀ w, C.toFun (b.toFun w) = w := hb2
    let L := P.lift (restrictMod r S.mod) {
      toFun := S.unit.toFun
      map_add := S.unit.map_add
      map_smul := fun a x => by
        change S.unit.toFun (W.mod.smul a x) =
          S.mod.smul (r.toFun (p.toFun a)) (S.unit.toFun x)
        rw [rp]
        exact S.unit.map_smul _ _
    }
    have hl (x : W.mod.carrier) : L.toFun (P.unit.toFun x) = S.unit.toFun x :=
      P.lift_comp _ _ _
    let f := comp L b
    let I := Y.lift S.mod (undo Y r t th rt f)
    have hi (x : B.carrier) : I.toFun (Y.d.toFun x) =
        L.toFun (b.toFun (Y.d.toFun (t.toFun x))) := Y.lift_comp _ _ _
    have hs (a : A.carrier) : I.toFun (Y.d.toFun (s.toFun a)) =
        S.unit.toFun (W.d.toFun a) := by
      rw [hi, ← rp, tr, hb, hl]
    let R := Y.lift _ (along Y r rh)
    have hr (x : B.carrier) : R.toFun (Y.d.toFun x) =
        Y.d.toFun (r.toFun x) := Y.lift_comp _ _ _
    have eq : ∀ x, E.toFun (L.toFun x) = R.toFun (C.toFun x) := by
      apply be W P (comp (res r E) L) (comp R C)
      intro a
      change E.toFun (L.toFun _) = R.toFun (C.toFun _)
      rw [hl, he, hc, hr, rp]
    have ei : ∀ w, E.toFun (I.toFun w) = w := by
      apply de Y (comp E I) (ident _)
      intro x
      change E.toFun (I.toFun (Y.d.toFun x)) = Y.d.toFun x
      rw [hi, eq, cb, hr, rt]
    refine ⟨comp I C, comp b E, ?_, ?_, ?_⟩
    · apply be W P (comp (comp b E) (comp I C)) (ident _)
      intro a
      change b.toFun (E.toFun (I.toFun (C.toFun _))) = P.unit.toFun (W.d.toFun a)
      rw [ei, hc, hb]
    · apply be W S (comp (comp I C) (comp b E)) (ident _)
      intro a
      change I.toFun (C.toFun (b.toFun (E.toFun _))) = S.unit.toFun (W.d.toFun a)
      rw [cb, he, hs]
    · exact fun a => congrArg b.toFun (he a)
  · intro K
    let A := K.toCommRingObj
    let i : OMA.S_mo_432288.AlgHom A A :=
      ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    let M : ModObj A := {
      carrier := Unit
      zero := ()
      add := fun _ _ => ()
      neg := fun _ => ()
      smul := fun _ _ => ()
      add_assoc := fun _ _ _ => rfl
      add_comm := fun _ _ => rfl
      zero_add := fun _ => rfl
      add_left_neg := fun _ => rfl
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_add := fun _ _ _ => rfl
      add_smul := fun _ _ _ => rfl
    }
    let W : KahlerDiff A A i := {
      mod := M
      d := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      lift := fun N _ => ⟨fun _ => N.zero, fun _ _ => (N.zero_add _).symm,
        fun a _ => (mz N a).symm⟩
      lift_comp := fun _ D a => (D.map_base a).symm
      lift_uniq := fun _ _ f _ _ => z f
    }
    let G : AlgAction A A i := {
      G := Unit
      one := ()
      mul := fun _ _ => ()
      inv := fun _ => ()
      mul_assoc := fun _ _ _ => rfl
      one_mul := fun _ => rfl
      inv_mul_cancel := fun _ => rfl
      mul_inv_cancel := fun _ => rfl
      pull := fun _ => i
      pull_one := fun _ => rfl
      pull_mul := fun _ _ _ => rfl
      pull_base := fun _ _ => rfl
    }
    let T : BaseChange i M := {
      mod := M
      unit := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
      lift := fun _ f => ⟨f.toFun, f.map_add, f.map_smul⟩
      lift_comp := fun _ _ _ => rfl
      lift_uniq := fun _ _ _ e => e
    }
    refine ⟨A, i, A.zero, W, G, fun _ => T, fun _ => (), fun _ => ident M,
      fun _ => ident M, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro t
    change A.zero = A.mul t.val A.zero
    have h := A.left_distrib t.val A.zero A.zero
    rw [A.zero_add] at h
    have e := congrArg (A.add (A.neg (A.mul t.val A.zero))) h
    rw [← A.add_assoc, A.add_left_neg, A.zero_add] at e
    exact e
