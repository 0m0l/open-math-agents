import OMAStatements.S_mo_323801

open OMA.S_mo_323801

namespace MO323801

theorem cancel (x y z : Bool) : ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem unique0 (x y : BZ2.obj 0) : x = y := by
  apply Subtype.ext
  funext i
  have e : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
  rw [e, x.property, y.property]

section
variable {m : Nat} {k : Fin (m + 3)}

def pre (i u : Fin (m + 3)) (_h : u ≠ i) : Fin (m + 2) :=
  if _ : u.val < i.val then ⟨u.val, by omega⟩ else ⟨u.val - 1, by omega⟩

theorem misses (i : Fin (m + 3)) (j : Fin (m + 2)) : (deltaFace i).fn j ≠ i := by
  simp only [deltaFace]
  split <;> intro e <;> have he := congrArg Fin.val e <;> dsimp at he <;> omega

theorem back (i : Fin (m + 3)) (j : Fin (m + 2)) :
    pre i ((deltaFace i).fn j) (misses i j) = j := by
  apply Fin.ext
  simp only [pre, deltaFace]
  split
  · rfl
  · split
    · rename_i h
      change j.val + 1 < i.val at h
      omega
    · exact Nat.add_sub_cancel _ _

theorem overlap (i j w : Fin (m + 3)) (lt : i.val < j.val)
    (hi : w ≠ i) (hj : w ≠ j) :
    ∃ t : Fin (m + 1),
      (deltaFace (n := m) ⟨i.val, by omega⟩).fn t = pre j w hj ∧
      (deltaFace (n := m) ⟨j.val - 1, by omega⟩).fn t = pre i w hi := by
  by_cases a : w.val < i.val
  · refine ⟨⟨w.val, by omega⟩, ?_, ?_⟩
    all_goals apply Fin.ext; simp only [deltaFace, pre]; split <;> (try split) <;> dsimp only <;> omega
  by_cases b : w.val < j.val
  · refine ⟨⟨w.val - 1, by omega⟩, ?_, ?_⟩
    all_goals apply Fin.ext; simp only [deltaFace, pre]; split <;> dsimp only <;> omega
  refine ⟨⟨w.val - 2, by omega⟩, ?_, ?_⟩
  all_goals apply Fin.ext; simp only [deltaFace, pre]; split <;> dsimp only <;> omega

def color (h : Horn BZ2 m k) (i : Fin (m + 3)) (hi : i ≠ k)
    (w : Fin (m + 3)) (hw : w ≠ i) :=
  (h.face i hi).val (pre i w hw) ^^ (h.face i hi).val (pre i k (Ne.symm hi))

theorem agree (h : Horn BZ2 m k) (i j : Fin (m + 3)) (hi : i ≠ k) (hj : j ≠ k)
    (w : Fin (m + 3)) (a : w ≠ i) (b : w ≠ j) (lt : i.val < j.val) :
    color h i hi w a = color h j hj w b := by
  obtain ⟨s, hs, hs'⟩ := overlap i j w lt a b
  obtain ⟨t, ht, ht'⟩ := overlap i j k lt (Ne.symm hi) (Ne.symm hj)
  have e := congrArg (fun x : BZ2.obj m => x.val s ^^ x.val t) (h.compat i j hi hj lt)
  dsimp only [BZ2] at e
  erw [cancel, cancel, hs, hs', ht, ht'] at e
  exact e.symm

theorem kan : IsKanComplex BZ2 := by
  constructor
  · exact fun _ x => ⟨⟨fun _ => false, rfl⟩, fun _ _ => unique0 _ x⟩
  intro m k h
  have ex (w : Fin (m + 3)) : ∃ i : Fin (m + 3), i ≠ k ∧ w ≠ i := by
    suffices ∃ n : Nat, n < m + 3 ∧ k.val ≠ n ∧ w.val ≠ n by
      obtain ⟨n, hn, hk, hw⟩ := this
      exact ⟨⟨n, hn⟩, fun e => hk (congrArg Fin.val e.symm), fun e => hw (congrArg Fin.val e)⟩
    by_cases a : k.val ≠ 0 ∧ w.val ≠ 0
    · exact ⟨0, by omega, a⟩
    by_cases b : k.val ≠ 1 ∧ w.val ≠ 1
    · exact ⟨1, by omega, b⟩
    exact ⟨2, by omega, by omega⟩
  let y (w : Fin (m + 3)) := color h (Classical.choose (ex w))
    (Classical.choose_spec (ex w)).1 w (Classical.choose_spec (ex w)).2
  have hy (i : Fin (m + 3)) (hi : i ≠ k) (w : Fin (m + 3)) (a : w ≠ i) :
      y w = color h i hi w a := by
    suffices ∀ (j : Fin (m + 3)) (hj : j ≠ k) (b : w ≠ j),
        color h j hj w b = color h i hi w a from this _ (Classical.choose_spec (ex w)).1 (Classical.choose_spec (ex w)).2
    intro j hj b
    by_cases e : j = i
    · subst j; rfl
    by_cases l : j.val < i.val
    · exact agree _ _ _ _ _ _ _ _ l
    exact (agree h i j hi hj w a b (by omega)).symm
  refine ⟨⟨fun u => y u ^^ y 0, Bool.xor_self _⟩, fun i hi => ?_⟩
  apply Subtype.ext
  funext j
  change ((y ((deltaFace i).fn j) ^^ y 0) ^^ (y ((deltaFace i).fn 0) ^^ y 0)) =
    (h.face i hi).val j
  rw [cancel, hy i hi _ (misses i j), hy i hi _ (misses i 0)]
  unfold color
  rw [cancel, back, back]
  exact (congrArg (Bool.xor ((h.face i hi).val j)) (h.face i hi).property).trans
    (Bool.xor_false _)

end

theorem loops : ∃ a b : KanPi1 BZ2 BZ2.basepoint, a ≠ b := by
  let edge (b : Bool) : KanLoop BZ2 BZ2.basepoint :=
    ⟨⟨fun i => if i.val = 0 then false else b, rfl⟩, unique0 _ _, unique0 _ _⟩
  let ev (x : BZ2.obj 1) := x.val 1
  have step (a b : KanLoop BZ2 BZ2.basepoint) (h : LoopHomotopyStep _ _ a b) :
      ev a.val = ev b.val := by
    obtain ⟨s, h₂, h₁, h₀⟩ := h
    have e : (s.val 2 ^^ s.val 1) = false := congrArg ev h₀
    rw [← h₂, ← h₁]
    change (s.val 1 ^^ s.val 0) = (s.val 2 ^^ s.val 0)
    cases h : s.val 1 <;> cases g : s.val 2 <;> simp [h, g] at e ⊢
  let inv : KanPi1 BZ2 BZ2.basepoint → Bool := Quot.lift (fun x => ev x.val) step
  refine ⟨Quot.mk _ (edge false), Quot.mk _ (edge true), fun h => ?_⟩
  have e : false = true := congrArg inv h
  cases e

section
variable {C D : Cat} {L : Functor C D} {R : Functor D C}
  {M : ModelCategory C} {N : ModelCategory D}

theorem isoW (M : ModelCategory C) {X Y : C.Obj} (f : C.Hom X Y) (g : C.Hom Y X)
    (a : C.comp f g = C.id X) (b : C.comp g f = C.id Y) : M.weq f := by
  apply M.weq_retract _ (M.weq_id X)
  exact ⟨C.id X, C.id X, g, f, C.id_comp _, b, a.trans (C.id_comp _).symm, rfl⟩

theorem retractMap {F G : Functor C D} (e : NatIso F G) {X Y : C.Obj} (f : C.Hom X Y) :
    IsRetract D (F.map f) (G.map f) := by
  refine ⟨e.hom X, e.inv X, e.hom Y, e.inv Y, e.hom_inv X, e.hom_inv Y, e.natural f, ?_⟩
  rw [← D.id_comp (G.map f), ← e.inv_hom X, D.comp_assoc (e.inv X), ← e.natural,
    D.comp_assoc, D.comp_assoc, e.hom_inv, D.comp_id]

variable (a : Adjunction L R)

def left {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :=
  D.comp (L.map g) (a.counit Y)

theorem lr {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    left a (a.toRight f) = f := by
  unfold left Adjunction.toRight
  rw [L.map_comp, D.comp_assoc, a.counit_nat, ← D.comp_assoc, a.left_triangle, D.id_comp]

theorem rl {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    a.toRight (left a g) = g := by
  unfold left Adjunction.toRight
  rw [R.map_comp, ← C.comp_assoc, ← a.unit_nat, C.comp_assoc, a.right_triangle, C.comp_id]

theorem inj {X : C.Obj} {Y : D.Obj} {f g : D.Hom (L.obj X) Y}
    (h : a.toRight f = a.toRight g) : f = g := by
  rw [← lr a f, ← lr a g, h]

theorem preR {X Z : C.Obj} {Y : D.Obj} (i : C.Hom X Z) (f : D.Hom (L.obj Z) Y) :
    a.toRight (D.comp (L.map i) f) = C.comp i (a.toRight f) := by
  unfold Adjunction.toRight
  rw [R.map_comp, ← C.comp_assoc, ← a.unit_nat, C.comp_assoc]

theorem postR {X : C.Obj} {Y Z : D.Obj} (f : D.Hom (L.obj X) Y) (p : D.Hom Y Z) :
    a.toRight (D.comp f p) = C.comp (a.toRight f) (R.map p) := by
  unfold Adjunction.toRight
  rw [R.map_comp, C.comp_assoc]

include a in
theorem liftIff {A B : C.Obj} {X Y : D.Obj} (i : C.Hom A B) (p : D.Hom X Y) :
    HasLLP D (L.map i) p ↔ HasLLP C i (R.map p) := by
  constructor
  · intro h u v e
    have sq : D.comp (left a u) p = D.comp (L.map i) (left a v) := by
      apply inj a
      rw [postR, preR, rl, rl, e]
    obtain ⟨w, hw, hw'⟩ := h _ _ sq
    exact ⟨a.toRight w, by rw [← preR, hw, rl], by rw [← postR, hw', rl]⟩
  · intro h u v e
    have sq := congrArg (fun z => a.toRight z) e
    rw [postR, preR] at sq
    obtain ⟨w, hw, hw'⟩ := h _ _ sq
    refine ⟨left a w, inj a ?_, inj a ?_⟩
    · rw [preR, rl, hw]
    · rw [postR, rl, hw']

theorem retractLift {X Y Z : C.Obj} {p : C.Hom X Y} {i : C.Hom X Z} {q : C.Hom Z Y}
    (e : C.comp i q = p) (h : HasLLP C i p) : IsRetract C p q := by
  obtain ⟨r, hr, hr'⟩ := h (C.id X) q ((C.id_comp _).trans e.symm)
  exact ⟨i, r, C.id Y, C.id Y, hr, C.id_comp _, (C.comp_id _).trans e.symm,
    (C.comp_id _).trans hr'.symm⟩

variable {a}

theorem rightQ (h : IsLeftQuillen M N L R a) {X Y : D.Obj} (p : D.Hom X Y)
    (hp : N.fib p) : M.fib (R.map p) ∧ (N.weq p → M.weq (R.map p)) := by
  constructor
  · obtain ⟨Z, i, q, ci, wi, fq, e⟩ := M.factor_acycCof_fib (R.map p)
    have ⟨c,w⟩ := h.2 i ci wi
    exact M.fib_retract (retractLift e ((liftIff a i p).mp (N.llp_acycCof_fib c w hp))) fq
  · intro wp
    obtain ⟨Z, i, q, ci, _, wq, e⟩ := M.factor_cof_acycFib (R.map p)
    exact M.weq_retract
      (retractLift e ((liftIff a i p).mp (N.llp_cof_acycFib (h.1 i ci) hp wp))) wq

theorem leftQ (a : Adjunction L R)
    (h : ∀ {X Y : D.Obj} (p : D.Hom X Y), N.fib p →
      M.fib (R.map p) ∧ (N.weq p → M.weq (R.map p))) : IsLeftQuillen M N L R a := by
  constructor
  · intro A B i ci
    apply N.cof_of_llp
    intro X Y p fp wp
    exact (liftIff a i p).mpr (M.llp_cof_acycFib ci (h p fp).1 ((h p fp).2 wp))
  · intro A B i ci wi
    apply N.acycCof_of_llp
    intro X Y p fp
    exact (liftIff a i p).mpr (M.llp_acycCof_fib ci wi (h p fp).1)

theorem cofObj (h : IsLeftQuillen M N L R a) {X : C.Obj} (hx : IsCofibrant M X) :
    IsCofibrant N (L.obj X) := by
  apply N.cof_of_llp
  intro U V p fp wp u v _
  have ⟨fr, wr⟩ := rightQ h p fp
  obtain ⟨w, _, e⟩ := M.llp_cof_acycFib hx fr (wr wp) (M.fromInit _) (a.toRight v)
    ((M.fromInit_uniq _ _).trans (M.fromInit_uniq _ _).symm)
  refine ⟨left a w, (N.fromInit_uniq _ _).trans (N.fromInit_uniq _ _).symm, inj a ?_⟩
  rw [postR, rl, e]

theorem replaceFib (N : ModelCategory D) (X : D.Obj) :
    ∃ (Y : D.Obj) (i : D.Hom X Y), N.weq i ∧ IsFibrant N Y := by
  obtain ⟨Y, i, p, _, wi, fp, _⟩ := N.factor_acycCof_fib (N.toTerm X)
  rw [N.toTerm_uniq Y p] at fp
  exact ⟨Y, i, wi, fp⟩

theorem counitW (h : IsQuillenEquivalence M N L R a)
    (detect : ∀ {X Y : D.Obj} (p : D.Hom X Y), N.weq p ↔ M.weq (R.map p))
    (X : D.Obj) (hx : IsCofibrant M (R.obj X)) : N.weq (a.counit X) := by
  obtain ⟨Y, i, wi, fy⟩ := replaceFib N (L.obj (R.obj X))
  have w := (h.2 _ _ hx fy i).mp wi
  have wu := M.weq_of_comp_left w ((detect i).mp wi)
  apply (detect _).mpr
  exact M.weq_of_comp_right (by rw [a.right_triangle]; exact M.weq_id _) wu

end

section
variable {C D E : Cat} {F : Functor C D} {G : Functor D C}
  {L : Functor D E} {R : Functor E D} {U : Functor C E} {V : Functor E C}
  (a : Adjunction F G) (b : Adjunction L R) (c : Adjunction U V)
  (e : NatIso (compFunctor R G) V)

def adjMap {X : C.Obj} {Y : E.Obj} (f : E.Hom (L.obj (F.obj X)) Y) :=
  C.comp (a.toRight (b.toRight f)) (e.hom Y)

def comparison (X : C.Obj) :=
  left c (adjMap a b e (E.id (L.obj (F.obj X))))

theorem compareEq {X : C.Obj} {Y : E.Obj} (f : E.Hom (L.obj (F.obj X)) Y) :
    c.toRight (E.comp (comparison a b c e X) f) = adjMap a b e f := by
  unfold comparison adjMap
  erw [postR, rl, C.comp_assoc, ← e.natural]
  erw [← C.comp_assoc, ← postR, ← postR, E.id_comp]
  rfl

theorem compareW (P : ModelCategory E) (X : C.Obj) :
    P.weq (comparison a b c e X) := by
  let g := left b (left a (C.comp (c.toRight (E.id (U.obj X))) (e.inv (U.obj X))))
  have h : E.comp (comparison a b c e X) g = E.id (U.obj X) := by
    apply inj c
    rw [compareEq]
    unfold adjMap g
    erw [rl, rl, C.comp_assoc, e.inv_hom, C.comp_id]
  apply isoW P _ g h
  have s : adjMap a b e (E.comp g (comparison a b c e X)) =
      adjMap a b e (E.id (L.obj (F.obj X))) := by
    rw [← compareEq, ← E.comp_assoc, h, E.id_comp]
    unfold comparison
    rw [rl]
  unfold adjMap at s
  apply inj b
  apply inj a
  have d := congrArg (fun z => C.comp z (e.inv (L.obj (F.obj X)))) s
  erw [C.comp_assoc, e.hom_inv, C.comp_id, C.comp_assoc _ (e.hom _) (e.inv _),
    e.hom_inv, C.comp_id] at d
  exact d

variable {M : ModelCategory C} {P : ModelCategory E} {c}

include a b e

theorem composite (q : IsQuillenEquivalence M P U V c)
    {X : C.Obj} {Y : E.Obj} (hx : IsCofibrant M X) (hy : IsFibrant P Y)
    (f : E.Hom (L.obj (F.obj X)) Y) :
    P.weq f ↔ M.weq (a.toRight (b.toRight f)) := by
  have w := compareW a b c e P X
  have v := isoW M (e.hom Y) (e.inv Y) (e.hom_inv Y) (e.inv_hom Y)
  have iff := q.2 X Y hx hy (E.comp (comparison a b c e X) f)
  rw [compareEq] at iff
  exact ⟨fun h => M.weq_of_comp_left (iff.mp (P.weq_comp w h)) v,
    fun h => P.weq_of_comp_right (iff.mpr (M.weq_comp h v)) w⟩

theorem reflectMap (q : IsQuillenEquivalence M P U V c)
    {X Y : C.Obj} (hx : IsCofibrant M X) (hy : IsCofibrant M Y)
    (i : C.Hom X Y) (w : P.weq (L.map (F.map i))) : M.weq i := by
  obtain ⟨Z, j, wj, fz⟩ := replaceFib P (L.obj (F.obj Y))
  have h := (composite a b e q hy fz j).mp wj
  have t := (composite a b e q hx fz _).mp (P.weq_comp w wj)
  rw [preR, preR] at t
  exact M.weq_of_comp_left t h

theorem viaCounit (q : IsQuillenEquivalence M P U V c)
    {X : D.Obj} {Y : E.Obj} (hx : IsCofibrant M (G.obj X)) (hy : IsFibrant P Y)
    (f : E.Hom (L.obj X) Y) (w : P.weq (L.map (a.counit X))) :
    P.weq f ↔ M.weq (G.map (b.toRight f)) := by
  have t := composite a b e q hx hy (E.comp (L.map (a.counit X)) f)
  rw [preR, postR] at t
  have h : a.toRight (a.counit X) = C.id (G.obj X) := a.right_triangle X
  rw [h, C.id_comp] at t
  exact ⟨fun wf => t.mp (P.weq_comp w wf), fun hw => P.weq_of_comp_right (t.mpr hw) w⟩

end

theorem extSigma {X Y : SigmaSet} {f g : SigmaSetHom X Y}
    (h : ∀ n x, f.app n x = g.app n x) : f = g :=
  (SigmaSetHom.mk.injEq _ _ _ _).mpr (funext fun n => funext (h n))

def sumObj (X Y : SigmaSet) : SigmaSet where
  obj n := Sum (X.obj n) (Y.obj n)
  map f := Sum.elim (fun x => .inl (X.map f x)) (fun y => .inr (Y.map f y))
  map_id x := by
    cases x with
    | inl x => exact congrArg Sum.inl (X.map_id x)
    | inr y => exact congrArg Sum.inr (Y.map_id y)
  map_comp f g x := by
    cases x with
    | inl x => exact congrArg Sum.inl (X.map_comp f g x)
    | inr y => exact congrArg Sum.inr (Y.map_comp f g y)

def il (X Y : SigmaSet) : SigmaSetHom X (sumObj X Y) :=
  ⟨fun _ => Sum.inl, fun _ _ => rfl⟩

def ir (X Y : SigmaSet) : SigmaSetHom Y (sumObj X Y) :=
  ⟨fun _ => Sum.inr, fun _ _ => rfl⟩

def desc {X Y Z : SigmaSet} (f : SigmaSetHom X Z) (g : SigmaSetHom Y Z) :
    SigmaSetHom (sumObj X Y) Z where
  app n := Sum.elim (f.app n) (g.app n)
  natural i x := by
    cases x with
    | inl x => exact f.natural i x
    | inr y => exact g.natural i y

theorem sumExt {X Y Z : SigmaSet} {f g : SigmaSetHom (sumObj X Y) Z}
    (l : sigmaSetCat.comp (il X Y) f = sigmaSetCat.comp (il X Y) g)
    (r : sigmaSetCat.comp (ir X Y) f = sigmaSetCat.comp (ir X Y) g) : f = g := by
  apply extSigma
  intro n x
  cases x with
  | inl x => exact congrArg (fun t : SigmaSetHom X Z => t.app n x) l
  | inr y => exact congrArg (fun t : SigmaSetHom Y Z => t.app n y) r

section
variable {M : ModelCategory sigmaSetCat} {X Y : SigmaSet}

theorem liftObj (hx : IsCofibrant M X) {U V : sigmaSetCat.Obj} {p : sigmaSetCat.Hom U V}
    (fp : M.fib p) (wp : M.weq p) (v : sigmaSetCat.Hom X V) :
    ∃ h : sigmaSetCat.Hom X U, sigmaSetCat.comp h p = v := by
  obtain ⟨h, _, e⟩ := M.llp_cof_acycFib hx fp wp (M.fromInit U) v
    ((M.fromInit_uniq _ _).trans (M.fromInit_uniq _ _).symm)
  exact ⟨h, e⟩

theorem sumCof (hx : IsCofibrant M X) (hy : IsCofibrant M Y) :
    M.cof (il X Y) ∧ M.cof (ir X Y) := by
  constructor
  · apply M.cof_of_llp
    intro U V p fp wp u v e
    obtain ⟨h, t⟩ := liftObj hy fp wp (sigmaSetCat.comp (ir X Y) v)
    exact ⟨desc u h, rfl, sumExt e t⟩
  · apply M.cof_of_llp
    intro U V p fp wp u v e
    obtain ⟨h, t⟩ := liftObj hx fp wp (sigmaSetCat.comp (il X Y) v)
    exact ⟨desc h u, rfl, sumExt t e⟩

theorem brown {D : Cat} {N : ModelCategory D} {L : Functor sigmaSetCat D}
    {R : Functor D sigmaSetCat} {a : Adjunction L R} (h : IsLeftQuillen M N L R a)
    (hx : IsCofibrant M X) (hy : IsCofibrant M Y) (f : SigmaSetHom X Y)
    (wf : M.weq f) : N.weq (L.map f) := by
  obtain ⟨Z, j, p, cj, _, wp, e⟩ := M.factor_cof_acycFib (desc f (SigmaSetHom.id Y))
  let i := sigmaSetCat.comp (il X Y) j
  let k := sigmaSetCat.comp (ir X Y) j
  have ei : sigmaSetCat.comp i p = f :=
    congrArg (fun g => sigmaSetCat.comp (il X Y) g) e
  have ek : sigmaSetCat.comp k p = sigmaSetCat.id Y :=
    congrArg (fun g => sigmaSetCat.comp (ir X Y) g) e
  have ⟨cl, cr⟩ := sumCof hx hy
  have wi := (h.2 i (M.cof_comp cl cj) (M.weq_of_comp_left (ei.symm ▸ wf) wp)).2
  have wk := (h.2 k (M.cof_comp cr cj) (M.weq_of_comp_left (ek.symm ▸ M.weq_id Y) wp)).2
  have w : N.weq (L.map p) := by
    apply N.weq_of_comp_right _ wk
    erw [← L.map_comp, ek, L.map_id]
    exact N.weq_id _
  erw [← ei, L.map_comp]
  exact N.weq_comp wi w

end

def bit (x : Fin 2) : Bool := decide (x.val = 1)

def num (b : Bool) : Fin 2 := if b then 1 else 0

theorem swapBit (x : Fin 2) : bit (swapFin2 x) = (!bit x) := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem bitNum (b : Bool) : bit (num b) = b := by cases b <;> rfl

def encode : SSetHom BZ2 (vStar Sigma1ModSwap) where
  app n g := Quot.mk (@SwapRel n) (fun i => num (g.val i))
  natural := fun {m n} f g => by
    change Quot.mk (@SwapRel m) (fun i => num (g.val (f.fn i) ^^ g.val (f.fn 0))) =
      Quot.mk (@SwapRel m) (fun i => num (g.val (f.fn i)))
    cases g.val (f.fn 0)
    · simp only [Bool.xor_false]
    · symm
      apply Quot.sound
      unfold SwapRel
      funext i
      dsimp only
      cases g.val (f.fn i) <;> rfl

def norm {n : Nat} (f : SigmaHom n 1) : BZ2.obj n :=
  ⟨fun i => bit (f i) ^^ bit (f 0), Bool.xor_self _⟩

def decode : SSetHom (vStar Sigma1ModSwap) BZ2 where
  app n := Quot.lift (@norm n) (by
    intro f g h
    unfold SwapRel at h
    subst g
    apply Subtype.ext
    funext i
    dsimp only [norm]
    rw [swapBit, swapBit]
    cases bit (f i) <;> cases bit (f 0) <;> rfl)
  natural := fun {m n} f x => by
    induction x using Quot.ind with
    | _ g =>
      apply Subtype.ext
      funext i
      exact (cancel (bit (g (f.fn i))) (bit (g (f.fn 0))) (bit (g 0))).symm

theorem splitBZ : sSetCat.comp encode decode = sSetCat.id BZ2 := by
  change SSetHom.comp encode decode = SSetHom.id BZ2
  apply (SSetHom.mk.injEq _ _ _ _).mpr
  funext n g
  apply Subtype.ext
  funext i
  change (bit (num (g.val i)) ^^ bit (num (g.val ⟨0, _⟩))) = g.val i
  rw [bitNum, bitNum, g.property, Bool.xor_false]

theorem obstruction (kq : KanQuillenStructure) :
    ¬ kq.model.weq (vStarMap (sigmaToTerm Sigma1ModSwap)) := by
  intro w
  let u : SSetHom BZ2 (vStar Sigma0) := ⟨fun _ _ => (), fun _ _ => rfl⟩
  have wu : kq.model.weq u := kq.model.weq_retract
    ⟨encode, decode, sSetCat.id _, sSetCat.id _, splitBZ, rfl, rfl, rfl⟩ w
  have kt : IsKanComplex (vStar Sigma0) :=
    ⟨fun _ _ => ⟨(), fun _ _ => rfl⟩, fun _ _ _ => ⟨(), fun _ _ => rfl⟩⟩
  have triv (a b : KanPi1 (vStar Sigma0) ()) : a = b := by
    induction a using Quot.ind with
    | _ a =>
      induction b using Quot.ind with
      | _ b =>
        have e : a = b := Subtype.ext rfl
        rw [e]
  obtain ⟨a, b, ne⟩ := loops
  exact ne (kq.weq_kan_pi1_inj u kan kt wu BZ2.basepoint a b (triv _ _))

def section0 : SigmaSetHom Sigma0 (vShriek (vStar Sigma0)) where
  app n _ := Quot.mk (KanRel (vStar Sigma0) n) ⟨0, fun _ => 0, ()⟩
  natural _ _ := rfl

theorem inverse0 : sigmaSetCat.comp (vCounit Sigma0) section0 =
    sigmaSetCat.id (vShriek (vStar Sigma0)) := by
  apply extSigma
  intro n x
  induction x using Quot.ind with
  | _ g =>
    let f : DeltaHom g.deg 0 := ⟨fun _ => 0, fun _ _ _ => Nat.le_refl 0⟩
    exact Quot.sound (KanRel.step (A := vStar Sigma0) g.hom f ())

def emptyObj : SigmaSet where
  obj _ := Empty
  map _ x := x.elim
  map_id x := x.elim
  map_comp _ _ x := x.elim

variable {kq : KanQuillenStructure}

theorem cisCof (cis : CisinskiSigmaStructure kq) (X : SigmaSet) :
    IsCofibrant cis.model X := by
  apply (cis.cof_iff (cis.model.fromInit X)).mpr
  intro n x
  exact Empty.elim ((cis.model.fromInit emptyObj).app n x)

theorem epsW (can : CanonicalSigmaStructure kq) (X : SigmaSet) :
    can.model.weq (vCounit X) :=
  counitW can.v_quillen_equiv (fun f => can.weq_iff f) X (kq.all_cofibrant _)

theorem canonical (can : CanonicalSigmaStructure kq) (s : NaturalRealizationSetup kq) :
    IsQuillenEquivalence can.model s.serre s.natReal s.symSing s.natAdj := by
  have lq : IsLeftQuillen can.model s.serre s.natReal s.symSing s.natAdj := by
    apply leftQ s.natAdj
    intro X Y p fp
    have r := retractMap s.singCompat p
    have ⟨f,w⟩ := rightQ s.classicalQE.1 p fp
    exact ⟨(can.fib_iff _).mpr (kq.model.fib_retract r f),
      fun wp => (can.weq_iff _).mpr (kq.model.weq_retract r (w wp))⟩
  refine ⟨lq, ?_⟩
  intro X Y hx hy f
  have c := kq.all_cofibrant (vStar X)
  have w := brown lq (cofObj can.v_quillen_equiv.1 c) hx (vCounit X) (epsW can X)
  exact (viaCounit vAdjunction s.natAdj s.singCompat s.classicalQE c hy f w).trans
    (can.weq_iff (s.natAdj.toRight f)).symm

theorem bad (s : NaturalRealizationSetup kq) :
    ¬ s.serre.weq (s.natReal.map (vCounit Sigma1ModSwap)) := by
  intro w
  have w0 : s.serre.weq (s.natReal.map (vCounit Sigma0)) := by
    apply isoW s.serre _ (s.natReal.map section0)
    · erw [← s.natReal.map_comp, inverse0, s.natReal.map_id]
    · have h : sigmaSetCat.comp section0 (vCounit Sigma0) = sigmaSetCat.id Sigma0 := rfl
      erw [← s.natReal.map_comp, h, s.natReal.map_id]
  have z := s.serre.weq_comp w s.quotSimplexContractible
  have e := vAdjunction.counit_nat (sigmaToTerm Sigma1ModSwap)
  erw [← s.natReal.map_comp, ← e, s.natReal.map_comp] at z
  exact obstruction kq (reflectMap vAdjunction s.natAdj s.singCompat s.classicalQE
    (kq.all_cofibrant _) (kq.all_cofibrant _) (vStarMap (sigmaToTerm Sigma1ModSwap))
    (s.serre.weq_of_comp_left z w0))

end MO323801

open MO323801

theorem OMA.solution : type_of% @OMA.S_mo_323801.main := by
  refine ⟨⟨kan, loops⟩, ?_⟩
  intro kq can cis s
  have w := epsW can Sigma1ModSwap
  have n := bad s
  have h : ¬ IsLeftQuillen cis.model s.serre s.natReal s.symSing s.natAdj := by
    intro lq
    have wc := (cis.weq_iff _).mpr ((can.weq_iff _).mp w)
    exact n (brown lq (cisCof cis _) (cisCof cis _) (vCounit Sigma1ModSwap) wc)
  exact ⟨canonical can s, ⟨w, n⟩, fun p => n (p _ _ _ w), h, fun q => h q.1⟩
