import OMAStatements.S_mo_469786
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_469786

theorem w3_lc_ext {X : TopSpace} {f g : LocConst X} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem w3_snd {S : DirSystem} {i j : S.dir.Idx} (x : S.obj i) (y : S.obj j) (k : S.dir.Idx)
    (h1 : S.dir.le i k) (h2 : S.dir.le j k) (e : S.map h1 x = S.map h2 y) :
    dirLimMk S i x = dirLimMk S j y := Quot.sound ⟨k, h1, h2, e⟩

def w3phi {S T : DirSystem} (C : CofinalComparison S T) : DirectLimit S → DirectLimit T :=
  Quot.lift (fun p => dirLimMk T (C.toIdx p.1) (C.toMap p.1 p.2)) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, e⟩
    obtain ⟨k1, a1, b1, e1⟩ := C.to_compat h1 x
    obtain ⟨k2, a2, b2, e2⟩ := C.to_compat h2 y
    dsimp only at e
    rw [e] at e1
    exact (w3_snd _ _ k1 a1 b1 e1).trans (w3_snd _ _ k2 a2 b2 e2).symm)

def w3psi {S T : DirSystem} (C : CofinalComparison S T) : DirectLimit T → DirectLimit S :=
  Quot.lift (fun p => dirLimMk S (C.invIdx p.1) (C.invMap p.1 p.2)) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, e⟩
    obtain ⟨k1, a1, b1, e1⟩ := C.inv_compat h1 x
    obtain ⟨k2, a2, b2, e2⟩ := C.inv_compat h2 y
    dsimp only at e
    rw [e] at e1
    exact (w3_snd _ _ k1 a1 b1 e1).trans (w3_snd _ _ k2 a2 b2 e2).symm)

theorem w3_part2 (S T : DirSystem) (C : CofinalComparison S T) :
    Nonempty (DirectLimit S ≃ DirectLimit T) := by
  refine ⟨⟨w3phi C, w3psi C, ?_, ?_⟩⟩
  · intro q
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨i, x⟩ := p
      obtain ⟨k, h1, h2, e⟩ := C.left_cofinal i x
      exact w3_snd _ _ k h1 h2 e
  · intro q
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨i, x⟩ := p
      obtain ⟨k, h1, h2, e⟩ := C.right_cofinal i x
      exact w3_snd _ _ k h1 h2 e


theorem w3_inj (X : TopSpace) (A : X.Carrier → Prop) :
    Function.Injective (tautnessMap h0Functor X A) := by
  intro q1 q2
  induction q1 using Quot.ind with
  | mk p1 =>
  induction q2 using Quot.ind with
  | mk p2 =>
  obtain ⟨U, u⟩ := p1
  obtain ⟨V, v⟩ := p2
  intro h
  have hv : ∀ a : {x // A x}, u.toFun ⟨a.1, U.superset a.1 a.2⟩ = v.toFun ⟨a.1, V.superset a.1 a.2⟩ :=
    fun a => congrArg (fun g : LocConst (subspaceTop X A) => g.toFun a) h
  choose Wu hWu using fun m => u.isOpen_fiber m
  choose Wv hWv using fun m => v.isOpen_fiber m
  let W : OpenNbhd X A :=
    { set := fun x => ∃ m : Int, (Wu m x ∧ U.set x) ∧ (Wv m x ∧ V.set x)
      isOpen := X.isOpen_sUnion (fun m x => (Wu m x ∧ U.set x) ∧ (Wv m x ∧ V.set x))
        (fun m => X.isOpen_inter (X.isOpen_inter (hWu m).1 U.isOpen)
          (X.isOpen_inter (hWv m).1 V.isOpen))
      superset := fun x hx => ⟨u.toFun ⟨x, U.superset x hx⟩,
        ⟨((hWu _).2 ⟨x, U.superset x hx⟩).1 rfl, U.superset x hx⟩,
        ⟨((hWv _).2 ⟨x, V.superset x hx⟩).1 (hv ⟨x, hx⟩).symm, V.superset x hx⟩⟩ }
  have h1 : ∀ x, W.set x → U.set x := fun x hx => by
    obtain ⟨m, ⟨_, a⟩, _⟩ := hx; exact a
  have h2 : ∀ x, W.set x → V.set x := fun x hx => by
    obtain ⟨m, _, ⟨_, a⟩⟩ := hx; exact a
  apply Quot.sound
  refine ⟨W, h1, h2, ?_⟩
  apply w3_lc_ext
  rintro ⟨x, hx⟩
  obtain ⟨m, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hx
  show u.toFun ⟨x, _⟩ = v.toFun ⟨x, _⟩
  rw [((hWu m).2 ⟨x, a2⟩).2 a1, ((hWv m).2 ⟨x, b2⟩).2 b1]

theorem w3_surj (X : TopSpace) (A : X.Carrier → Prop) (hs : FiberSeparable X A) :
    Function.Surjective (tautnessMap h0Functor X A) := by
  intro f
  obtain ⟨sep, hop, hsep⟩ := hs f
  let U : OpenNbhd X A :=
    { set := fun x => ∃ m : Int, sep x = some m
      isOpen := X.isOpen_sUnion (fun m x => sep x = some m) hop
      superset := fun x hx => ⟨_, hsep ⟨x, hx⟩⟩ }
  let g : LocConst (subspaceTop X U.set) :=
    { toFun := fun y => (sep y.1).getD 0
      isOpen_fiber := fun m => ⟨fun x => sep x = some m, hop m, by
        rintro ⟨y, m', hm'⟩
        show (sep y).getD 0 = m ↔ sep y = some m
        rw [hm']
        simp⟩ }
  refine ⟨dirLimMk _ U g, ?_⟩
  apply w3_lc_ext
  intro a
  show (sep a.1).getD 0 = f.toFun a
  rw [hsep a]
  rfl

theorem w3_part3 (X : TopSpace) (A : X.Carrier → Prop) :
    Function.Injective (tautnessMap h0Functor X A) ∧
      (FiberSeparable X A → IsTautAt h0Functor X A) :=
  ⟨w3_inj X A, fun hs => ⟨w3_inj X A, w3_surj X A hs⟩⟩

theorem w3_disc_sep (α : Type) (A : α → Prop) : FiberSeparable (discreteTop α) A := by
  classical
  intro f
  exact ⟨fun x => if h : A x then some (f.toFun ⟨x, h⟩) else none, fun _ => trivial,
    fun x => by simp [x.2]⟩

def w3c (n : Nat) (m : Int) : LocConst (tailInvSystem.space n) := ⟨fun _ => m, fun _ => trivial⟩

def w3ev : DirectLimit (applyFunctor h0Functor tailInvSystem) → Prop :=
  Quot.lift (fun p => ∃ N : Nat, ∀ (k : Nat) (h : Nat.le p.1 k), N ≤ k → p.2.toFun ⟨k, h⟩ = 0) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, e⟩
    have e' : ∀ (t : Nat) (ht : Nat.le k t), x.toFun ⟨t, Nat.le_trans h1 ht⟩ = y.toFun ⟨t, Nat.le_trans h2 ht⟩ :=
      fun t ht => congrArg (fun g : LocConst (tailInvSystem.space k) => g.toFun ⟨t, ht⟩) e
    apply propext
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨max N k, fun t ht hNt => ?_⟩
      rw [← e' t (le_of_max_le_right hNt)]
      exact hN t _ (le_of_max_le_left hNt)
    · rintro ⟨N, hN⟩
      refine ⟨max N k, fun t ht hNt => ?_⟩
      rw [e' t (le_of_max_le_right hNt)]
      exact hN t _ (le_of_max_le_left hNt))

theorem w3_tail_ne : dirLimMk (applyFunctor h0Functor tailInvSystem) (0 : Nat) (w3c 0 0) ≠
    dirLimMk (applyFunctor h0Functor tailInvSystem) (0 : Nat) (w3c 0 1) := by
  intro h
  have h1 : w3ev (dirLimMk (applyFunctor h0Functor tailInvSystem) (0 : Nat) (w3c 0 0)) :=
    ⟨0, fun _ _ _ => rfl⟩
  rw [h] at h1
  obtain ⟨N, hN⟩ := h1
  have := hN N (Nat.zero_le N) (Nat.le_refl N)
  exact absurd this (by show ¬ ((1 : Int) = 0); decide)

theorem w3_tail_empty : (invLimitTop tailInvSystem).Carrier → False := by
  intro s
  have hc := s.2 (i := (0 : Nat)) (j := (s.1 (0 : Nat)).1 + 1) (Nat.zero_le _)
  have h3 : (s.1 ((s.1 (0 : Nat)).1 + 1)).1 = (s.1 (0 : Nat)).1 := congrArg Subtype.val hc
  have h4 := (s.1 ((s.1 (0 : Nat)).1 + 1)).2
  omega

theorem w3_part4 :
    (∀ (n : tailInvSystem.dir.Idx) (A : (tailInvSystem.space n).Carrier → Prop),
        IsTautAt h0Functor (tailInvSystem.space n) A) ∧
     ((invLimitTop tailInvSystem).Carrier → False) ∧
     (∃ u v : DirectLimit (applyFunctor h0Functor tailInvSystem), u ≠ v) ∧
     ¬ IsContinuousAt h0Functor tailInvSystem := by
  refine ⟨fun n A => (w3_part3 _ A).2 (w3_disc_sep _ A), w3_tail_empty, ⟨_, _, w3_tail_ne⟩, ?_⟩
  intro hc
  apply w3_tail_ne
  apply hc.1
  exact w3_lc_ext (fun x => (w3_tail_empty x).elim)

def w3pt (c : Fin 2) : (invLimitTop constFin2InvSystem).Carrier := ⟨fun _ => c, fun _ => rfl⟩

def w3d (m : Int) : LocConst (constFin2InvSystem.space (0 : Nat)) := ⟨fun _ => m, fun _ => trivial⟩

theorem w3_part5 :
    IsContinuousAt h0Functor constFin2InvSystem ∧
      ∃ u v : DirectLimit (applyFunctor h0Functor constFin2InvSystem), u ≠ v := by
  refine ⟨⟨?_, ?_⟩, dirLimMk _ (0 : Nat) (w3d 0), dirLimMk _ (0 : Nat) (w3d 1), ?_⟩
  · intro q1 q2
    induction q1 using Quot.ind with
    | mk p1 =>
    induction q2 using Quot.ind with
    | mk p2 =>
    obtain ⟨i, f⟩ := p1
    obtain ⟨j, g⟩ := p2
    intro h
    have hfg : ∀ c, f.toFun c = g.toFun c := fun c =>
      congrArg (fun φ : LocConst (invLimitTop constFin2InvSystem) => φ.toFun (w3pt c)) h
    apply Quot.sound
    exact ⟨(max (i : Nat) (j : Nat) : Nat), Nat.le_max_left (i : Nat) (j : Nat), Nat.le_max_right (i : Nat) (j : Nat), w3_lc_ext hfg⟩
  · intro hh
    refine ⟨dirLimMk _ (0 : Nat) ⟨fun c => hh.toFun (w3pt c), fun _ => trivial⟩, ?_⟩
    apply w3_lc_ext
    intro s
    show hh.toFun (w3pt (s.1 (0 : Nat))) = hh.toFun s
    congr 1
    apply Subtype.ext
    funext n
    exact (s.2 (i := (0 : Nat)) (j := n) (Nat.zero_le n)).symm
  · intro h
    have := congrArg (fun q => (continuityMap h0Functor constFin2InvSystem q).toFun (w3pt 0)) h
    exact absurd this (by decide)


theorem w3_mm (F : ContraFunctor) {X : TopSpace} {S1 S2 S3 : X.Carrier → Prop}
    (h1 : ∀ x, S1 x → S2 x) (h2 : ∀ x, S2 x → S3 x) (h3 : ∀ x, S1 x → S3 x)
    (u : F.obj (subspaceTop X S3)) :
    F.map (subspaceIncl h1) (F.map (subspaceIncl h2) u) = F.map (subspaceIncl h3) u := by
  rw [← F.map_comp]
  exact F.map_congr _ _ (fun _ => rfl) u

def w3to (X : TopSpace) (A : X.Carrier → Prop) :
    ContinuousMap (subspaceTop X A) (invLimitTop (closedNbhdSystem X A)) where
  toFun a := ⟨fun C => ⟨a.1, C.interior_disjoint_compl a.1 (C.superset_interior a.1 a.2)⟩,
    fun _ => rfl⟩
  isOpen_preimage := by
    intro U hU
    refine ⟨fun x => ∃ p : { W' : X.Carrier → Prop // X.IsOpen W' ∧
        ∀ a : {x // A x}, W' a.1 → U ⟨fun C => ⟨a.1, C.interior_disjoint_compl a.1
          (C.superset_interior a.1 a.2)⟩, fun _ => rfl⟩ }, p.1 x,
      X.isOpen_sUnion _ (fun p => p.2.1), ?_⟩
    intro a
    constructor
    · intro ha
      obtain ⟨i, V, hV, hVs, hsub⟩ := hU _ ha
      obtain ⟨W0, hW0, hVW⟩ := hV
      refine ⟨⟨W0, hW0, fun a' ha' => hsub _ ((hVW _).2 ha')⟩, (hVW _).1 hVs⟩
    · rintro ⟨p, hp⟩
      exact p.2.2 a hp

theorem w3_baseLe (X : TopSpace) (A : X.Carrier → Prop) (C : ClosedNbhd X A) :
    (closedNbhdSystem X A).dir.le (closedNbhdSystem X A).dir.base C := fun _ _ h => h

def w3inv (X : TopSpace) (A : X.Carrier → Prop) (hR : RegularClosed X A) :
    ContinuousMap (invLimitTop (closedNbhdSystem X A)) (subspaceTop X A) where
  toFun s := ⟨(s.1 (closedNbhdSystem X A).dir.base).1, hR.inter_eq _ (fun C => by
    have e := s.2 (w3_baseLe X A C)
    have e2 : (s.1 C).1 = (s.1 (closedNbhdSystem X A).dir.base).1 := congrArg Subtype.val e
    rw [← e2]
    exact (s.1 C).2)⟩
  isOpen_preimage := by
    rintro V ⟨W0, hW0, hVW⟩ s hs
    refine ⟨(closedNbhdSystem X A).dir.base, fun y => W0 y.1, ⟨W0, hW0, fun _ => Iff.rfl⟩,
      (hVW _).1 hs, fun t ht => (hVW _).2 ht⟩

theorem w3_left (X : TopSpace) (A : X.Carrier → Prop) (hR : RegularClosed X A) (a) :
    (w3inv X A hR).toFun ((w3to X A).toFun a) = a := rfl

theorem w3_right (X : TopSpace) (A : X.Carrier → Prop) (hR : RegularClosed X A) (s) :
    (w3to X A).toFun ((w3inv X A hR).toFun s) = s := by
  apply Subtype.ext
  funext C
  apply Subtype.ext
  exact (congrArg Subtype.val (s.2 (w3_baseLe X A C))).symm

def w3homeo (X : TopSpace) (A : X.Carrier → Prop) (hR : RegularClosed X A) :
    Homeo (subspaceTop X A) (invLimitTop (closedNbhdSystem X A)) :=
  ⟨w3to X A, w3inv X A hR, w3_left X A hR, w3_right X A hR⟩

theorem w3_AC (X : TopSpace) (A : X.Carrier → Prop) (C : ClosedNbhd X A) :
    ∀ x, A x → C.set x := fun x hx => C.interior_disjoint_compl x (C.superset_interior x hx)

theorem w3_R (F : ContraFunctor) (X : TopSpace) (A : X.Carrier → Prop) (C : ClosedNbhd X A)
    (v : F.obj (subspaceTop X C.set)) :
    F.map (w3to X A) (continuityMap F (closedNbhdSystem X A)
      (dirLimMk (applyFunctor F (closedNbhdSystem X A)) C v)) =
      F.map (subspaceIncl (w3_AC X A C)) v := by
  exact (F.map_comp (invLimitProj (closedNbhdSystem X A) C) (w3to X A) v).symm.trans
    (F.map_congr _ _ (fun _ => rfl) v)

def w3int (X : TopSpace) (A : X.Carrier → Prop) (C : ClosedNbhd X A) : OpenNbhd X A :=
  ⟨C.interior, C.interior_open, C.superset_interior⟩

def w3Psi (F : ContraFunctor) (X : TopSpace) (A : X.Carrier → Prop) :
    DirectLimit (applyFunctor F (closedNbhdSystem X A)) →
      DirectLimit (applyFunctor F (openNbhdSystem X A)) :=
  Quot.lift (fun p => dirLimMk (applyFunctor F (openNbhdSystem X A)) (w3int X A p.1)
    (F.map (subspaceIncl p.1.interior_disjoint_compl) p.2)) (by
    rintro ⟨C1, v1⟩ ⟨C2, v2⟩ ⟨K, h1, h2, e⟩
    change F.map (subspaceIncl h1) v1 = F.map (subspaceIncl h2) v2 at e
    let W : OpenNbhd X A := ⟨fun x => K.interior x ∧ (C1.interior x ∧ C2.interior x),
      X.isOpen_inter K.interior_open (X.isOpen_inter C1.interior_open C2.interior_open),
      fun x hx => ⟨K.superset_interior x hx, C1.superset_interior x hx, C2.superset_interior x hx⟩⟩
    have k1 : ∀ x, W.set x → K.set x := fun x hx => K.interior_disjoint_compl x hx.1
    have g1 : ∀ x, K.set x → C1.set x := h1
    have g2 : ∀ x, K.set x → C2.set x := h2
    have a1 := (w3_mm F (fun x (hx : W.set x) => hx.2.1) C1.interior_disjoint_compl
      (fun x hx => g1 x (k1 x hx)) v1).trans (w3_mm F k1 g1 _ v1).symm
    have a2 := (w3_mm F (fun x (hx : W.set x) => hx.2.2) C2.interior_disjoint_compl
      (fun x hx => g2 x (k1 x hx)) v2).trans (w3_mm F k1 g2 _ v2).symm
    apply Quot.sound
    exact ⟨W, fun x hx => hx.2.1, fun x hx => hx.2.2,
      a1.trans ((congrArg (F.map (subspaceIncl k1)) e).trans a2.symm)⟩)

theorem w3_part1b (F : ContraFunctor) (X : TopSpace) (A : X.Carrier → Prop)
    (hR : RegularClosed X A) (hc : IsContinuousAt F (closedNbhdSystem X A)) :
    IsTautAt F X A := by
  have hb : Function.Bijective (F.map (w3to X A)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨F.map (w3inv X A hR), ?_, ?_⟩
    · intro y
      rw [← F.map_comp]
      rw [F.map_congr _ (ContinuousMap.id _) (fun s => w3_right X A hR s), F.map_id]
    · intro y
      rw [← F.map_comp]
      rw [F.map_congr _ (ContinuousMap.id _) (fun s => w3_left X A hR s), F.map_id]
  have hRb := hb.comp hc
  constructor
  · intro q1 q2
    induction q1 using Quot.ind with
    | mk p1 =>
    induction q2 using Quot.ind with
    | mk p2 =>
    obtain ⟨U, u⟩ := p1
    obtain ⟨U', u'⟩ := p2
    intro h
    obtain ⟨C, hC⟩ := hR.closed_nbhd_cofinal U
    obtain ⟨C', hC'⟩ := hR.closed_nbhd_cofinal U'
    have e1 : (F.map (w3to X A) ∘ continuityMap F (closedNbhdSystem X A))
        (dirLimMk _ C (F.map (subspaceIncl hC) u)) = tautnessMap F X A (dirLimMk _ U u) := by
      exact (w3_R F X A C _).trans (w3_mm F _ _ _ u)
    have e2 : (F.map (w3to X A) ∘ continuityMap F (closedNbhdSystem X A))
        (dirLimMk _ C' (F.map (subspaceIncl hC') u')) = tautnessMap F X A (dirLimMk _ U' u') := by
      exact (w3_R F X A C' _).trans (w3_mm F _ _ _ u')
    have e3 := hRb.1 (e1.trans (h.trans e2.symm))
    have e4 := congrArg (w3Psi F X A) e3
    have f1 : w3Psi F X A (dirLimMk _ C (F.map (subspaceIncl hC) u)) = dirLimMk _ U u := by
      apply Quot.sound
      refine ⟨w3int X A C, fun _ h => h, fun x hx => hC x (C.interior_disjoint_compl x hx), ?_⟩
      exact (w3_mm F (fun _ h => h) C.interior_disjoint_compl C.interior_disjoint_compl _).trans
        (w3_mm F C.interior_disjoint_compl hC (fun x hx => hC x (C.interior_disjoint_compl x hx)) u)
    have f2 : w3Psi F X A (dirLimMk _ C' (F.map (subspaceIncl hC') u')) = dirLimMk _ U' u' := by
      apply Quot.sound
      refine ⟨w3int X A C', fun _ h => h, fun x hx => hC' x (C'.interior_disjoint_compl x hx), ?_⟩
      exact (w3_mm F (fun _ h => h) C'.interior_disjoint_compl C'.interior_disjoint_compl _).trans
        (w3_mm F C'.interior_disjoint_compl hC' (fun x hx => hC' x (C'.interior_disjoint_compl x hx)) u')
    exact f1.symm.trans (e4.trans f2)
  · intro y
    obtain ⟨q, hq⟩ := hRb.2 y
    induction q using Quot.ind with
    | mk p =>
    obtain ⟨C, v⟩ := p
    refine ⟨dirLimMk _ (w3int X A C) (F.map (subspaceIncl C.interior_disjoint_compl) v), ?_⟩
    rw [← hq]
    exact (w3_mm F _ _ (w3_AC X A C) v).trans (w3_R F X A C v).symm

end OMA.S_mo_469786

theorem OMA.solution : type_of% @OMA.S_mo_469786.main := by
  open OMA.S_mo_469786 in
  exact ⟨fun X A hR => ⟨⟨w3homeo X A hR⟩, fun F hc => w3_part1b F X A hR hc⟩,
    w3_part2, w3_part3, w3_part4, w3_part5⟩
