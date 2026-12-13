import OMAStatements.S_mo_498383

namespace OMA.P_mo_498383

open OMA.S_mo_498383

/-! ### Basic constructive module & homomorphism lemmas -/

private lemma mod_add_zero {R : CRing} (M : RMod R) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma mod_add_right_neg {R : CRing} (M : RMod R) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private lemma mod_neg_add_cancel_left {R : CRing} (M : RMod R) (x y : M.carrier) :
    M.add (M.neg x) (M.add x y) = y := by
  rw [← M.add_assoc, M.add_left_neg, M.zero_add]

private lemma mod_add_neg_cancel_right {R : CRing} (M : RMod R) (x y : M.carrier) :
    M.add (M.add x y) (M.neg y) = x := by
  rw [M.add_assoc, mod_add_right_neg, mod_add_zero]

private lemma mod_sub_eq_zero {R : CRing} (M : RMod R) {x y : M.carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun t => M.add t y) h
  rw [M.add_assoc, M.add_left_neg, mod_add_zero, M.zero_add] at h1
  exact h1

private lemma mod_neg_eq_of_add_eq_zero {R : CRing} (M : RMod R) {x y : M.carrier}
    (h : M.add x y = M.zero) : M.neg x = y := by
  have h1 := congrArg (fun t => M.add (M.neg x) t) h
  rw [mod_neg_add_cancel_left, mod_add_zero] at h1
  exact h1.symm

private lemma mod_neg_zero {R : CRing} (M : RMod R) : M.neg M.zero = M.zero :=
  mod_neg_eq_of_add_eq_zero M (M.zero_add M.zero)

private lemma mod_neg_add {R : CRing} (M : RMod R) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply mod_neg_eq_of_add_eq_zero
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
    mod_add_right_neg, mod_add_zero, mod_add_right_neg]

private lemma mod_neg_smul {R : CRing} (M : RMod R) (r : R.carrier) (x : M.carrier) :
    M.neg (M.smul r x) = M.smul r (M.neg x) := by
  apply mod_neg_eq_of_add_eq_zero
  rw [← M.smul_add, mod_add_right_neg, M.smul_zero]

private lemma mod_zero_smul {R : CRing} (M : RMod R) (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  have h : M.add (M.smul R.zero x) (M.smul R.zero x) = M.smul R.zero x := by
    rw [← M.add_smul, R.zero_add]
  have h2 := congrArg (fun t => M.add t (M.neg (M.smul R.zero x))) h
  rw [mod_add_neg_cancel_right, mod_add_right_neg] at h2
  exact h2

private lemma modHom_map_neg {R : CRing} {M N : RMod R}
    (f : ModHom M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  symm
  apply mod_neg_eq_of_add_eq_zero
  rw [← f.map_add, mod_add_right_neg, f.map_zero]

private lemma modHom_ext {R : CRing} {M N : RMod R} {f g : ModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

private def modHom_neg {R : CRing} {M N : RMod R} (f : ModHom M N) : ModHom M N where
  toFun x := N.neg (f.toFun x)
  map_zero := by rw [f.map_zero, mod_neg_zero]
  map_add x y := by rw [f.map_add, mod_neg_add]
  map_smul r x := by rw [f.map_smul, mod_neg_smul]

private def modHom_sub {R : CRing} {M N : RMod R} (f g : ModHom M N) : ModHom M N :=
  ModHom.add f (modHom_neg g)

/-! ### Part 1: Sufficient condition (`F` exact, `G` preserves surjections) -/

private lemma adj_preserves_proj {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R}
    (adj : AddAdjunction F G) (hG : PreservesSurj G) {P : RMod R} (hP : IsProjective P) :
    IsProjective (F.obj P) := by
  intro M N e he f
  have hGe : IsSurj (G.map e) := hG e he
  rcases hP (G.obj M) (G.obj N) (G.map e) hGe (adj.homEquiv P N f) with ⟨g', hg'⟩
  refine ⟨(adj.homEquiv P M).symm g', ?_⟩
  have hcomp : ModHom.comp e ((adj.homEquiv P M).symm g') = f := by
    apply (adj.homEquiv P N).injective
    apply modHom_ext
    intro x
    rw [adj.natural_right P e ((adj.homEquiv P M).symm g') x]
    rw [(adj.homEquiv P M).apply_symm_apply g']
    exact hg' x
  intro x
  exact congrArg (fun h : ModHom (F.obj P) N => h.toFun x) hcomp

private def mapProjRes {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R}
    (adj : AddAdjunction F G) (hFex : PreservesExact F)
    (hFsurj : PreservesSurj F) (hGsurj : PreservesSurj G)
    {d : RMod R} (P : ProjRes d) : ProjRes (F.obj d) where
  obj n := F.obj (P.obj n)
  proj n := adj_preserves_proj adj hGsurj (P.proj n)
  aug := F.map P.aug
  aug_surj := hFsurj P.aug P.aug_surj
  d n := F.map (P.d n)
  exact_zero := hFex (P.d 0) P.aug P.exact_zero
  exact_succ n := hFex (P.d (n + 1)) (P.d n) (P.exact_succ n)

private lemma homEquiv_symm_zero {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R}
    (adj : AddAdjunction F G) (d : RMod R) (c : RMod S) :
    (adj.homEquiv d c).symm (ModHom.zero d (G.obj c)) = ModHom.zero (F.obj d) c := by
  apply (adj.homEquiv d c).injective
  rw [(adj.homEquiv d c).apply_symm_apply]
  apply modHom_ext
  intro x
  exact (adj.homEquiv_zero d c x).symm

private lemma homEquiv_symm_add {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R}
    (adj : AddAdjunction F G) (d : RMod R) (c : RMod S)
    (f g : ModHom d (G.obj c)) :
    (adj.homEquiv d c).symm (ModHom.add f g) =
      ModHom.add ((adj.homEquiv d c).symm f) ((adj.homEquiv d c).symm g) := by
  apply (adj.homEquiv d c).injective
  rw [(adj.homEquiv d c).apply_symm_apply]
  apply modHom_ext
  intro x
  rw [adj.homEquiv_add d c ((adj.homEquiv d c).symm f) ((adj.homEquiv d c).symm g) x]
  rw [(adj.homEquiv d c).apply_symm_apply, (adj.homEquiv d c).apply_symm_apply]
  rfl

private lemma homEquiv_symm_natural_left {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R}
    (adj : AddAdjunction F G) {d' d : RMod R} (c : RMod S)
    (u : ModHom d' d) (f : ModHom d (G.obj c)) :
    (adj.homEquiv d' c).symm (ModHom.comp f u) =
      ModHom.comp ((adj.homEquiv d c).symm f) (F.map u) := by
  apply (adj.homEquiv d' c).injective
  rw [(adj.homEquiv d' c).apply_symm_apply]
  apply modHom_ext
  intro x
  rw [adj.natural_left c u ((adj.homEquiv d c).symm f) x]
  rw [(adj.homEquiv d c).apply_symm_apply]
  rfl

private def cocycleToRight {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R}
    (adj : AddAdjunction F G) (hFex : PreservesExact F)
    (hFsurj : PreservesSurj F) (hGsurj : PreservesSurj G)
    {d : RMod R} (P : ProjRes d) (c : RMod S) (i : Nat)
    (f : Cocycle (mapProjRes adj hFex hFsurj hGsurj P) c i) :
    Cocycle P (G.obj c) i :=
  ⟨adj.homEquiv (P.obj i) c f.val, fun x => by
    let fv : ModHom (F.obj (P.obj i)) c := f.val
    have hcomp : ModHom.comp fv (F.map (P.d i)) = ModHom.zero (F.obj (P.obj (i + 1))) c :=
      modHom_ext (fun y => f.property y)
    have h1 := adj.natural_left c (P.d i) fv x
    rw [hcomp, adj.homEquiv_zero] at h1
    exact h1.symm⟩

private def cocycleToLeft {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R}
    (adj : AddAdjunction F G) (hFex : PreservesExact F)
    (hFsurj : PreservesSurj F) (hGsurj : PreservesSurj G)
    {d : RMod R} (P : ProjRes d) (c : RMod S) (i : Nat)
    (g : Cocycle P (G.obj c) i) :
    Cocycle (mapProjRes adj hFex hFsurj hGsurj P) c i :=
  ⟨(adj.homEquiv (P.obj i) c).symm g.val, fun x => by
    have hcomp : ModHom.comp g.val (P.d i) = ModHom.zero (P.obj (i + 1)) (G.obj c) :=
      modHom_ext (fun y => g.property y)
    have h1 := homEquiv_symm_natural_left adj c (P.d i) g.val
    rw [hcomp, homEquiv_symm_zero] at h1
    exact (congrArg (fun h : ModHom (F.obj (P.obj (i + 1))) c => h.toFun x) h1).symm⟩

private def extAdjEquiv {R S : CRing} {F : AddFunctor R S} {G : AddFunctor S R}
    (adj : AddAdjunction F G) (hFex : PreservesExact F)
    (hFsurj : PreservesSurj F) (hGsurj : PreservesSurj G)
    {d : RMod R} (P : ProjRes d) (c : RMod S) (i : Nat) :
    Ext (mapProjRes adj hFex hFsurj hGsurj P) c i ≃ Ext P (G.obj c) i where
  toFun := Quot.lift
    (fun f => Quot.mk _ (cocycleToRight adj hFex hFsurj hGsurj P c i f))
    (fun f g h => Quot.sound <| match i, f, g, h with
      | 0, f, g, h => fun x => by
          have heq : f.val = g.val := modHom_ext h
          exact congrArg (fun u => (adj.homEquiv (P.obj 0) c u).toFun x) heq
      | k + 1, f, g, ⟨s, hs⟩ => by
          let fv : ModHom (F.obj (P.obj (k + 1))) c := f.val
          let gv : ModHom (F.obj (P.obj (k + 1))) c := g.val
          let sv : ModHom (F.obj (P.obj k)) c := s
          refine ⟨adj.homEquiv (P.obj k) c sv, fun x => ?_⟩
          have heq : fv = ModHom.add gv (ModHom.comp sv (F.map (P.d k))) := modHom_ext hs
          change (adj.homEquiv (P.obj (k + 1)) c fv).toFun x = _
          rw [heq, adj.homEquiv_add, adj.natural_left]
          rfl)
  invFun := Quot.lift
    (fun g => Quot.mk _ (cocycleToLeft adj hFex hFsurj hGsurj P c i g))
    (fun f g h => Quot.sound <| match i, f, g, h with
      | 0, f, g, h => fun x => by
          have heq : f.val = g.val := modHom_ext h
          exact congrArg (fun u => ((adj.homEquiv (P.obj 0) c).symm u).toFun x) heq
      | k + 1, f, g, ⟨s, hs⟩ => by
          refine ⟨(adj.homEquiv (P.obj k) c).symm s, fun x => ?_⟩
          have heq : f.val = ModHom.add g.val (ModHom.comp s (P.d k)) := modHom_ext hs
          change ((adj.homEquiv (P.obj (k + 1)) c).symm f.val).toFun x = _
          rw [heq, homEquiv_symm_add, homEquiv_symm_natural_left]
          rfl)
  left_inv := fun q => by
    induction q using Quot.ind with | _ f =>
    change Quot.mk _ (cocycleToLeft adj hFex hFsurj hGsurj P c i
      (cocycleToRight adj hFex hFsurj hGsurj P c i f)) = Quot.mk _ f
    congr 1
    apply Subtype.ext
    exact (adj.homEquiv (P.obj i) c).symm_apply_apply f.val
  right_inv := fun q => by
    induction q using Quot.ind with | _ g =>
    change Quot.mk _ (cocycleToRight adj hFex hFsurj hGsurj P c i
      (cocycleToLeft adj hFex hFsurj hGsurj P c i g)) = Quot.mk _ g
    congr 1
    apply Subtype.ext
    exact (adj.homEquiv (P.obj i) c).apply_symm_apply g.val

private lemma part1 :
    ∀ {R S : CRing} (F : AddFunctor R S) (G : AddFunctor S R),
      AddAdjunction F G →
      PreservesExact F → PreservesSurj F → PreservesSurj G →
      ∀ (d : RMod R) (P : ProjRes d),
        ∃ (FP : ProjRes (F.obj d)),
          (∀ n, FP.obj n = F.obj (P.obj n)) ∧
          (∀ (i : Nat),
            ∃ (e : ∀ c : RMod S, Ext FP c i ≃ Ext P (G.obj c) i),
              ∀ {c c' : RMod S} (v : ModHom c c') (x : Ext FP c i),
                e c' (Ext.mapRight FP v i x) =
                  Ext.mapRight P (G.map v) i (e c x)) := by
  intro R S F G adj hFex hFsurj hGsurj d P
  refine ⟨mapProjRes adj hFex hFsurj hGsurj P, fun _ => rfl, fun i => ?_⟩
  refine ⟨fun c => extAdjEquiv adj hFex hFsurj hGsurj P c i, ?_⟩
  intro c c' v x
  induction x using Quot.ind with | _ f =>
  cases i with
  | zero =>
    change Quot.mk _ (cocycleToRight adj hFex hFsurj hGsurj P c' 0
        (Cocycle.mapRight (mapProjRes adj hFex hFsurj hGsurj P) v 0 f)) =
      Quot.mk _ (Cocycle.mapRight P (G.map v) 0
        (cocycleToRight adj hFex hFsurj hGsurj P c 0 f))
    congr 1
    apply Subtype.ext
    apply modHom_ext
    intro a
    exact adj.natural_right (P.obj 0) v f.val a
  | succ k =>
    change Quot.mk _ (cocycleToRight adj hFex hFsurj hGsurj P c' (k + 1)
        (Cocycle.mapRight (mapProjRes adj hFex hFsurj hGsurj P) v (k + 1) f)) =
      Quot.mk _ (Cocycle.mapRight P (G.map v) (k + 1)
        (cocycleToRight adj hFex hFsurj hGsurj P c (k + 1) f))
    congr 1
    apply Subtype.ext
    apply modHom_ext
    intro a
    exact adj.natural_right (P.obj (k + 1)) v f.val a

/-! ### Concrete rings `ZRing`, `Z2Ring`, and modules -/

private def ZRing : CRing where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

private def Z2Ring : CRing where
  carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

private def ZMod : RMod ZRing where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  one_smul := Int.one_mul
  mul_smul := Int.mul_assoc
  smul_zero := Int.mul_zero
  smul_add := Int.mul_add
  add_smul := Int.add_mul

private def Z2Mod : RMod Z2Ring where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  smul := and
  add_assoc := Z2Ring.add_assoc
  zero_add := Z2Ring.zero_add
  add_comm := Z2Ring.add_comm
  add_left_neg := Z2Ring.add_left_neg
  one_smul := Z2Ring.one_mul
  mul_smul := Z2Ring.mul_assoc
  smul_zero := by intro r; cases r <;> rfl
  smul_add := Z2Ring.left_distrib
  add_smul := by intro r s x; cases r <;> cases s <;> cases x <;> rfl

private def ZeroMod (R : CRing) : RMod R where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

private lemma ZMod_proj : IsProjective ZMod := by
  intro M N e he f
  rcases he (f.toFun (1 : Int)) with ⟨m, hm⟩
  refine ⟨{
    toFun := fun r => M.smul r m
    map_zero := mod_zero_smul M m
    map_add := fun r s => M.add_smul r s m
    map_smul := fun r s => M.mul_smul r s m
  }, ?_⟩
  intro r
  have he1 := e.map_smul (r : ZRing.carrier) m
  have hf1 := f.map_smul (r : ZRing.carrier) (1 : Int)
  change e.toFun (M.smul (r : ZRing.carrier) m) = f.toFun r
  rw [he1, hm, ← hf1]
  exact congrArg f.toFun (Int.mul_one (r : Int))

private lemma Z2Mod_proj : IsProjective Z2Mod := by
  intro M N e he f
  rcases he (f.toFun true) with ⟨m, hm⟩
  refine ⟨{
    toFun := fun b => M.smul b m
    map_zero := mod_zero_smul M m
    map_add := fun r s => M.add_smul r s m
    map_smul := fun r s => M.mul_smul r s m
  }, ?_⟩
  intro b
  have he1 := e.map_smul (b : Z2Ring.carrier) m
  have hf1 := f.map_smul (b : Z2Ring.carrier) (true : Bool)
  change e.toFun (M.smul (b : Z2Ring.carrier) m) = f.toFun b
  rw [he1, hm, ← hf1]
  cases (b : Bool) <;> rfl

private lemma ZeroMod_proj (R : CRing) : IsProjective (ZeroMod R) := by
  intro M N e _ f
  refine ⟨ModHom.zero (ZeroMod R) M, fun x => ?_⟩
  cases x
  change e.toFun M.zero = f.toFun ()
  rw [e.map_zero, ← f.map_zero]
  rfl

/-! ### Parity ring homomorphism `Int -> Bool` (constructive, zero `omega`) -/

private def natToZ2 : Nat → Bool
  | 0 => false
  | n + 1 => !(natToZ2 n)

private def intToZ2 : Int → Bool
  | Int.ofNat n => natToZ2 n
  | Int.negSucc n => !(natToZ2 n)

private lemma bool_xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private lemma bool_xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

private lemma natToZ2_add (m n : Nat) : natToZ2 (m + n) = xor (natToZ2 m) (natToZ2 n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    change natToZ2 m = xor (natToZ2 m) false
    cases natToZ2 m <;> rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change (!(natToZ2 (m + n))) = xor (natToZ2 m) (!(natToZ2 n))
    rw [ih, bool_xor_not_right]

private lemma natToZ2_sub_of_le {m n : Nat} (h : n ≤ m) :
    natToZ2 (m - n) = xor (natToZ2 m) (natToZ2 n) := by
  have h1 : m - n + n = m := Nat.sub_add_cancel h
  have h2 := congrArg natToZ2 h1
  rw [natToZ2_add] at h2
  cases hm : natToZ2 m <;> cases hn : natToZ2 n <;> cases hd : natToZ2 (m - n) <;>
    simp_all [xor]

private lemma natToZ2_mul (m n : Nat) : natToZ2 (m * n) = and (natToZ2 m) (natToZ2 n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    cases natToZ2 m <;> rfl
  | succ n ih =>
    rw [Nat.mul_succ, natToZ2_add, ih]
    change xor (and (natToZ2 m) (natToZ2 n)) (natToZ2 m) = and (natToZ2 m) (!(natToZ2 n))
    cases natToZ2 m <;> cases natToZ2 n <;> rfl

private lemma intToZ2_neg (a : Int) : intToZ2 (-a) = intToZ2 a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc n => rfl

private lemma intToZ2_subNatNat (m n : Nat) :
    intToZ2 (Int.subNatNat m n) = xor (natToZ2 m) (natToZ2 n) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hle : n ≤ m := Nat.le_of_sub_eq_zero h
    exact natToZ2_sub_of_le hle
  | succ k =>
    have hlt : m < n := Nat.lt_of_sub_eq_succ h
    have hle : m ≤ n := Nat.le_of_lt hlt
    have hk : n - m = k + 1 := h
    change (!(natToZ2 k)) = xor (natToZ2 m) (natToZ2 n)
    have hsub := natToZ2_sub_of_le hle
    rw [hk] at hsub
    change (!(natToZ2 k)) = xor (natToZ2 n) (natToZ2 m) at hsub
    rw [hsub]
    cases natToZ2 m <;> cases natToZ2 n <;> rfl

private lemma intToZ2_add (a b : Int) : intToZ2 (a + b) = xor (intToZ2 a) (intToZ2 b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natToZ2_add m n
    | negSucc n =>
      change intToZ2 (Int.subNatNat m (n + 1)) = xor (natToZ2 m) (!(natToZ2 n))
      rw [intToZ2_subNatNat]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change intToZ2 (Int.subNatNat n (m + 1)) = xor (!(natToZ2 m)) (natToZ2 n)
      rw [intToZ2_subNatNat]
      change xor (natToZ2 n) (!(natToZ2 m)) = xor (!(natToZ2 m)) (natToZ2 n)
      exact Z2Ring.add_comm _ _
    | negSucc n =>
      change (!(!(natToZ2 (m + n)))) = xor (!(natToZ2 m)) (!(natToZ2 n))
      rw [natToZ2_add]
      cases natToZ2 m <;> cases natToZ2 n <;> rfl

private lemma intToZ2_mul (a b : Int) : intToZ2 (a * b) = and (intToZ2 a) (intToZ2 b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natToZ2_mul m n
    | negSucc n =>
      change intToZ2 (-(Int.ofNat (m * (n + 1)))) = and (natToZ2 m) (!(natToZ2 n))
      rw [intToZ2_neg]
      exact natToZ2_mul m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      change intToZ2 (-(Int.ofNat ((m + 1) * n))) = and (!(natToZ2 m)) (natToZ2 n)
      rw [intToZ2_neg]
      exact natToZ2_mul (m + 1) n
    | negSucc n =>
      exact natToZ2_mul (m + 1) (n + 1)

private lemma nat_even_half : ∀ n : Nat, natToZ2 n = false → ∃ k : Nat, k + k = n
  | 0, _ => ⟨0, rfl⟩
  | 1, h => by cases h
  | m + 2, h => by
    have hm : natToZ2 m = false := by
      change (!(!(natToZ2 m))) = false at h
      cases h1 : natToZ2 m <;> simp_all
    rcases nat_even_half m hm with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [Nat.add_succ, Nat.succ_add, hk]

private lemma int_even_half (a : Int) (h : intToZ2 a = false) : ∃ k : Int, k + k = a := by
  cases a with
  | ofNat n =>
    rcases nat_even_half n h with ⟨k, hk⟩
    refine ⟨Int.ofNat k, ?_⟩
    change Int.ofNat (k + k) = Int.ofNat n
    rw [hk]
  | negSucc n =>
    have hn : natToZ2 (n + 1) = false := h
    rcases nat_even_half (n + 1) hn with ⟨k, hk⟩
    refine ⟨-(Int.ofNat k), ?_⟩
    rw [← Int.neg_add]
    change -(Int.ofNat (k + k)) = Int.negSucc n
    rw [hk]
    rfl

private lemma int_two_mul_eq_zero {a : Int} (h : a + a = 0) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      change Int.ofNat ((m + 1) + (m + 1)) = Int.ofNat 0 at h
      injection h with h1
      rw [Nat.add_succ] at h1
      cases h1
  | negSucc n =>
    change Int.negSucc (n + n + 1) = Int.ofNat 0 at h
    cases h

/-! ### Restriction functor `G : Mod_{Z/2Z} -> Mod_Z` and Base-change `F : Mod_Z -> Mod_{Z/2Z}` -/

private def ResFunctor : AddFunctor Z2Ring ZRing where
  obj c := {
    carrier := c.carrier
    zero := c.zero
    add := c.add
    neg := c.neg
    smul := fun r x => c.smul (intToZ2 r) x
    add_assoc := c.add_assoc
    zero_add := c.zero_add
    add_comm := c.add_comm
    add_left_neg := c.add_left_neg
    one_smul := c.one_smul
    mul_smul := fun (r s : Int) x => by change c.smul (intToZ2 (r * s)) x = _; rw [intToZ2_mul]; exact c.mul_smul (intToZ2 r) (intToZ2 s) x
    smul_zero := fun r => c.smul_zero (intToZ2 r)
    smul_add := fun r x y => c.smul_add (intToZ2 r) x y
    add_smul := fun (r s : Int) x => by change c.smul (intToZ2 (r + s)) x = _; rw [intToZ2_add]; exact c.add_smul (intToZ2 r) (intToZ2 s) x
  }
  map f := {
    toFun := f.toFun
    map_zero := f.map_zero
    map_add := f.map_add
    map_smul := fun r x => f.map_smul (intToZ2 r) x
  }
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_zero _ := rfl
  map_add _ _ _ := rfl

private lemma z2mod_add_self (c : RMod Z2Ring) (x : c.carrier) : c.add x x = c.zero := by
  have h1 : c.smul (Z2Ring.add Z2Ring.one Z2Ring.one) x =
      c.add (c.smul Z2Ring.one x) (c.smul Z2Ring.one x) := c.add_smul Z2Ring.one Z2Ring.one x
  rw [c.one_smul] at h1
  have h0 : Z2Ring.add Z2Ring.one Z2Ring.one = Z2Ring.zero := rfl
  rw [h0, mod_zero_smul] at h1
  exact h1.symm

private def Mod2Rel (M : RMod ZRing) (x y : M.carrier) : Prop :=
  ∃ z : M.carrier, M.add x (M.neg y) = M.add z z

private lemma mod2_mk_add_left (M : RMod ZRing) {x₁ x₂ : M.carrier} (y : M.carrier)
    (h : Mod2Rel M x₁ x₂) :
    Quot.mk (Mod2Rel M) (M.add x₁ y) = Quot.mk (Mod2Rel M) (M.add x₂ y) := by
  rcases h with ⟨z, hz⟩
  apply Quot.sound
  refine ⟨z, ?_⟩
  rw [mod_neg_add, M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x₂),
    M.add_assoc (M.neg x₂), mod_add_right_neg, mod_add_zero, hz]

private lemma mod2_mk_add_right (M : RMod ZRing) (x : M.carrier) {y₁ y₂ : M.carrier}
    (h : Mod2Rel M y₁ y₂) :
    Quot.mk (Mod2Rel M) (M.add x y₁) = Quot.mk (Mod2Rel M) (M.add x y₂) := by
  rw [M.add_comm x y₁, M.add_comm x y₂]
  exact mod2_mk_add_left M x h

private def mod2Add (M : RMod ZRing) :
    Quot (Mod2Rel M) → Quot (Mod2Rel M) → Quot (Mod2Rel M) :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (Mod2Rel M) (M.add x y))
      (fun _ _ h => mod2_mk_add_right M x h))
    (fun _ _ h => funext fun q => by
      induction q using Quot.ind with | _ y =>
      exact mod2_mk_add_left M y h)

private lemma mod2_mk_add_self (M : RMod ZRing) (x : M.carrier) :
    Quot.mk (Mod2Rel M) (M.add x x) = Quot.mk (Mod2Rel M) M.zero := by
  apply Quot.sound
  refine ⟨x, ?_⟩
  rw [mod_neg_zero, mod_add_zero]

private lemma mod2_mk_neg (M : RMod ZRing) (x : M.carrier) :
    Quot.mk (Mod2Rel M) (M.neg x) = Quot.mk (Mod2Rel M) x := by
  apply Quot.sound
  exact ⟨M.neg x, rfl⟩

private abbrev Mod2Obj (M : RMod ZRing) : RMod Z2Ring where
  carrier := Quot (Mod2Rel M)
  zero := Quot.mk (Mod2Rel M) M.zero
  add := mod2Add M
  neg := id
  smul (b : Bool) x := if b then x else Quot.mk (Mod2Rel M) M.zero
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    change Quot.mk (Mod2Rel M) (M.add (M.add x y) z) =
      Quot.mk (Mod2Rel M) (M.add x (M.add y z))
    rw [M.add_assoc]
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    change Quot.mk (Mod2Rel M) (M.add M.zero x) = Quot.mk (Mod2Rel M) x
    rw [M.zero_add]
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    change Quot.mk (Mod2Rel M) (M.add x y) = Quot.mk (Mod2Rel M) (M.add y x)
    rw [M.add_comm]
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    exact mod2_mk_add_self M x
  one_smul := fun _ => rfl
  mul_smul := fun r s x => by cases r <;> cases s <;> rfl
  smul_zero := fun r => by cases r <;> rfl
  smul_add := fun r a b => by
    cases r with
    | false =>
      change Quot.mk (Mod2Rel M) M.zero = Quot.mk (Mod2Rel M) (M.add M.zero M.zero)
      rw [M.zero_add]
    | true => rfl
  add_smul := fun r s a => by
    cases r with
    | false =>
      cases s with
      | false =>
        change Quot.mk (Mod2Rel M) M.zero = Quot.mk (Mod2Rel M) (M.add M.zero M.zero)
        rw [M.zero_add]
      | true =>
        induction a using Quot.ind with | _ x =>
        change Quot.mk (Mod2Rel M) x = Quot.mk (Mod2Rel M) (M.add M.zero x)
        rw [M.zero_add]
    | true =>
      cases s with
      | false =>
        induction a using Quot.ind with | _ x =>
        change Quot.mk (Mod2Rel M) x = Quot.mk (Mod2Rel M) (M.add x M.zero)
        rw [mod_add_zero]
      | true =>
        induction a using Quot.ind with | _ x =>
        exact (mod2_mk_add_self M x).symm

private abbrev Mod2Functor : AddFunctor ZRing Z2Ring where
  obj := Mod2Obj
  map {M N} f := {
    toFun := Quot.lift (fun x => Quot.mk (Mod2Rel N) (f.toFun x)) fun x y ⟨z, hz⟩ => by
      apply Quot.sound
      refine ⟨f.toFun z, ?_⟩
      rw [← modHom_map_neg, ← f.map_add, hz, f.map_add]
    map_zero := by
      change Quot.mk (Mod2Rel N) (f.toFun M.zero) = Quot.mk (Mod2Rel N) N.zero
      rw [f.map_zero]
    map_add := fun a b => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      change Quot.mk (Mod2Rel N) (f.toFun (M.add x y)) =
        Quot.mk (Mod2Rel N) (N.add (f.toFun x) (f.toFun y))
      rw [f.map_add]
    map_smul := fun r a => by
      cases r with
      | false =>
        change Quot.mk (Mod2Rel N) (f.toFun M.zero) = Quot.mk (Mod2Rel N) N.zero
        rw [f.map_zero]
      | true => rfl
  }
  map_id := fun a => by induction a using Quot.ind with | _ _ => rfl
  map_comp := fun _ _ a => by induction a using Quot.ind with | _ _ => rfl
  map_zero := fun a => by induction a using Quot.ind with | _ _ => rfl
  map_add := fun _ _ a => by induction a using Quot.ind with | _ _ => rfl

private lemma mod2_smul_nat (M : RMod ZRing) (n : Nat) (x : M.carrier) :
    Quot.mk (Mod2Rel M) (M.smul (Int.ofNat n) x) =
      (Mod2Obj M).smul (natToZ2 n) (Quot.mk (Mod2Rel M) x) := by
  induction n with
  | zero =>
    change Quot.mk (Mod2Rel M) (M.smul ZRing.zero x) = Quot.mk (Mod2Rel M) M.zero
    rw [mod_zero_smul]
  | succ k ih =>
    let rk : ZRing.carrier := Int.ofNat k
    change Quot.mk (Mod2Rel M) (M.smul (ZRing.add rk ZRing.one) x) = _
    rw [M.add_smul, M.one_smul]
    change mod2Add M (Quot.mk (Mod2Rel M) (M.smul (Int.ofNat k) x)) (Quot.mk (Mod2Rel M) x) = _
    rw [ih]
    change mod2Add M ((Mod2Obj M).smul (natToZ2 k) (Quot.mk (Mod2Rel M) x)) (Quot.mk (Mod2Rel M) x) =
      (Mod2Obj M).smul (!(natToZ2 k)) (Quot.mk (Mod2Rel M) x)
    cases h : natToZ2 k with
    | false =>
      change Quot.mk (Mod2Rel M) (M.add M.zero x) = Quot.mk (Mod2Rel M) x
      rw [M.zero_add]
    | true =>
      exact mod2_mk_add_self M x

private lemma mod2_smul_int (M : RMod ZRing) (r : Int) (x : M.carrier) :
    Quot.mk (Mod2Rel M) (M.smul r x) =
      (Mod2Obj M).smul (intToZ2 r) (Quot.mk (Mod2Rel M) x) := by
  cases r with
  | ofNat n => exact mod2_smul_nat M n x
  | negSucc n =>
    let r1 : ZRing.carrier := Int.negSucc n
    let r2 : ZRing.carrier := Int.ofNat (n + 1)
    have hneg : r1 = ZRing.neg r2 := rfl
    have h1 : M.add (M.smul r1 x) (M.smul r2 x) = M.zero := by
      rw [← M.add_smul, hneg, ZRing.add_left_neg, mod_zero_smul]
    have h2 : M.smul r1 x = M.neg (M.smul r2 x) := by
      rw [M.add_comm] at h1
      exact (mod_neg_eq_of_add_eq_zero M h1).symm
    change Quot.mk (Mod2Rel M) (M.smul r1 x) = _
    rw [h2, mod2_mk_neg]
    exact mod2_smul_nat M (n + 1) x

private def mod2Adj : AddAdjunction Mod2Functor ResFunctor where
  homEquiv d c := {
    toFun := fun f => {
      toFun := fun x => f.toFun (Quot.mk (Mod2Rel d) x)
      map_zero := f.map_zero
      map_add := fun x y => f.map_add (Quot.mk (Mod2Rel d) x) (Quot.mk (Mod2Rel d) y)
      map_smul := fun r x =>
        (congrArg f.toFun (mod2_smul_int d r x)).trans
          (f.map_smul (intToZ2 r) (Quot.mk (Mod2Rel d) x))
    }
    invFun := fun g => {
      toFun := Quot.lift g.toFun fun x y ⟨z, hz⟩ => by
        apply mod_sub_eq_zero (ResFunctor.obj c)
        rw [← modHom_map_neg g y, ← g.map_add, hz, g.map_add]
        exact z2mod_add_self c (g.toFun z)
      map_zero := g.map_zero
      map_add := fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        exact g.map_add x y
      map_smul := fun (r : Bool) a => by
        cases r with
        | false =>
          change g.toFun d.zero = c.smul Z2Ring.zero _
          rw [g.map_zero]
          exact (mod_zero_smul c _).symm
        | true =>
          exact (c.one_smul _).symm
    }
    left_inv := fun f => modHom_ext fun q => by induction q using Quot.ind with | _ _ => rfl
    right_inv := fun _ => modHom_ext fun _ => rfl
  }
  homEquiv_zero := fun _ _ _ => rfl
  homEquiv_add := fun _ _ _ _ _ => rfl
  natural_left := by intro _ _ _ _ _ _; rfl
  natural_right := by intro _ _ _ _ _ _; rfl

/-! ### Part 2: Vanishing of `Ext^1` for projective modules, and concrete counterexample -/

private def KerMod {R : CRing} {A B : RMod R} (e : ModHom A B) : RMod R where
  carrier := { a : A.carrier // e.toFun a = B.zero }
  zero := ⟨A.zero, e.map_zero⟩
  add x y := ⟨A.add x.val y.val, by rw [e.map_add, x.property, y.property, B.zero_add]⟩
  neg x := ⟨A.neg x.val, by rw [modHom_map_neg, x.property, mod_neg_zero]⟩
  smul r x := ⟨A.smul r x.val, by rw [e.map_smul, x.property, B.smul_zero]⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (A.zero_add x.val)
  add_comm x y := Subtype.ext (A.add_comm x.val y.val)
  add_left_neg x := Subtype.ext (A.add_left_neg x.val)
  one_smul x := Subtype.ext (A.one_smul x.val)
  mul_smul r s x := Subtype.ext (A.mul_smul r s x.val)
  smul_zero r := Subtype.ext (A.smul_zero r)
  smul_add r x y := Subtype.ext (A.smul_add r x.val y.val)
  add_smul r s x := Subtype.ext (A.add_smul r s x.val)

private lemma ext1_subsingleton_of_proj {R : CRing} {M N : RMod R}
    (hM : IsProjective M) (P : ProjRes M) (x y : Ext P N 1) : x = y := by
  rcases hM (P.obj 0) M P.aug P.aug_surj (ModHom.id M) with ⟨s, hs⟩
  let K := KerMod P.aug
  let projK : ModHom (P.obj 0) K := {
    toFun := fun a => ⟨(P.obj 0).add a ((P.obj 0).neg (s.toFun (P.aug.toFun a))), by
      rw [P.aug.map_add, modHom_map_neg, hs (P.aug.toFun a)]; dsimp only [ModHom.id]; exact mod_add_right_neg M (P.aug.toFun a)⟩
    map_zero := Subtype.ext (by
      change (P.obj 0).add (P.obj 0).zero ((P.obj 0).neg (s.toFun (P.aug.toFun (P.obj 0).zero))) =
        (P.obj 0).zero
      rw [P.aug.map_zero, s.map_zero, mod_neg_zero, (P.obj 0).zero_add])
    map_add := fun a b => Subtype.ext (by
      change (P.obj 0).add ((P.obj 0).add a b)
          ((P.obj 0).neg (s.toFun (P.aug.toFun ((P.obj 0).add a b)))) =
        (P.obj 0).add ((P.obj 0).add a ((P.obj 0).neg (s.toFun (P.aug.toFun a))))
          ((P.obj 0).add b ((P.obj 0).neg (s.toFun (P.aug.toFun b))))
      rw [P.aug.map_add, s.map_add, mod_neg_add]
      rw [(P.obj 0).add_assoc, ← (P.obj 0).add_assoc b,
        (P.obj 0).add_comm b ((P.obj 0).neg (s.toFun (P.aug.toFun a))),
        (P.obj 0).add_assoc ((P.obj 0).neg (s.toFun (P.aug.toFun a))), ← (P.obj 0).add_assoc])
    map_smul := fun r a => Subtype.ext (by
      change (P.obj 0).add ((P.obj 0).smul r a)
          ((P.obj 0).neg (s.toFun (P.aug.toFun ((P.obj 0).smul r a)))) =
        (P.obj 0).smul r ((P.obj 0).add a ((P.obj 0).neg (s.toFun (P.aug.toFun a))))
      rw [P.aug.map_smul, s.map_smul, mod_neg_smul, (P.obj 0).smul_add])
  }
  have hKproj : IsProjective K := by
    intro A B e he u
    rcases P.proj 0 A B e he (ModHom.comp u projK) with ⟨v, hv⟩
    let inclK : ModHom K (P.obj 0) := {
      toFun := fun k => k.val
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    refine ⟨ModHom.comp v inclK, fun k => ?_⟩
    change e.toFun (v.toFun k.val) = u.toFun k
    rw [hv k.val]
    change u.toFun (projK.toFun k.val) = u.toFun k
    congr 1
    apply Subtype.ext
    change (P.obj 0).add k.val ((P.obj 0).neg (s.toFun (P.aug.toFun k.val))) = k.val
    rw [k.property, s.map_zero, mod_neg_zero, mod_add_zero]
  let d0K : ModHom (P.obj 1) K := {
    toFun := fun z => ⟨(P.d 0).toFun z, P.exact_zero.1 z⟩
    map_zero := Subtype.ext (P.d 0).map_zero
    map_add := fun a b => Subtype.ext ((P.d 0).map_add a b)
    map_smul := fun r a => Subtype.ext ((P.d 0).map_smul r a)
  }
  have hd0K : IsSurj d0K := by
    intro k
    rcases P.exact_zero.2 k.val k.property with ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩
  rcases hKproj (P.obj 1) K d0K hd0K (ModHom.id K) with ⟨t, ht⟩
  let z0 : Cocycle P N 1 := ⟨ModHom.zero (P.obj 1) N, fun _ => rfl⟩
  have all_eq_zero : ∀ q : Ext P N 1, q = Quot.mk (Cohomologous P N 1) z0 := by
    intro q
    induction q using Quot.ind with
    | _ f =>
    apply Quot.sound
    refine ⟨ModHom.comp f.val (ModHom.comp t projK), fun z => ?_⟩
    change f.val.toFun z = N.add N.zero (f.val.toFun (t.toFun (projK.toFun ((P.d 0).toFun z))))
    rw [N.zero_add]
    have hk : projK.toFun ((P.d 0).toFun z) = d0K.toFun z := by
      apply Subtype.ext
      change (P.obj 0).add ((P.d 0).toFun z)
          ((P.obj 0).neg (s.toFun (P.aug.toFun ((P.d 0).toFun z)))) = (P.d 0).toFun z
      rw [P.exact_zero.1 z, s.map_zero, mod_neg_zero, mod_add_zero]
    rw [hk]
    have hdiff : (P.d 0).toFun ((P.obj 1).add (t.toFun (d0K.toFun z)) ((P.obj 1).neg z)) =
        (P.obj 0).zero := by
      rw [(P.d 0).map_add, modHom_map_neg]
      have htz : (P.d 0).toFun (t.toFun (d0K.toFun z)) = (P.d 0).toFun z :=
        congrArg Subtype.val (ht (d0K.toFun z))
      rw [htz, mod_add_right_neg]
    rcases (P.exact_succ 0).2 _ hdiff with ⟨w, hw⟩
    have hf0 : f.val.toFun ((P.obj 1).add (t.toFun (d0K.toFun z)) ((P.obj 1).neg z)) = N.zero := by
      rw [← hw]
      exact f.property w
    rw [f.val.map_add, modHom_map_neg] at hf0
    exact (mod_sub_eq_zero N hf0).symm
  rw [all_eq_zero x, all_eq_zero y]

private def dZ2 : RMod ZRing := ResFunctor.obj Z2Mod

private lemma FdZ2_proj : IsProjective (Mod2Functor.obj dZ2) := by
  let toZ2 : ModHom (Mod2Functor.obj dZ2) Z2Mod := {
    toFun := Quot.lift id fun x y ⟨z, hz⟩ => by
      change xor x y = xor z z at hz
      cases x <;> cases y <;> cases z <;> first | rfl | cases hz
    map_zero := rfl
    map_add := fun a b => by
      induction a using Quot.ind with | _ _ =>
      induction b using Quot.ind with | _ _ =>
      rfl
    map_smul := fun (r : Bool) a => by
      induction a using Quot.ind with | _ b =>
      cases r <;> cases b <;> rfl
  }
  let ofZ2 : ModHom Z2Mod (Mod2Functor.obj dZ2) := {
    toFun := fun b => Quot.mk (Mod2Rel dZ2) b
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_smul := fun r b => by cases r <;> cases b <;> rfl
  }
  intro M N e he f
  rcases Z2Mod_proj M N e he (ModHom.comp f ofZ2) with ⟨g, hg⟩
  refine ⟨ModHom.comp g toZ2, fun q => ?_⟩
  induction q using Quot.ind with | _ b =>
  exact hg b

private def resFdZ2 : ProjRes (Mod2Functor.obj dZ2) where
  obj
    | 0 => Mod2Functor.obj dZ2
    | _ + 1 => ZeroMod Z2Ring
  proj
    | 0 => FdZ2_proj
    | _ + 1 => ZeroMod_proj Z2Ring
  aug := ModHom.id (Mod2Functor.obj dZ2)
  aug_surj := fun y => ⟨y, rfl⟩
  d _ := ModHom.zero _ _
  exact_zero := ⟨fun _ => rfl, fun b hb => ⟨(), hb.symm⟩⟩
  exact_succ _ := ⟨fun _ => rfl, fun b _ => by cases b; exact ⟨(), rfl⟩⟩

private def mulTwoHom : ModHom ZMod ZMod where
  toFun (a : Int) := a + a
  map_zero := rfl
  map_add (x y : Int) := by
    change (x + y) + (x + y) = (x + x) + (y + y)
    rw [Int.add_assoc, ← Int.add_assoc y x y, Int.add_comm y x, Int.add_assoc x y y,
      ← Int.add_assoc]
  map_smul (r x : Int) := (Int.mul_add r x x).symm

private def augZ2 : ModHom ZMod dZ2 where
  toFun := intToZ2
  map_zero := rfl
  map_add := intToZ2_add
  map_smul := intToZ2_mul

private lemma augZ2_surj : IsSurj augZ2 := fun b => by
  cases b with
  | false => exact ⟨(0 : Int), rfl⟩
  | true => exact ⟨(1 : Int), rfl⟩

private lemma mulTwo_aug_zero (a : Int) : intToZ2 (a + a) = false := by
  rw [intToZ2_add]
  cases intToZ2 a <;> rfl

private def resZ2Obj : Nat → RMod ZRing
  | 0 => ZMod
  | 1 => ZMod
  | _ + 2 => ZeroMod ZRing

private def resZ2D : (n : Nat) → ModHom (resZ2Obj (n + 1)) (resZ2Obj n)
  | 0 => mulTwoHom
  | _ + 1 => ModHom.zero _ _

private def resZ2 : ProjRes dZ2 where
  obj := resZ2Obj
  proj
    | 0 => ZMod_proj
    | 1 => ZMod_proj
    | _ + 2 => ZeroMod_proj ZRing
  aug := augZ2
  aug_surj := augZ2_surj
  d := resZ2D
  exact_zero := ⟨fun (a : Int) => mulTwo_aug_zero a, fun (b : Int) hb => int_even_half b hb⟩
  exact_succ
    | 0 => ⟨fun _ => rfl, fun (a : Int) ha => ⟨(), (int_two_mul_eq_zero ha).symm⟩⟩
    | _ + 1 => ⟨fun _ => rfl, fun a _ => by cases a; exact ⟨(), rfl⟩⟩

private lemma ext1_nontriv_any_res (P : ProjRes dZ2) :
    ∃ x y : Ext P dZ2 1, x ≠ y := by
  rcases ZMod_proj (P.obj 0) dZ2 P.aug P.aug_surj augZ2 with ⟨φ₀, hφ₀⟩
  let d0PK : ModHom (P.obj 1) (KerMod P.aug) := {
    toFun := fun z => ⟨(P.d 0).toFun z, P.exact_zero.1 z⟩
    map_zero := Subtype.ext (P.d 0).map_zero
    map_add := fun a b => Subtype.ext ((P.d 0).map_add a b)
    map_smul := fun r a => Subtype.ext ((P.d 0).map_smul r a)
  }
  have hd0PK : IsSurj d0PK := fun k => by
    rcases P.exact_zero.2 k.val k.property with ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩
  let rawPhi0d : ModHom ZMod (P.obj 0) := ModHom.comp φ₀ mulTwoHom
  let φ0d : ModHom ZMod (KerMod P.aug) := {
    toFun := fun a => ⟨rawPhi0d.toFun a, by
      change P.aug.toFun (φ₀.toFun (mulTwoHom.toFun a)) = dZ2.zero
      rw [hφ₀ (mulTwoHom.toFun a)]
      exact mulTwo_aug_zero a⟩
    map_zero := Subtype.ext rawPhi0d.map_zero
    map_add := fun a b => Subtype.ext (rawPhi0d.map_add a b)
    map_smul := fun r a => Subtype.ext (rawPhi0d.map_smul r a)
  }
  rcases ZMod_proj (P.obj 1) (KerMod P.aug) d0PK hd0PK φ0d with ⟨φ₁, hφ₁⟩
  have hφ₁_val : ∀ a : Int, (P.d 0).toFun (φ₁.toFun a) = φ₀.toFun (a + a) :=
    fun a => congrArg Subtype.val (hφ₁ a)
  rcases P.proj 0 ZMod dZ2 augZ2 augZ2_surj P.aug with ⟨ψ₀, hψ₀⟩
  let mulTwoK : ModHom ZMod (KerMod augZ2) := {
    toFun := fun a => ⟨mulTwoHom.toFun a, mulTwo_aug_zero a⟩
    map_zero := Subtype.ext mulTwoHom.map_zero
    map_add := fun a b => Subtype.ext (mulTwoHom.map_add a b)
    map_smul := fun r a => Subtype.ext (mulTwoHom.map_smul r a)
  }
  have hmulTwoK : IsSurj mulTwoK := fun k => by
    rcases int_even_half k.val k.property with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  let rawPsi0d : ModHom (P.obj 1) ZMod := ModHom.comp ψ₀ (P.d 0)
  let ψ0d : ModHom (P.obj 1) (KerMod augZ2) := {
    toFun := fun z => ⟨rawPsi0d.toFun z, by
      change augZ2.toFun (ψ₀.toFun ((P.d 0).toFun z)) = dZ2.zero
      rw [hψ₀ ((P.d 0).toFun z), P.exact_zero.1 z]⟩
    map_zero := Subtype.ext rawPsi0d.map_zero
    map_add := fun a b => Subtype.ext (rawPsi0d.map_add a b)
    map_smul := fun r a => Subtype.ext (rawPsi0d.map_smul r a)
  }
  rcases P.proj 1 ZMod (KerMod augZ2) mulTwoK hmulTwoK ψ0d with ⟨ψ₁, hψ₁⟩
  have hψ₁_val : ∀ z, Int.add (ψ₁.toFun z) (ψ₁.toFun z) = ψ₀.toFun ((P.d 0).toFun z) :=
    fun z => congrArg Subtype.val (hψ₁ z)
  let rawDiff0 : ModHom ZMod ZMod := modHom_sub (ModHom.comp ψ₀ φ₀) (ModHom.id ZMod)
  let diff0 : ModHom ZMod (KerMod augZ2) := {
    toFun := fun a => ⟨rawDiff0.toFun a, by
      have ha1 : augZ2.toFun (ψ₀.toFun (φ₀.toFun a)) = augZ2.toFun a :=
        (hψ₀ (φ₀.toFun a)).trans (hφ₀ a)
      let aI : Int := a
      let bI : Int := ψ₀.toFun (φ₀.toFun a)
      change intToZ2 (bI + -aI) = false
      rw [intToZ2_add, intToZ2_neg]
      change xor (augZ2.toFun (ψ₀.toFun (φ₀.toFun a))) (augZ2.toFun a) = false
      rw [ha1]
      cases augZ2.toFun a <;> rfl⟩
    map_zero := Subtype.ext rawDiff0.map_zero
    map_add := fun a b => Subtype.ext (rawDiff0.map_add a b)
    map_smul := fun r a => Subtype.ext (rawDiff0.map_smul r a)
  }
  rcases ZMod_proj ZMod (KerMod augZ2) mulTwoK hmulTwoK diff0 with ⟨s₀, hs₀⟩
  have hs₀_val : ∀ a : Int, Int.add (s₀.toFun a) (s₀.toFun a) = Int.add (ψ₀.toFun (φ₀.toFun a)) (-a) :=
    fun a => congrArg Subtype.val (hs₀ a)
  have hhtpy : ∀ a : Int, ψ₁.toFun (φ₁.toFun a) = Int.add a (s₀.toFun (a + a)) := by
    intro a
    let u : Int := ψ₁.toFun (φ₁.toFun a)
    let v : Int := s₀.toFun (a + a)
    let w : Int := ψ₀.toFun (φ₀.toFun (a + a))
    show u = a + v
    apply mod_sub_eq_zero ZMod
    apply int_two_mul_eq_zero
    change (u + -(a + v)) + (u + -(a + v)) = 0
    have int_dbl : ∀ x y : Int, (x + y) + (x + y) = (x + x) + (y + y) := fun x y => by
      rw [Int.add_assoc, ← Int.add_assoc y x y, Int.add_comm y x, Int.add_assoc x y y,
        ← Int.add_assoc]
    have int_na : ∀ x y : Int, -(x + y) = -x + -y := fun x y => Int.neg_add
    have h1 : (u + -(a + v)) + (u + -(a + v)) = (u + u) + (-(a + a) + -(v + v)) := by
      rw [int_dbl u (-(a + v)), int_na a v, int_dbl (-a) (-v), ← int_na a a, ← int_na v v]
    have huu : u + u = w := (hψ₁_val (φ₁.toFun a)).trans (congrArg ψ₀.toFun (hφ₁_val a))
    have hvv : v + v = w + -(a + a) := hs₀_val (a + a)
    rw [h1, huu, hvv, int_na w (-(a + a)), Int.neg_neg]
    rw [Int.add_comm (-(a + a)), Int.add_assoc (-w),
      Int.add_comm (a + a) (-(a + a)), Int.add_left_neg, Int.add_zero, Int.add_right_neg]
  let oneZ : ZMod.carrier := (1 : Int)
  let evalP : Ext P dZ2 1 → Bool :=
    Quot.lift (fun f => f.val.toFun (φ₁.toFun oneZ)) fun f g ⟨h, hh⟩ => by
      have h1 : f.val.toFun (φ₁.toFun oneZ) =
          dZ2.add (g.val.toFun (φ₁.toFun oneZ)) (h.toFun ((P.d 0).toFun (φ₁.toFun oneZ))) :=
        hh (φ₁.toFun oneZ)
      have h2 : (P.d 0).toFun (φ₁.toFun oneZ) = (P.obj 0).add (φ₀.toFun oneZ) (φ₀.toFun oneZ) :=
        (hφ₁_val 1).trans (φ₀.map_add oneZ oneZ)
      rw [h1, h2, h.map_add]
      change xor (g.val.toFun (φ₁.toFun oneZ)) (xor (h.toFun (φ₀.toFun oneZ)) (h.toFun (φ₀.toFun oneZ))) =
        g.val.toFun (φ₁.toFun oneZ)
      cases g.val.toFun (φ₁.toFun oneZ) <;> cases h.toFun (φ₀.toFun oneZ) <;> rfl
  let z0 : Cocycle P dZ2 1 := ⟨ModHom.zero (P.obj 1) dZ2, fun _ => rfl⟩
  let z1 : Cocycle P dZ2 1 := ⟨ModHom.comp augZ2 ψ₁, fun w => by
    change intToZ2 (ψ₁.toFun ((P.d 1).toFun w)) = false
    have h0 : Int.add (ψ₁.toFun ((P.d 1).toFun w)) (ψ₁.toFun ((P.d 1).toFun w)) = 0 := by
      rw [hψ₁_val, (P.exact_succ 0).1 w, ψ₀.map_zero]
      rfl
    rw [int_two_mul_eq_zero h0]
    rfl⟩
  refine ⟨Quot.mk _ z0, Quot.mk _ z1, ?_⟩
  intro heq
  have hval := congrArg evalP heq
  dsimp only [evalP, z0, z1, ModHom.zero, ModHom.comp, augZ2] at hval
  change false = intToZ2 (ψ₁.toFun (φ₁.toFun (1 : Int))) at hval
  let s1 : Int := s₀.toFun oneZ
  have hs2 : s₀.toFun ((1 : Int) + (1 : Int)) = s1 + s1 := s₀.map_add oneZ oneZ
  have ht1 : ψ₁.toFun (φ₁.toFun (1 : Int)) = (1 : Int) + (s1 + s1) :=
    (hhtpy 1).trans (congrArg (Int.add 1) hs2)
  rw [ht1, intToZ2_add, intToZ2_add] at hval
  change false = xor true (xor (intToZ2 s1) (intToZ2 s1)) at hval
  cases hb : intToZ2 s1 <;> rw [hb] at hval <;> cases hval

private lemma part2 :
    ∃ (R S : CRing) (F : AddFunctor R S) (G : AddFunctor S R),
      Nonempty (AddAdjunction F G) ∧
      ∃ (d : RMod R) (c : RMod S),
        Nonempty (ProjRes (F.obj d)) ∧ Nonempty (ProjRes d) ∧
        ∀ (P_Fd : ProjRes (F.obj d)) (P_d : ProjRes d),
          (Ext P_Fd c 1 ≃ Ext P_d (G.obj c) 1) → False := by
  refine ⟨ZRing, Z2Ring, Mod2Functor, ResFunctor, ⟨mod2Adj⟩, dZ2, Z2Mod,
    ⟨resFdZ2⟩, ⟨resZ2⟩, ?_⟩
  intro P_Fd P_d e
  rcases ext1_nontriv_any_res P_d with ⟨x, y, hxy⟩
  have hsub : e.symm x = e.symm y := ext1_subsingleton_of_proj FdZ2_proj P_Fd (e.symm x) (e.symm y)
  have hxy' : x = y := by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, hsub]
  exact hxy hxy'

/-! ### Part 3: Concrete non-trivial exact adjunction (`M ↦ M ⊕ M`) -/

private def DoubleObj (M : RMod ZRing) : RMod ZRing where
  carrier := M.carrier × M.carrier
  zero := (M.zero, M.zero)
  add x y := (M.add x.1 y.1, M.add x.2 y.2)
  neg x := (M.neg x.1, M.neg x.2)
  smul r x := (M.smul r x.1, M.smul r x.2)
  add_assoc x y z := Prod.ext (M.add_assoc x.1 y.1 z.1) (M.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (M.zero_add x.1) (M.zero_add x.2)
  add_comm x y := Prod.ext (M.add_comm x.1 y.1) (M.add_comm x.2 y.2)
  add_left_neg x := Prod.ext (M.add_left_neg x.1) (M.add_left_neg x.2)
  one_smul x := Prod.ext (M.one_smul x.1) (M.one_smul x.2)
  mul_smul r s x := Prod.ext (M.mul_smul r s x.1) (M.mul_smul r s x.2)
  smul_zero r := Prod.ext (M.smul_zero r) (M.smul_zero r)
  smul_add r x y := Prod.ext (M.smul_add r x.1 y.1) (M.smul_add r x.2 y.2)
  add_smul r s x := Prod.ext (M.add_smul r s x.1) (M.add_smul r s x.2)

private def DoubleFunctor : AddFunctor ZRing ZRing where
  obj := DoubleObj
  map f := {
    toFun := fun p => (f.toFun p.1, f.toFun p.2)
    map_zero := Prod.ext f.map_zero f.map_zero
    map_add := fun x y => Prod.ext (f.map_add x.1 y.1) (f.map_add x.2 y.2)
    map_smul := fun r x => Prod.ext (f.map_smul r x.1) (f.map_smul r x.2)
  }
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_zero _ := rfl
  map_add _ _ _ := rfl

private def doubleAdj : AddAdjunction DoubleFunctor DoubleFunctor where
  homEquiv d c := {
    toFun := fun f => {
      toFun := fun x => (f.toFun (x, d.zero), f.toFun (d.zero, x))
      map_zero := Prod.ext f.map_zero f.map_zero
      map_add := fun x y => Prod.ext
        (by
          have h : ((d.add x y, d.zero) : (DoubleFunctor.obj d).carrier) =
              (DoubleFunctor.obj d).add (x, d.zero) (y, d.zero) :=
            Prod.ext rfl (d.zero_add d.zero).symm
          exact (congrArg f.toFun h).trans (f.map_add (x, d.zero) (y, d.zero)))
        (by
          have h : ((d.zero, d.add x y) : (DoubleFunctor.obj d).carrier) =
              (DoubleFunctor.obj d).add (d.zero, x) (d.zero, y) :=
            Prod.ext (d.zero_add d.zero).symm rfl
          exact (congrArg f.toFun h).trans (f.map_add (d.zero, x) (d.zero, y)))
      map_smul := fun r x => Prod.ext
        (by
          have h : ((d.smul r x, d.zero) : (DoubleFunctor.obj d).carrier) =
              (DoubleFunctor.obj d).smul r (x, d.zero) :=
            Prod.ext rfl (d.smul_zero r).symm
          exact (congrArg f.toFun h).trans (f.map_smul r (x, d.zero)))
        (by
          have h : ((d.zero, d.smul r x) : (DoubleFunctor.obj d).carrier) =
              (DoubleFunctor.obj d).smul r (d.zero, x) :=
            Prod.ext (d.smul_zero r).symm rfl
          exact (congrArg f.toFun h).trans (f.map_smul r (d.zero, x)))
    }
    invFun := fun g => {
      toFun := fun p => c.add (g.toFun p.1).1 (g.toFun p.2).2
      map_zero := by
        change c.add (g.toFun d.zero).1 (g.toFun d.zero).2 = c.zero
        rw [g.map_zero]
        exact c.zero_add c.zero
      map_add := fun x y => by
        change c.add (g.toFun (d.add x.1 y.1)).1 (g.toFun (d.add x.2 y.2)).2 =
          c.add (c.add (g.toFun x.1).1 (g.toFun x.2).2)
            (c.add (g.toFun y.1).1 (g.toFun y.2).2)
        rw [g.map_add, g.map_add]
        change c.add (c.add (g.toFun x.1).1 (g.toFun y.1).1)
            (c.add (g.toFun x.2).2 (g.toFun y.2).2) = _
        rw [c.add_assoc, ← c.add_assoc (g.toFun y.1).1,
          c.add_comm (g.toFun y.1).1 (g.toFun x.2).2,
          c.add_assoc (g.toFun x.2).2, ← c.add_assoc]
      map_smul := fun r x => by
        change c.add (g.toFun (d.smul r x.1)).1 (g.toFun (d.smul r x.2)).2 =
          c.smul r (c.add (g.toFun x.1).1 (g.toFun x.2).2)
        rw [g.map_smul, g.map_smul, c.smul_add]
        rfl
    }
    left_inv := fun f => modHom_ext fun p =>
      (f.map_add (p.1, d.zero) (d.zero, p.2)).symm.trans
        (congrArg f.toFun (Prod.ext (mod_add_zero d p.1) (d.zero_add p.2)))
    right_inv := fun g => modHom_ext fun x => Prod.ext (by
        change c.add (g.toFun x).1 (g.toFun d.zero).2 = (g.toFun x).1
        rw [g.map_zero]
        exact mod_add_zero c (g.toFun x).1)
      (by
        change c.add (g.toFun d.zero).1 (g.toFun x).2 = (g.toFun x).2
        rw [g.map_zero]
        exact c.zero_add (g.toFun x).2)
  }
  homEquiv_zero := fun _ _ _ => rfl
  homEquiv_add := fun _ _ _ _ _ => rfl
  natural_left := fun c u f x => Prod.ext
    (congrArg f.toFun (Prod.ext rfl u.map_zero))
    (congrArg f.toFun (Prod.ext u.map_zero rfl))
  natural_right := by intro _ _ _ _ _ _; rfl

private lemma double_preservesExact : PreservesExact DoubleFunctor := by
  intro A B C f g hex
  refine ⟨fun a => Prod.ext (hex.1 a.1) (hex.1 a.2), fun b hb => ?_⟩
  rcases hex.2 b.1 (congrArg Prod.fst hb) with ⟨a1, ha1⟩
  rcases hex.2 b.2 (congrArg Prod.snd hb) with ⟨a2, ha2⟩
  exact ⟨(a1, a2), Prod.ext ha1 ha2⟩

private lemma double_preservesSurj : PreservesSurj DoubleFunctor := by
  intro M N e he y
  rcases he y.1 with ⟨x1, hx1⟩
  rcases he y.2 with ⟨x2, hx2⟩
  exact ⟨(x1, x2), Prod.ext hx1 hx2⟩

private lemma part3 :
    ∃ (R S : CRing) (F : AddFunctor R S) (G : AddFunctor S R),
      Nonempty (AddAdjunction F G) ∧
      PreservesExact F ∧ PreservesSurj F ∧ PreservesSurj G ∧
      ∃ (d : RMod R) (c : RMod S) (P : ProjRes d)
        (x y : Ext P (G.obj c) 1), x ≠ y := by
  refine ⟨ZRing, ZRing, DoubleFunctor, DoubleFunctor, ⟨doubleAdj⟩,
    double_preservesExact, double_preservesSurj, double_preservesSurj,
    dZ2, dZ2, resZ2, ?_⟩
  let z0 : Cocycle resZ2 (DoubleFunctor.obj dZ2) 1 :=
    ⟨ModHom.zero (resZ2.obj 1) (DoubleFunctor.obj dZ2), fun _ => rfl⟩
  let doubleInl : ModHom dZ2 (DoubleFunctor.obj dZ2) := {
    toFun := fun b => (b, false)
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_smul := fun r _ => Prod.ext rfl (dZ2.smul_zero r).symm
  }
  let z1 : Cocycle resZ2 (DoubleFunctor.obj dZ2) 1 :=
    ⟨ModHom.comp doubleInl augZ2, fun _ => rfl⟩
  let oneR1 : (resZ2.obj 1).carrier := (1 : Int)
  let oneR0 : (resZ2.obj 0).carrier := (1 : Int)
  let evalD : Ext resZ2 (DoubleFunctor.obj dZ2) 1 → Bool :=
    Quot.lift (fun f => (f.val.toFun oneR1).1) fun f g ⟨h, hh⟩ => by
      have h1 := congrArg Prod.fst (hh oneR1)
      have h2 : (resZ2.d 0).toFun oneR1 = (resZ2.obj 0).add oneR0 oneR0 := rfl
      rw [h2, h.map_add] at h1
      change (f.val.toFun oneR1).1 =
        xor (g.val.toFun oneR1).1 (xor (h.toFun oneR0).1 (h.toFun oneR0).1) at h1
      rw [h1]
      cases (g.val.toFun oneR1).1 <;> cases (h.toFun oneR0).1 <;> rfl
  refine ⟨Quot.mk _ z0, Quot.mk _ z1, ?_⟩
  intro heq
  have hval := congrArg evalD heq
  change false = true at hval
  cases hval

end OMA.P_mo_498383

theorem OMA.solution : type_of% @OMA.S_mo_498383.main :=
  ⟨OMA.P_mo_498383.part1, OMA.P_mo_498383.part2, OMA.P_mo_498383.part3⟩
