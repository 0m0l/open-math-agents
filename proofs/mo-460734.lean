import OMAStatements.S_mo_460734

open OMA.S_mo_460734

namespace Mo460734Proof

private def RModHom.id {R : CommRing} (M : RMod R) : RModHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def RModHom.comp {R : CommRing} {L M N : RMod R} (g : RModHom M N) (f : RModHom L M) :
    RModHom L N where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

/-! ### Part 1: Universal property criterion -/

private theorem tensorMap_comp {R : CommRing} {A B C A' B' C' : RMod R}
    (f2 : RModHom B C) (f1 : RModHom A B) (g2 : RModHom B' C') (g1 : RModHom A' B')
    (t : (modTensor A A').carrier) :
    (tensorMap f2 g2).toFun ((tensorMap f1 g1).toFun t) =
      (tensorMap (RModHom.comp f2 f1) (RModHom.comp g2 g1)).toFun t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel C C'))
  induction l with
  | nil => rfl
  | cons p rest ih =>
    exact congrArg₂ List.cons rfl ih

private theorem tensorMap_id {R : CommRing} {A B : RMod R} (t : (modTensor A B).carrier) :
    (tensorMap (RModHom.id A) (RModHom.id B)).toFun t = t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel A B))
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases p
    exact congrArg₂ List.cons rfl ih

private theorem tensorMap_congr {R : CommRing} {A B A' B' : RMod R}
    {f1 f2 : RModHom A B} {g1 g2 : RModHom A' B'}
    (hf : ∀ x, f1.toFun x = f2.toFun x) (hg : ∀ y, g1.toFun y = g2.toFun y)
    (t : (modTensor A A').carrier) :
    (tensorMap f1 g1).toFun t = (tensorMap f2 g2).toFun t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel B B'))
  induction l with
  | nil => rfl
  | cons p rest ih =>
    exact congrArg₂ List.cons (congrArg₂ Prod.mk (hf p.1) (hg p.2)) ih

private theorem part1_universal (R : CommRing) (S : CoalgInvSys R) (L : LimCoalgStruct S)
    (hinj : ∀ a b t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2)
    (D : GradedCoalg R) (cone : CoalgCone S D) :
    ∃ u : GradedCoalgHom D L.toGradedCoalg,
      (∀ i d x, ((u.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) ∧
      (∀ v : GradedCoalgHom D L.toGradedCoalg,
        (∀ i d x, ((v.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) →
        ∀ d x, (v.degMap d).toFun x = (u.degMap d).toFun x) := by
  let uDeg : (d : Nat) → RModHom (D.deg d) (invLimMod S d) := fun d => {
    toFun := fun x => ⟨fun i => ((cone.leg i).degMap d).toFun x, fun i => cone.compat i d x⟩
    map_add := fun x y => Subtype.ext (funext fun i => ((cone.leg i).degMap d).map_add x y)
    map_smul := fun r x => Subtype.ext (funext fun i => ((cone.leg i).degMap d).map_smul r x)
  }
  let u : GradedCoalgHom D L.toGradedCoalg := {
    degMap := uDeg
    map_comul := fun a b x => by
      apply hinj a b
      apply Subtype.ext
      funext i
      change (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
          ((tensorMap (uDeg a) (uDeg b)).toFun ((D.comul a b).toFun x)) =
        (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
          ((L.comul a b).toFun ((uDeg (a + b)).toFun x))
      rw [tensorMap_comp, L.compat_comul i a b]
      have hleg : (tensorMap (RModHom.comp (invLimProj S a i) (uDeg a))
          (RModHom.comp (invLimProj S b i) (uDeg b))).toFun ((D.comul a b).toFun x) =
          (tensorMap ((cone.leg i).degMap a) ((cone.leg i).degMap b)).toFun ((D.comul a b).toFun x) :=
        tensorMap_congr (fun _ => rfl) (fun _ => rfl) _
      rw [hleg, (cone.leg i).map_comul a b x]
    map_counit := fun x => by
      change L.counit ((uDeg 0).toFun x) = D.counit x
      rw [L.compat_counit]
      exact (cone.leg 0).map_counit x
  }
  refine ⟨u, fun _ _ _ => rfl, ?_⟩
  intro v hv d x
  apply Subtype.ext
  funext i
  exact hv i d x

/-! ### Part 2: Degreewise stabilization sufficient condition -/

private def castMod {R : CommRing} {F : Nat → RMod R} {i j : Nat} (h : i = j) :
    RModHom (F i) (F j) where
  toFun x := h ▸ x
  map_add x y := by subst h; rfl
  map_smul r x := by subst h; rfl

private theorem castMod_trans {R : CommRing} {F : Nat → RMod R} {i j k : Nat}
    (h1 : i = j) (h2 : j = k) (x : (F i).carrier) :
    (castMod (F := F) h2).toFun ((castMod (F := F) h1).toFun x) =
      (castMod (F := F) (Eq.trans h1 h2)).toFun x := by
  subst h1; subst h2; rfl

private def stepDown {R : CommRing} (S : CoalgInvSys R) (d : Nat) :
    (k i : Nat) → RModHom ((S.obj (i + k)).deg d) ((S.obj i).deg d)
  | 0, i => RModHom.id ((S.obj i).deg d)
  | k + 1, i => RModHom.comp (stepDown S d k i) ((S.step (i + k)).degMap d)

private def stepUp {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S)
    (d N : Nat) (hN : stab.bound d ≤ N) :
    (k : Nat) → RModHom ((S.obj N).deg d) ((S.obj (N + k)).deg d)
  | 0 => RModHom.id ((S.obj N).deg d)
  | k + 1 => RModHom.comp (stab.inv d (N + k) (Nat.le_trans hN (Nat.le_add_right N k)))
      (stepUp S stab d N hN k)

private def transportStab {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S)
    (d N : Nat) (hN : stab.bound d ≤ N) (i : Nat) :
    RModHom ((S.obj N).deg d) ((S.obj i).deg d) :=
  if h : i ≤ N then
    RModHom.comp (stepDown S d (N - i) i)
      (castMod (F := fun m => (S.obj m).deg d) (Nat.add_sub_cancel' h).symm)
  else
    RModHom.comp (castMod (F := fun m => (S.obj m).deg d)
      (Nat.add_sub_cancel' (Nat.le_of_not_le h)))
      (stepUp S stab d N hN (i - N))

private theorem stepDown_step_comm {R : CommRing} (S : CoalgInvSys R) (d k i : Nat)
    (x : ((S.obj ((i + 1) + k)).deg d).carrier) :
    ((S.step i).degMap d).toFun ((stepDown S d k (i + 1)).toFun x) =
      (stepDown S d (k + 1) i).toFun
        ((castMod (F := fun m => (S.obj m).deg d) (Nat.succ_add i k)).toFun x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((S.step i).degMap d).toFun
        ((stepDown S d k (i + 1)).toFun (((S.step ((i + 1) + k)).degMap d).toFun x)) =
      (stepDown S d (k + 1) i).toFun
        (((S.step (i + (k + 1))).degMap d).toFun
          ((castMod (F := fun m => (S.obj m).deg d) (Nat.succ_add i (k + 1))).toFun x))
    rw [ih (((S.step ((i + 1) + k)).degMap d).toFun x)]
    apply congrArg (stepDown S d (k + 1) i).toFun
    have heq : ∀ {a b : Nat} (h : a = b) (y : ((S.obj (a + 1)).deg d).carrier),
        (castMod (F := fun m => (S.obj m).deg d) h).toFun (((S.step a).degMap d).toFun y) =
          ((S.step b).degMap d).toFun
            ((castMod (F := fun m => (S.obj m).deg d) (congrArg (· + 1) h)).toFun y) := by
      intro a b h y; subst h; rfl
    exact heq (Nat.succ_add i k) x

private theorem transportStab_compat {R : CommRing} (S : CoalgInvSys R)
    (stab : DegreewiseStabilization S) (d N : Nat) (hN : stab.bound d ≤ N) (i : Nat)
    (x : ((S.obj N).deg d).carrier) :
    ((S.step i).degMap d).toFun ((transportStab S stab d N hN (i + 1)).toFun x) =
      (transportStab S stab d N hN i).toFun x := by
  by_cases h1 : i + 1 ≤ N
  · have h0 : i ≤ N := Nat.le_of_succ_le h1
    simp only [transportStab, dif_pos h1, dif_pos h0, RModHom.comp]
    rw [stepDown_step_comm S d (N - (i + 1)) i]
    have hsub : N - (i + 1) + 1 = N - i := by
      have hpos : 0 < N - i := Nat.sub_pos_of_lt h1
      rw [Nat.sub_succ]; exact Nat.succ_pred_eq_of_pos hpos
    have hcast : ∀ {k1 k2 : Nat} (hk : k1 = k2) (h1' : N = i + k1) (h2' : N = i + k2),
        (stepDown S d k1 i).toFun ((castMod (F := fun m => (S.obj m).deg d) h1').toFun x) =
          (stepDown S d k2 i).toFun ((castMod (F := fun m => (S.obj m).deg d) h2').toFun x) := by
      intro k1 k2 hk h1' h2'; subst hk; rfl
    rw [castMod_trans]
    exact hcast hsub _ _
  · by_cases h0 : i ≤ N
    · have hiN : i = N := Nat.le_antisymm h0 (Nat.le_of_lt_succ (Nat.gt_of_not_le h1))
      subst hiN
      simp only [transportStab, dif_neg h1, dif_pos h0, RModHom.comp]
      have hsub1 : i + 1 - i = 1 := Nat.add_sub_cancel_left i 1
      have hsub0 : i - i = 0 := Nat.sub_self i
      have hcast1 : ∀ {k : Nat} (hk : k = 1) (h' : i + k = i + 1),
          ((S.step i).degMap d).toFun
            ((castMod (F := fun m => (S.obj m).deg d) h').toFun
              ((stepUp S stab d i hN k).toFun x)) = x := by
        intro k hk h'; subst hk
        exact stab.right_inv d i hN x
      have hcast0 : ∀ {k : Nat} (hk : k = 0) (h' : i = i + k),
          (stepDown S d k i).toFun ((castMod (F := fun m => (S.obj m).deg d) h').toFun x) = x := by
        intro k hk h'; subst hk; rfl
      rw [hcast1 hsub1 _, hcast0 hsub0 _]
    · simp only [transportStab, dif_neg h1, dif_neg h0, RModHom.comp]
      have hlt : N < i := Nat.gt_of_not_le h0
      have hsub : i + 1 - N = (i - N) + 1 := Nat.sub_add_comm (Nat.le_of_lt hlt)
      have hcast : ∀ {k1 k2 : Nat} (hk : k1 = k2 + 1) (h1' : N + k1 = i + 1) (h2' : N + k2 = i),
          ((S.step i).degMap d).toFun
            ((castMod (F := fun m => (S.obj m).deg d) h1').toFun
              ((stepUp S stab d N hN k1).toFun x)) =
          (castMod (F := fun m => (S.obj m).deg d) h2').toFun
            ((stepUp S stab d N hN k2).toFun x) := by
        intro k1 k2 hk h1' h2'; subst hk; subst h2'
        exact stab.right_inv d (N + k2) (Nat.le_trans hN (Nat.le_add_right N k2))
          ((stepUp S stab d N hN k2).toFun x)
      exact hcast hsub _ _

private def liftFromStab {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S)
    (d N : Nat) (hN : stab.bound d ≤ N) : RModHom ((S.obj N).deg d) (invLimMod S d) where
  toFun x := ⟨fun i => (transportStab S stab d N hN i).toFun x,
    fun i => transportStab_compat S stab d N hN i x⟩
  map_add x y := Subtype.ext (funext fun i => (transportStab S stab d N hN i).map_add x y)
  map_smul r x := Subtype.ext (funext fun i => (transportStab S stab d N hN i).map_smul r x)

private theorem stepDown_seq {R : CommRing} (S : CoalgInvSys R) (d k i : Nat)
    (x : (invLimMod S d).carrier) :
    (stepDown S d k i).toFun (x.1 (i + k)) = x.1 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (stepDown S d k i).toFun (((S.step (i + k)).degMap d).toFun (x.1 (i + k + 1))) = x.1 i
    rw [x.2 (i + k), ih]

private theorem stepUp_seq {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S)
    (d N : Nat) (hN : stab.bound d ≤ N) (k : Nat) (x : (invLimMod S d).carrier) :
    (stepUp S stab d N hN k).toFun (x.1 N) = x.1 (N + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (stab.inv d (N + k) _).toFun ((stepUp S stab d N hN k).toFun (x.1 N)) = x.1 (N + k + 1)
    rw [ih, ← x.2 (N + k), stab.left_inv]

private theorem liftFromStab_invLimProj {R : CommRing} (S : CoalgInvSys R)
    (stab : DegreewiseStabilization S) (d N : Nat) (hN : stab.bound d ≤ N)
    (x : (invLimMod S d).carrier) :
    (liftFromStab S stab d N hN).toFun ((invLimProj S d N).toFun x) = x := by
  apply Subtype.ext
  funext i
  change (transportStab S stab d N hN i).toFun (x.1 N) = x.1 i
  by_cases h : i ≤ N
  · simp only [transportStab, dif_pos h, RModHom.comp]
    have hcast : ∀ {a b : Nat} (hab : a = b),
        (castMod (F := fun m => (S.obj m).deg d) hab).toFun (x.1 a) = x.1 b := by
      intro a b hab; subst hab; rfl
    rw [hcast, stepDown_seq S d (N - i) i x]
  · simp only [transportStab, dif_neg h, RModHom.comp]
    rw [stepUp_seq S stab d N hN (i - N) x]
    have hcast : ∀ {a b : Nat} (hab : a = b),
        (castMod (F := fun m => (S.obj m).deg d) hab).toFun (x.1 a) = x.1 b := by
      intro a b hab; subst hab; rfl
    exact hcast _

private theorem tensor_stepDown_seq {R : CommRing} (S : CoalgInvSys R) (a b k i : Nat)
    (y : invLimTensorCarrier S a b) :
    (tensorMap (stepDown S a k i) (stepDown S b k i)).toFun (y.1 (i + k)) = y.1 i := by
  induction k with
  | zero => exact tensorMap_id (y.1 i)
  | succ k ih =>
    change (tensorMap (RModHom.comp (stepDown S a k i) ((S.step (i + k)).degMap a))
      (RModHom.comp (stepDown S b k i) ((S.step (i + k)).degMap b))).toFun (y.1 (i + k + 1)) = y.1 i
    rw [← tensorMap_comp, y.2 (i + k), ih]

private theorem tensor_stepUp_seq {R : CommRing} (S : CoalgInvSys R)
    (stab : DegreewiseStabilization S) (a b M : Nat)
    (hMa : stab.bound a ≤ M) (hMb : stab.bound b ≤ M) (k : Nat)
    (y : invLimTensorCarrier S a b) :
    (tensorMap (stepUp S stab a M hMa k) (stepUp S stab b M hMb k)).toFun (y.1 M) = y.1 (M + k) := by
  induction k with
  | zero => exact tensorMap_id (y.1 M)
  | succ k ih =>
    change (tensorMap
      (RModHom.comp (stab.inv a (M + k) (Nat.le_trans hMa (Nat.le_add_right M k))) (stepUp S stab a M hMa k))
      (RModHom.comp (stab.inv b (M + k) (Nat.le_trans hMb (Nat.le_add_right M k))) (stepUp S stab b M hMb k))).toFun
        (y.1 M) = y.1 (M + k + 1)
    rw [← tensorMap_comp, ih, ← y.2 (M + k), tensorMap_comp]
    have hl : (tensorMap
        (RModHom.comp (stab.inv a (M + k) (Nat.le_trans hMa (Nat.le_add_right M k)))
          ((S.step (M + k)).degMap a))
        (RModHom.comp (stab.inv b (M + k) (Nat.le_trans hMb (Nat.le_add_right M k)))
          ((S.step (M + k)).degMap b))).toFun (y.1 (M + k + 1)) =
        (tensorMap (RModHom.id ((S.obj (M + k + 1)).deg a))
          (RModHom.id ((S.obj (M + k + 1)).deg b))).toFun (y.1 (M + k + 1)) :=
      tensorMap_congr
        (fun u => stab.left_inv a (M + k) _ u)
        (fun v => stab.left_inv b (M + k) _ v) _
    rw [hl, tensorMap_id]

private theorem tensor_transportStab_seq {R : CommRing} (S : CoalgInvSys R)
    (stab : DegreewiseStabilization S) (a b M : Nat)
    (hMa : stab.bound a ≤ M) (hMb : stab.bound b ≤ M) (i : Nat)
    (y : invLimTensorCarrier S a b) :
    (tensorMap (transportStab S stab a M hMa i) (transportStab S stab b M hMb i)).toFun (y.1 M) =
      y.1 i := by
  by_cases h : i ≤ M
  · simp only [transportStab, dif_pos h]
    rw [← tensorMap_comp]
    have hcast : ∀ {p q : Nat} (hpq : p = q),
        (tensorMap (castMod (F := fun m => (S.obj m).deg a) hpq)
          (castMod (F := fun m => (S.obj m).deg b) hpq)).toFun (y.1 p) = y.1 q := by
      intro p q hpq; subst hpq; exact tensorMap_id (y.1 p)
    rw [hcast, tensor_stepDown_seq S a b (M - i) i y]
  · simp only [transportStab, dif_neg h]
    rw [← tensorMap_comp, tensor_stepUp_seq S stab a b M hMa hMb (i - M) y]
    have hcast : ∀ {p q : Nat} (hpq : p = q),
        (tensorMap (castMod (F := fun m => (S.obj m).deg a) hpq)
          (castMod (F := fun m => (S.obj m).deg b) hpq)).toFun (y.1 p) = y.1 q := by
      intro p q hpq; subst hpq; exact tensorMap_id (y.1 p)
    exact hcast _

private theorem counit_seq_eq {R : CommRing} (S : CoalgInvSys R) (i : Nat)
    (c : (invLimMod S 0).carrier) :
    (S.obj i).counit (c.1 i) = (S.obj 0).counit (c.1 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih, ← c.2 i, (S.step i).map_counit]

private theorem leftCounit_proj {R : CommRing} (S : CoalgInvSys R) (d i : Nat)
    (counit : (invLimMod S 0).carrier → R.carrier)
    (hadd : ∀ x y, counit ((invLimMod S 0).add x y) = R.add (counit x) (counit y))
    (hsmul : ∀ r x, counit ((invLimMod S 0).smul r x) = R.mul r (counit x))
    (hzero : counit (invLimMod S 0).zero = R.zero)
    (hcompat : ∀ x, counit x = (S.obj 0).counit (x.1 0))
    (t : (modTensor (invLimMod S 0) (invLimMod S d)).carrier) :
    (leftCounitAction counit hadd hsmul hzero t).1 i =
      leftCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul
        (S.obj i).counit_zero
        ((tensorMap (invLimProj S 0 i) (invLimProj S d i)).toFun t) := by
  revert t
  refine Quot.ind (fun l => ?_)
  induction l with
  | nil => rfl
  | cons p rest ih =>
    change ((S.obj i).deg d).add (((S.obj i).deg d).smul (counit p.1) (p.2.1 i))
        ((leftCounitAction counit hadd hsmul hzero (Quot.mk (TensorRel (invLimMod S 0) (invLimMod S d)) rest)).1 i) =
      ((S.obj i).deg d).add (((S.obj i).deg d).smul ((S.obj i).counit (p.1.1 i)) (p.2.1 i))
        (leftCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero
          ((tensorMap (invLimProj S 0 i) (invLimProj S d i)).toFun
            (Quot.mk (TensorRel (invLimMod S 0) (invLimMod S d)) rest)))
    rw [hcompat p.1, ← counit_seq_eq S i p.1, ih]

private theorem rightCounit_proj {R : CommRing} (S : CoalgInvSys R) (d i : Nat)
    (counit : (invLimMod S 0).carrier → R.carrier)
    (hadd : ∀ x y, counit ((invLimMod S 0).add x y) = R.add (counit x) (counit y))
    (hsmul : ∀ r x, counit ((invLimMod S 0).smul r x) = R.mul r (counit x))
    (hzero : counit (invLimMod S 0).zero = R.zero)
    (hcompat : ∀ x, counit x = (S.obj 0).counit (x.1 0))
    (t : (modTensor (invLimMod S d) (invLimMod S 0)).carrier) :
    (rightCounitAction counit hadd hsmul hzero t).1 i =
      rightCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul
        (S.obj i).counit_zero
        ((tensorMap (invLimProj S d i) (invLimProj S 0 i)).toFun t) := by
  revert t
  refine Quot.ind (fun l => ?_)
  induction l with
  | nil => rfl
  | cons p rest ih =>
    change ((S.obj i).deg d).add (((S.obj i).deg d).smul (counit p.2) (p.1.1 i))
        ((rightCounitAction counit hadd hsmul hzero (Quot.mk (TensorRel (invLimMod S d) (invLimMod S 0)) rest)).1 i) =
      ((S.obj i).deg d).add (((S.obj i).deg d).smul ((S.obj i).counit (p.2.1 i)) (p.1.1 i))
        (rightCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero
          ((tensorMap (invLimProj S d i) (invLimProj S 0 i)).toFun
            (Quot.mk (TensorRel (invLimMod S d) (invLimMod S 0)) rest)))
    rw [hcompat p.2, ← counit_seq_eq S i p.2, ih]

private theorem part2_stabilization (R : CommRing) (S : CoalgInvSys R)
    (stab : DegreewiseStabilization S) :
    (∀ a b,
      (∀ t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2) ∧
      (∀ y, ∃ t, tensorLimCmp S a b t = y)) ∧
    Nonempty (LimCoalgStruct S) := by
  let invCmp : (a b : Nat) → invLimTensorCarrier S a b →
      (modTensor (invLimMod S a) (invLimMod S b)).carrier := fun a b y =>
    let M := Nat.max (stab.bound a) (stab.bound b)
    (tensorMap (liftFromStab S stab a M (Nat.le_max_left _ _))
      (liftFromStab S stab b M (Nat.le_max_right _ _))).toFun (y.1 M)
  have hleft : ∀ a b t, invCmp a b (tensorLimCmp S a b t) = t := by
    intro a b t
    let M := Nat.max (stab.bound a) (stab.bound b)
    change (tensorMap (liftFromStab S stab a M (Nat.le_max_left _ _))
      (liftFromStab S stab b M (Nat.le_max_right _ _))).toFun
        ((tensorMap (invLimProj S a M) (invLimProj S b M)).toFun t) = t
    rw [tensorMap_comp]
    have hid : (tensorMap
        (RModHom.comp (liftFromStab S stab a M (Nat.le_max_left _ _)) (invLimProj S a M))
        (RModHom.comp (liftFromStab S stab b M (Nat.le_max_right _ _)) (invLimProj S b M))).toFun t =
        (tensorMap (RModHom.id (invLimMod S a)) (RModHom.id (invLimMod S b))).toFun t :=
      tensorMap_congr
        (fun u => liftFromStab_invLimProj S stab a M (Nat.le_max_left _ _) u)
        (fun v => liftFromStab_invLimProj S stab b M (Nat.le_max_right _ _) v) t
    rw [hid, tensorMap_id]
  have hright : ∀ a b y, tensorLimCmp S a b (invCmp a b y) = y := by
    intro a b y
    apply Subtype.ext
    funext i
    let M := Nat.max (stab.bound a) (stab.bound b)
    change (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
      ((tensorMap (liftFromStab S stab a M (Nat.le_max_left _ _))
        (liftFromStab S stab b M (Nat.le_max_right _ _))).toFun (y.1 M)) = y.1 i
    rw [tensorMap_comp]
    have htr : (tensorMap
        (RModHom.comp (invLimProj S a i) (liftFromStab S stab a M (Nat.le_max_left _ _)))
        (RModHom.comp (invLimProj S b i) (liftFromStab S stab b M (Nat.le_max_right _ _)))).toFun (y.1 M) =
        (tensorMap (transportStab S stab a M (Nat.le_max_left _ _) i)
          (transportStab S stab b M (Nat.le_max_right _ _) i)).toFun (y.1 M) :=
      tensorMap_congr (fun _ => rfl) (fun _ => rfl) _
    rw [htr]
    exact tensor_transportStab_seq S stab a b M (Nat.le_max_left _ _) (Nat.le_max_right _ _) i y
  refine ⟨fun a b => ⟨fun t1 t2 h => by rw [← hleft a b t1, ← hleft a b t2, h],
    fun y => ⟨invCmp a b y, hright a b y⟩⟩, ?_⟩
  let comulL : (a b : Nat) → RModHom (invLimMod S (a + b)) (modTensor (invLimMod S a) (invLimMod S b)) :=
    fun a b =>
      let M := Nat.max (stab.bound a) (stab.bound b)
      RModHom.comp
        (tensorMap (liftFromStab S stab a M (Nat.le_max_left _ _))
          (liftFromStab S stab b M (Nat.le_max_right _ _)))
        (RModHom.comp ((S.obj M).comul a b) (invLimProj S (a + b) M))
  have hcompatComul : ∀ i a b x,
      (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun ((comulL a b).toFun x) =
        ((S.obj i).comul a b).toFun (x.1 i) := by
    intro i a b x
    exact congrFun (congrArg Subtype.val (hright a b (invLimComulRaw S a b x))) i
  let counitL : (invLimMod S 0).carrier → R.carrier := fun x => (S.obj 0).counit (x.1 0)
  have hcAdd : ∀ x y, counitL ((invLimMod S 0).add x y) = R.add (counitL x) (counitL y) :=
    fun x y => (S.obj 0).counit_add (x.1 0) (y.1 0)
  have hcSmul : ∀ r x, counitL ((invLimMod S 0).smul r x) = R.mul r (counitL x) :=
    fun r x => (S.obj 0).counit_smul r (x.1 0)
  have hcZero : counitL (invLimMod S 0).zero = R.zero := (S.obj 0).counit_zero
  refine ⟨{
    comul := comulL
    counit := counitL
    counit_add := hcAdd
    counit_smul := hcSmul
    counit_zero := hcZero
    left_counit := fun d x => by
      apply Subtype.ext
      funext i
      rw [leftCounit_proj S d i counitL hcAdd hcSmul hcZero (fun _ => rfl), hcompatComul i 0 d]
      have hcast : ∀ {a b : Nat} (h : a = b) (u : (invLimMod S a).carrier),
          (h ▸ u : (invLimMod S b).carrier).1 i = (h ▸ (u.1 i)) := by
        intro a b h u; subst h; rfl
      rw [hcast (Nat.zero_add d).symm x]
      exact (S.obj i).left_counit d (x.1 i)
    right_counit := fun d x => by
      apply Subtype.ext
      funext i
      rw [rightCounit_proj S d i counitL hcAdd hcSmul hcZero (fun _ => rfl), hcompatComul i d 0]
      exact (S.obj i).right_counit d (x.1 i)
    compat_comul := hcompatComul
    compat_counit := fun _ => rfl
  }⟩

/-! ### Part 3: Surjective Mittag-Leffler counterexample over `𝔽₂` -/

private def f2Vec (n : Nat) : RMod f2Ring where
  carrier := Fin n → Bool
  zero _ := false
  add f g i := xor (f i) (g i)
  neg f := f
  smul r f i := and r (f i)
  add_comm f g := funext fun i => by cases f i <;> cases g i <;> rfl
  add_assoc f g h := funext fun i => by
    change xor (xor (f i) (g i)) (h i) = xor (f i) (xor (g i) (h i))
    cases f i <;> cases g i <;> cases h i <;> rfl
  zero_add f := funext fun i => by cases f i <;> rfl
  add_neg_cancel f := funext fun i => by cases f i <;> rfl
  smul_add r f g := funext fun i => by
    change and r (xor (f i) (g i)) = xor (and r (f i)) (and r (g i))
    cases r <;> cases f i <;> cases g i <;> rfl
  add_smul r s f := funext fun i => by
    change and (xor r s) (f i) = xor (and r (f i)) (and s (f i))
    cases r <;> cases s <;> cases f i <;> rfl
  mul_smul r s f := funext fun i => by
    change and (and r s) (f i) = and r (and s (f i))
    cases r <;> cases s <;> cases f i <;> rfl
  one_smul f := funext fun i => by cases f i <;> rfl

private def f2Scalar : RMod f2Ring where
  carrier := Bool
  zero := false
  add := xor
  neg a := a
  smul := and
  add_comm a b := by cases a <;> cases b <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg_cancel a := by cases a <;> rfl
  smul_add r a b := by cases r <;> cases a <;> cases b <;> rfl
  add_smul r s a := by cases r <;> cases s <;> cases a <;> rfl
  mul_smul r s a := by cases r <;> cases s <;> cases a <;> rfl
  one_smul a := by cases a <;> rfl

private def f2Unit : RMod f2Ring where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg_cancel _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

private def f2Deg (i : Nat) : Nat → RMod f2Ring
  | 0 => f2Scalar
  | 1 => f2Vec (2 * i)
  | 2 => f2Vec i
  | _ + 3 => f2Unit

private def f2Basis {n : Nat} (idx : Fin n) : (f2Vec n).carrier :=
  fun j => decide (j.val = idx.val)

private def sympTerms (i : Nat) (c : Fin i → Bool) :
    (k : Nat) → k ≤ i → List ((f2Vec (2 * i)).carrier × (f2Vec (2 * i)).carrier)
  | 0, _ => []
  | k + 1, hk =>
    let coeff := c ⟨k, hk⟩
    let eEven : (f2Vec (2 * i)).carrier :=
      f2Basis ⟨2 * k, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk (Nat.zero_lt_succ 1)) (Nat.le_refl _)⟩
    let eOdd : (f2Vec (2 * i)).carrier :=
      f2Basis ⟨2 * k + 1, by
        have h1 : 2 * k + 2 ≤ 2 * i := by
          have h2 : 2 * (k + 1) ≤ 2 * i := Nat.mul_le_mul_left 2 hk
          simpa [Nat.mul_add] using h2
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k + 1)) h1⟩
    ((f2Vec (2 * i)).smul coeff eEven, eOdd) ::
      ((f2Vec (2 * i)).smul coeff eOdd, eEven) ::
      sympTerms i c k (Nat.le_of_succ_le hk)

private theorem sympTerms_add (i : Nat) (c1 c2 : Fin i → Bool) (k : Nat) (hk : k ≤ i) :
    Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i)))
      (sympTerms i ((f2Vec i).add c1 c2) k hk) =
    (modTensor (f2Vec (2 * i)) (f2Vec (2 * i))).add
      (Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i))) (sympTerms i c1 k hk))
      (Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i))) (sympTerms i c2 k hk)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let M := f2Vec (2 * i)
    let T := modTensor M M
    have hpair : ∀ (r s : Bool) (u v : M.carrier),
        Quot.mk (TensorRel M M) [(M.smul (xor r s) u, v)] =
          T.add (Quot.mk (TensorRel M M) [(M.smul r u, v)])
            (Quot.mk (TensorRel M M) [(M.smul s u, v)]) := by
      intro r s u v
      have hsm : M.smul (xor r s) u = M.add (M.smul r u) (M.smul s u) := M.add_smul r s u
      rw [hsm]
      exact Quot.sound (TensorRel.add_left (M := M) (N := M) (M.smul r u) (M.smul s u) v [])
    have h1 : Quot.mk (TensorRel M M) (sympTerms i ((f2Vec i).add c1 c2) k (Nat.le_of_succ_le hk)) =
        T.add (Quot.mk (TensorRel M M) (sympTerms i c1 k (Nat.le_of_succ_le hk)))
          (Quot.mk (TensorRel M M) (sympTerms i c2 k (Nat.le_of_succ_le hk))) :=
      ih (Nat.le_of_succ_le hk)
    have h4 : ∀ w x y z : T.carrier,
        T.add (T.add w x) (T.add y z) = T.add (T.add w y) (T.add x z) := by
      intro w x y z
      rw [T.add_assoc, ← T.add_assoc x y z, T.add_comm x y, T.add_assoc y x z, ← T.add_assoc]
    let eE : M.carrier :=
      f2Basis ⟨2 * k, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk (Nat.zero_lt_succ 1)) (Nat.le_refl _)⟩
    let eO : M.carrier :=
      f2Basis ⟨2 * k + 1, by
        have h2 : 2 * (k + 1) ≤ 2 * i := Nat.mul_le_mul_left 2 hk
        have h3 : 2 * k + 2 ≤ 2 * i := by simpa [Nat.mul_add] using h2
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k + 1)) h3⟩
    change T.add (Quot.mk (TensorRel M M) [(M.smul (xor (c1 ⟨k, hk⟩) (c2 ⟨k, hk⟩)) eE, eO)])
        (T.add (Quot.mk (TensorRel M M) [(M.smul (xor (c1 ⟨k, hk⟩) (c2 ⟨k, hk⟩)) eO, eE)])
          (Quot.mk (TensorRel M M) (sympTerms i ((f2Vec i).add c1 c2) k (Nat.le_of_succ_le hk)))) =
      T.add
        (T.add (Quot.mk (TensorRel M M) [(M.smul (c1 ⟨k, hk⟩) eE, eO)])
          (T.add (Quot.mk (TensorRel M M) [(M.smul (c1 ⟨k, hk⟩) eO, eE)])
            (Quot.mk (TensorRel M M) (sympTerms i c1 k (Nat.le_of_succ_le hk)))))
        (T.add (Quot.mk (TensorRel M M) [(M.smul (c2 ⟨k, hk⟩) eE, eO)])
          (T.add (Quot.mk (TensorRel M M) [(M.smul (c2 ⟨k, hk⟩) eO, eE)])
            (Quot.mk (TensorRel M M) (sympTerms i c2 k (Nat.le_of_succ_le hk)))))
    rw [hpair, hpair, h1]
    have hinner := h4
      (Quot.mk (TensorRel M M) [(M.smul (c1 ⟨k, hk⟩) eO, eE)])
      (Quot.mk (TensorRel M M) [(M.smul (c2 ⟨k, hk⟩) eO, eE)])
      (Quot.mk (TensorRel M M) (sympTerms i c1 k (Nat.le_of_succ_le hk)))
      (Quot.mk (TensorRel M M) (sympTerms i c2 k (Nat.le_of_succ_le hk)))
    rw [hinner]
    exact h4 _ _ _ _

private theorem sympTerms_smul (i : Nat) (r : Bool) (c : Fin i → Bool) (k : Nat) (hk : k ≤ i) :
    Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i)))
      (sympTerms i ((f2Vec i).smul r c) k hk) =
    (modTensor (f2Vec (2 * i)) (f2Vec (2 * i))).smul r
      (Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i))) (sympTerms i c k hk)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let M := f2Vec (2 * i)
    have hcons : ∀ (a : M.carrier × M.carrier) {l1 l2 : List (M.carrier × M.carrier)},
        Quot.mk (TensorRel M M) l1 = Quot.mk (TensorRel M M) l2 →
        Quot.mk (TensorRel M M) (a :: l1) = Quot.mk (TensorRel M M) (a :: l2) := by
      intro a l1 l2 h
      exact congrArg (Quot.lift (fun u => Quot.mk (TensorRel M M) (a :: u))
        (fun _ _ hr => Quot.sound (TensorRel.cong_cons a hr))) h
    let eE : M.carrier :=
      f2Basis ⟨2 * k, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk (Nat.zero_lt_succ 1)) (Nat.le_refl _)⟩
    let eO : M.carrier :=
      f2Basis ⟨2 * k + 1, by
        have h2 : 2 * (k + 1) ≤ 2 * i := Nat.mul_le_mul_left 2 hk
        have h3 : 2 * k + 2 ≤ 2 * i := by simpa [Nat.mul_add] using h2
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k + 1)) h3⟩
    have hmul : ∀ (a b : Bool) (v : M.carrier), M.smul (and a b) v = M.smul a (M.smul b v) :=
      fun a b v => M.mul_smul a b v
    change Quot.mk (TensorRel M M)
        ((M.smul (and r (c ⟨k, hk⟩)) eE, eO) ::
          (M.smul (and r (c ⟨k, hk⟩)) eO, eE) ::
            sympTerms i ((f2Vec i).smul r c) k (Nat.le_of_succ_le hk)) =
      Quot.mk (TensorRel M M)
        ((M.smul r (M.smul (c ⟨k, hk⟩) eE), eO) ::
          (M.smul r (M.smul (c ⟨k, hk⟩) eO), eE) ::
            (sympTerms i c k (Nat.le_of_succ_le hk)).map (fun p => (M.smul r p.1, p.2)))
    rw [hmul, hmul]
    exact hcons _ (hcons _ (ih (Nat.le_of_succ_le hk)))

private def f2Comul11 (i : Nat) :
    RModHom (f2Vec i) (modTensor (f2Vec (2 * i)) (f2Vec (2 * i))) where
  toFun c := Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i))) (sympTerms i c i (Nat.le_refl i))
  map_add c1 c2 := sympTerms_add i c1 c2 i (Nat.le_refl i)
  map_smul r c := sympTerms_smul i r c i (Nat.le_refl i)

private def f2LeftUnitHom (M : RMod f2Ring) : RModHom M (modTensor f2Scalar M) where
  toFun x := Quot.mk (TensorRel f2Scalar M) [(true, x)]
  map_add x y := Quot.sound (TensorRel.add_right (M := f2Scalar) (N := M) true x y [])
  map_smul r x := by
    change Quot.mk (TensorRel f2Scalar M) [(true, M.smul r x)] =
      Quot.mk (TensorRel f2Scalar M) [(f2Scalar.smul r true, x)]
    exact (Quot.sound (TensorRel.smul_left (M := f2Scalar) (N := M) r true x [])).symm

private def f2RightUnitHom (M : RMod f2Ring) : RModHom M (modTensor M f2Scalar) where
  toFun x := Quot.mk (TensorRel M f2Scalar) [(x, true)]
  map_add x y := Quot.sound (TensorRel.add_left (M := M) (N := f2Scalar) x y true [])
  map_smul _ _ := rfl

private def f2ZeroHom (M N : RMod f2Ring) : RModHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := by
    have hsz : N.smul r N.zero = N.zero := by
      have h1 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.add (N.smul r N.zero) N.zero := by
        rw [← N.smul_add, N.zero_add, N.add_comm _ N.zero, N.zero_add]
      have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
      rw [← N.add_assoc, ← N.add_assoc, N.add_comm (N.neg _), N.add_neg_cancel,
        N.zero_add, N.zero_add] at h2
      exact h2
    exact hsz.symm

private def f2Comul (i : Nat) : (a b : Nat) →
    RModHom (f2Deg i (a + b)) (modTensor (f2Deg i a) (f2Deg i b))
  | 0, b =>
    match b with
    | 0 => f2LeftUnitHom f2Scalar
    | 1 => f2LeftUnitHom (f2Vec (2 * i))
    | 2 => f2LeftUnitHom (f2Vec i)
    | _ + 3 => f2ZeroHom f2Unit (modTensor f2Scalar f2Unit)
  | a + 1, 0 =>
    match a with
    | 0 => f2RightUnitHom (f2Vec (2 * i))
    | 1 => f2RightUnitHom (f2Vec i)
    | _ + 2 => f2ZeroHom f2Unit (modTensor f2Unit f2Scalar)
  | 1, 1 => f2Comul11 i
  | 1, _ + 2 => f2ZeroHom _ _
  | _ + 2, _ + 1 => f2ZeroHom _ _

private def f2Coalg (i : Nat) : GradedCoalg f2Ring where
  deg := f2Deg i
  comul := f2Comul i
  counit a := a
  counit_add _ _ := rfl
  counit_smul _ _ := rfl
  counit_zero := rfl
  left_counit d x := by
    cases d with
    | zero =>
      dsimp only [leftCounitAction, f2Comul, f2LeftUnitHom]
      change xor (and true x) false = x
      cases x <;> rfl
    | succ d =>
      cases d with
      | zero =>
        dsimp only [leftCounitAction, f2Comul, f2LeftUnitHom]
        funext j
        change xor (and true (x j)) false = x j
        cases x j <;> rfl
      | succ d =>
        cases d with
        | zero =>
          dsimp only [leftCounitAction, f2Comul, f2LeftUnitHom]
          funext j
          change xor (and true (x j)) false = x j
          cases x j <;> rfl
        | succ d => cases x; rfl
  right_counit d x := by
    cases d with
    | zero =>
      dsimp only [rightCounitAction, f2Comul, f2LeftUnitHom]
      change xor (and x true) false = x
      cases x <;> rfl
    | succ d =>
      cases d with
      | zero =>
        dsimp only [rightCounitAction, f2Comul, f2RightUnitHom]
        funext j
        change xor (and true (x j)) false = x j
        cases x j <;> rfl
      | succ d =>
        cases d with
        | zero =>
          dsimp only [rightCounitAction, f2Comul, f2RightUnitHom]
          funext j
          change xor (and true (x j)) false = x j
          cases x j <;> rfl
        | succ d => cases x; rfl

private def f2Restrict {m n : Nat} (h : m ≤ n) : RModHom (f2Vec n) (f2Vec m) where
  toFun f j := f ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl

private theorem f2Restrict_surj {m n : Nat} (h : m ≤ n) (y : (f2Vec m).carrier) :
    ∃ x : (f2Vec n).carrier, (f2Restrict h).toFun x = y := by
  refine ⟨fun j => if hj : j.val < m then y ⟨j.val, hj⟩ else false, ?_⟩
  funext j
  change (if hj : j.val < m then y ⟨j.val, hj⟩ else false) = y j
  rw [dif_pos j.isLt]

private def f2StepDeg (i : Nat) : (d : Nat) → RModHom (f2Deg (i + 1) d) (f2Deg i d)
  | 0 => RModHom.id f2Scalar
  | 1 => f2Restrict (Nat.mul_le_mul_left 2 (Nat.le_succ i))
  | 2 => f2Restrict (Nat.le_succ i)
  | _ + 3 => RModHom.id f2Unit

private theorem f2Step_symp (i : Nat) (c : Fin (i + 1) → Bool) :
    (tensorMap (f2StepDeg i 1) (f2StepDeg i 1)).toFun ((f2Comul11 (i + 1)).toFun c) =
      (f2Comul11 i).toFun ((f2StepDeg i 2).toFun c) := by
  let p : RModHom (f2Vec (2 * (i + 1))) (f2Vec (2 * i)) := f2StepDeg i 1
  have hzero_even : p.toFun ((f2Vec (2 * (i + 1))).smul (c ⟨i, Nat.lt_succ_self i⟩)
      (f2Basis ⟨2 * i, by
        have h1 : 2 * i < 2 * (i + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self i) (Nat.zero_lt_succ 1)
        exact h1⟩)) = (f2Vec (2 * i)).zero := by
    funext j
    change and (c ⟨i, Nat.lt_succ_self i⟩) (decide (j.val = 2 * i)) = false
    have hne : j.val ≠ 2 * i := Nat.ne_of_lt j.isLt
    simp [hne]
  have hzero_odd : p.toFun ((f2Vec (2 * (i + 1))).smul (c ⟨i, Nat.lt_succ_self i⟩)
      (f2Basis ⟨2 * i + 1, by
        have h1 : 2 * i + 1 < 2 * (i + 1) := by
          have h2 : 2 * (i + 1) = 2 * i + 2 := Nat.mul_add 2 i 1
          rw [h2]
          exact Nat.lt_succ_self (2 * i + 1)
        exact h1⟩)) = (f2Vec (2 * i)).zero := by
    funext j
    change and (c ⟨i, Nat.lt_succ_self i⟩) (decide (j.val = 2 * i + 1)) = false
    have hne : j.val ≠ 2 * i + 1 := Nat.ne_of_lt (Nat.lt_trans j.isLt (Nat.lt_succ_self (2 * i)))
    simp [hne]
  have htail : ∀ (k : Nat) (hk : k ≤ i),
      (sympTerms (i + 1) c k (Nat.le_trans hk (Nat.le_succ i))).map
        (fun pair => (p.toFun pair.1, p.toFun pair.2)) =
      sympTerms i ((f2StepDeg i 2).toFun c) k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [sympTerms, List.map_cons]
      refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (ih (Nat.le_of_succ_le hk)))
      · rfl
      · rfl
  change Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i)))
      ((sympTerms (i + 1) c (i + 1) (Nat.le_refl (i + 1))).map
        (fun pair => (p.toFun pair.1, p.toFun pair.2))) =
    Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i)))
      (sympTerms i ((f2StepDeg i 2).toFun c) i (Nat.le_refl i))
  simp only [sympTerms, List.map_cons]
  rw [hzero_even, hzero_odd, htail i (Nat.le_refl i)]
  exact Eq.trans (Quot.sound (TensorRel.zero_left _ _)) (Quot.sound (TensorRel.zero_left _ _))

private def f2InvSys : CoalgInvSys f2Ring where
  obj := f2Coalg
  step i := {
    degMap := f2StepDeg i
    map_comul := fun a b x => by
      cases a with
      | zero =>
        cases b with
        | zero =>
          dsimp only [f2Coalg, f2Comul, f2LeftUnitHom, f2StepDeg, tensorMap, RModHom.id]; rfl
        | succ b =>
          cases b with
          | zero =>
            dsimp only [f2Coalg, f2Comul, f2LeftUnitHom, f2StepDeg, tensorMap, RModHom.id]; rfl
          | succ b =>
            cases b with
            | zero =>
              dsimp only [f2Coalg, f2Comul, f2LeftUnitHom, f2StepDeg, tensorMap, RModHom.id]; rfl
            | succ b => rfl
      | succ a =>
        cases b with
        | zero =>
          cases a with
          | zero =>
            dsimp only [f2Coalg, f2Comul, f2RightUnitHom, f2StepDeg, tensorMap, RModHom.id]; rfl
          | succ a =>
            cases a with
            | zero =>
              dsimp only [f2Coalg, f2Comul, f2RightUnitHom, f2StepDeg, tensorMap, RModHom.id]; rfl
            | succ a => rfl
        | succ b =>
          cases a with
          | zero =>
            cases b with
            | zero => exact f2Step_symp i x
            | succ b => rfl
          | succ a =>
            cases b <;> rfl
    map_counit := fun _ => rfl
  }

/-- Bilinear evaluation of a tensor in `f2Vec n ⊗ f2Vec n` at coordinates `(p, q)`. -/
private def evalTensorAt {n : Nat} (p q : Fin n) :
    (modTensor (f2Vec n) (f2Vec n)).carrier → Bool :=
  Quot.lift
    (fun l => l.foldr (fun pair acc => xor (and (pair.1 p) (pair.2 q)) acc) false)
    (by
      intro l1 l2 h
      induction h with
      | swap a b u v =>
        induction u with
        | nil =>
          simp only [List.nil_append, List.foldr_cons]
          cases (a.1 p && a.2 q) <;> cases (b.1 p && b.2 q) <;>
            cases (List.foldr (fun pair acc => xor (pair.1 p && pair.2 q) acc) false v) <;> rfl
        | cons x t ih =>
          simp only [List.cons_append, List.foldr_cons]
          exact congrArg (xor _) ih
      | add_left m1 m2 w l =>
        simp only [List.foldr_cons]
        change xor (and (xor (m1 p) (m2 p)) (w q)) _ =
          xor (and (m1 p) (w q)) (xor (and (m2 p) (w q)) _)
        cases m1 p <;> cases m2 p <;> cases w q <;>
          cases (List.foldr (fun pair acc => xor (pair.1 p && pair.2 q) acc) false l) <;> rfl
      | add_right m n1 n2 l =>
        simp only [List.foldr_cons]
        change xor (and (m p) (xor (n1 q) (n2 q))) _ =
          xor (and (m p) (n1 q)) (xor (and (m p) (n2 q)) _)
        cases m p <;> cases n1 q <;> cases n2 q <;>
          cases (List.foldr (fun pair acc => xor (pair.1 p && pair.2 q) acc) false l) <;> rfl
      | smul_left r m w l =>
        simp only [List.foldr_cons]
        change xor (and (and r (m p)) (w q)) _ = xor (and (m p) (and r (w q))) _
        cases r <;> cases m p <;> cases w q <;> rfl
      | zero_left w l =>
        simp only [List.foldr_cons]
        change xor (and false (w q)) _ = _
        cases (List.foldr (fun pair acc => xor (pair.1 p && pair.2 q) acc) false l) <;> rfl
      | zero_right m l =>
        simp only [List.foldr_cons]
        change xor (and (m p) false) _ = _
        cases m p <;>
          cases (List.foldr (fun pair acc => xor (pair.1 p && pair.2 q) acc) false l) <;> rfl
      | cong_cons a _ ih =>
        simp only [List.foldr_cons]
        exact congrArg (xor _) ih)

private theorem evalTensorAt_sympTerms (i : Nat) (k : Nat) (hk : k ≤ i)
    (p q : Nat) (hp : 2 * p < 2 * i) (hq : 2 * q + 1 < 2 * i) :
    evalTensorAt ⟨2 * p, hp⟩ ⟨2 * q + 1, hq⟩
      (Quot.mk (TensorRel (f2Vec (2 * i)) (f2Vec (2 * i))) (sympTerms i (fun _ => true) k hk)) =
    decide (p = q ∧ p < k) := by
  induction k with
  | zero =>
    change false = decide (p = q ∧ p < 0)
    simp
  | succ k ih =>
    simp only [sympTerms]
    change xor (and (and true (decide (2 * p = 2 * k))) (decide (2 * q + 1 = 2 * k + 1)))
        (xor (and (and true (decide (2 * p = 2 * k + 1))) (decide (2 * q + 1 = 2 * k)))
          (evalTensorAt ⟨2 * p, hp⟩ ⟨2 * q + 1, hq⟩
            (Quot.mk _ (sympTerms i (fun _ => true) k (Nat.le_of_succ_le hk))))) =
      decide (p = q ∧ p < k + 1)
    rw [ih (Nat.le_of_succ_le hk)]
    have heven_odd : 2 * p ≠ 2 * k + 1 := by
      intro h
      have hmod := congrArg (· % 2) h
      rw [Nat.mul_mod_right, Nat.mul_add_mod] at hmod
      cases hmod
    have h1 : decide (2 * p = 2 * k + 1) = false := by simp [heven_odd]
    rw [h1]
    simp only [Bool.true_and, Bool.false_and, Bool.false_xor]
    by_cases hpk : p = k
    · subst hpk
      have hlt : ¬ (p < p) := Nat.lt_irrefl p
      have hlt1 : p < p + 1 := Nat.lt_succ_self p
      by_cases hpq : p = q
      · subst hpq
        simp [hlt, hlt1]
      · have h2q : 2 * q ≠ 2 * p := by
          intro h
          have h3 : q = p := by
            have := congrArg (· / 2) h
            simpa [Nat.mul_div_cancel_left _ (Nat.zero_lt_succ 1)] using this
          exact hpq h3.symm
        simp [hpq, h2q, hlt]
    · have h2p : 2 * p ≠ 2 * k := by
        intro h
        have := congrArg (· / 2) h
        simp only [Nat.mul_div_cancel_left _ (Nat.zero_lt_succ 1)] at this
        exact hpk this
      have hlt_iff : p < k + 1 ↔ p < k :=
        ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hpk,
         fun h => Nat.lt_trans h (Nat.lt_succ_self k)⟩
      simp [h2p, hlt_iff]

/-- Pure constructive pigeonhole on Boolean tuples: any list of more than `2^m` items
mapped to `Fin m → Bool` contains two distinct entries with the same tuple. -/
private theorem bool_tuple_pigeonhole (m : Nat) :
    ∀ (xs : List Nat) (f : Nat → Fin m → Bool),
      2 ^ m < xs.length →
      List.Nodup xs →
      ∃ a b, a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ ∀ r : Fin m, f a r = f b r := by
  induction m with
  | zero =>
    intro xs f hlen hnd
    cases xs with
    | nil => cases hlen
    | cons a rest =>
      cases rest with
      | nil => cases hlen with | step h => cases h
      | cons b rest' =>
        have hne : a ≠ b := by
          cases hnd with
          | cons ha _ =>
            intro hab
            exact ha b (by simp) hab
        exact ⟨a, b, by simp, by simp, hne, fun r => nomatch r⟩
  | succ m ih =>
    intro xs f hlen hnd
    let xsF := xs.filter (fun x => !(f x ⟨0, Nat.zero_lt_succ m⟩))
    let xsT := xs.filter (fun x => f x ⟨0, Nat.zero_lt_succ m⟩)
    have hsumAll : ∀ l : List Nat,
        (l.filter (fun x => !(f x ⟨0, Nat.zero_lt_succ m⟩))).length +
          (l.filter (fun x => f x ⟨0, Nat.zero_lt_succ m⟩)).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x t iht =>
        simp only [List.filter_cons]
        cases f x ⟨0, Nat.zero_lt_succ m⟩
        · simp only [Bool.not_false, ite_true, List.length_cons, Nat.succ_add]
          exact congrArg Nat.succ iht
        · simp only [Bool.not_true, ite_true, List.length_cons, Nat.add_succ]
          exact congrArg Nat.succ iht
    have hsum : xsF.length + xsT.length = xs.length := hsumAll xs
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_two]
    have hndFilter : ∀ (p : Nat → Bool) (l : List Nat), List.Nodup l → List.Nodup (l.filter p) := by
      intro p l hl
      induction hl with
      | nil => exact List.Pairwise.nil
      | @cons x t hx _ iht =>
        simp only [List.filter_cons]
        cases p x
        · exact iht
        · exact List.Pairwise.cons (fun y hy => hx y (List.mem_filter.mp hy).1) iht
    by_cases hF : 2 ^ m < xsF.length
    · rcases ih xsF (fun x r => f x r.succ) hF (hndFilter _ xs hnd) with ⟨a, b, ha, hb, hne, heq⟩
      refine ⟨a, b, (List.mem_filter.mp ha).1, (List.mem_filter.mp hb).1, hne, ?_⟩
      intro r
      cases r with
      | mk rv rh =>
        cases rv with
        | zero =>
          have hfa : f a ⟨0, Nat.zero_lt_succ m⟩ = false := by
            have := (List.mem_filter.mp ha).2
            cases h' : f a ⟨0, Nat.zero_lt_succ m⟩ <;> simp_all
          have hfb : f b ⟨0, Nat.zero_lt_succ m⟩ = false := by
            have := (List.mem_filter.mp hb).2
            cases h' : f b ⟨0, Nat.zero_lt_succ m⟩ <;> simp_all
          rw [hfa, hfb]
        | succ rv' =>
          exact heq ⟨rv', Nat.lt_of_succ_lt_succ rh⟩
    · have hT : 2 ^ m < xsT.length := by
        have hle : xsF.length ≤ 2 ^ m := Nat.le_of_not_lt hF
        have h1 : 2 ^ m + 2 ^ m < xsF.length + xsT.length := by
          rw [← hpow, hsum]; exact hlen
        have h2 : xsF.length + 2 ^ m < xsF.length + xsT.length :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hle (2 ^ m)) h1
        exact Nat.lt_of_add_lt_add_left h2
      rcases ih xsT (fun x r => f x r.succ) hT (hndFilter _ xs hnd) with ⟨a, b, ha, hb, hne, heq⟩
      refine ⟨a, b, (List.mem_filter.mp ha).1, (List.mem_filter.mp hb).1, hne, ?_⟩
      intro r
      cases r with
      | mk rv rh =>
        cases rv with
        | zero =>
          have hfa : f a ⟨0, Nat.zero_lt_succ m⟩ = true := (List.mem_filter.mp ha).2
          have hfb : f b ⟨0, Nat.zero_lt_succ m⟩ = true := (List.mem_filter.mp hb).2
          rw [hfa, hfb]
        | succ rv' =>
          exact heq ⟨rv', Nat.lt_of_succ_lt_succ rh⟩

private theorem eval_list_eq_of_row_eq {n : Nat}
    (l : List ((f2Vec n).carrier × (f2Vec n).carrier))
    (p1 p2 q : Fin n)
    (hrow : ∀ pair ∈ l, pair.1 p1 = pair.1 p2) :
    l.foldr (fun pair acc => xor (and (pair.1 p1) (pair.2 q)) acc) false =
      l.foldr (fun pair acc => xor (and (pair.1 p2) (pair.2 q)) acc) false := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons]
    have ha : a.1 p1 = a.1 p2 := hrow a (by simp)
    have hr : ∀ pair ∈ rest, pair.1 p1 = pair.1 p2 := fun pair hp => hrow pair (by simp [hp])
    rw [ha, ih hr]

private theorem part3_counterexample :
    ∃ S : CoalgInvSys f2Ring,
      (∀ i d y, ∃ x, ((S.step i).degMap d).toFun x = y) ∧
      (∃ ω : (invLimMod S 2).carrier,
        ∀ t : (modTensor (invLimMod S 1) (invLimMod S 1)).carrier,
          tensorLimCmp S 1 1 t ≠ invLimComulRaw S 1 1 ω) ∧
      (LimCoalgStruct S → False) := by
  refine ⟨f2InvSys, ?_, ?_⟩
  · intro i d y
    cases d with
    | zero => exact ⟨y, rfl⟩
    | succ d =>
      cases d with
      | zero => exact f2Restrict_surj (Nat.mul_le_mul_left 2 (Nat.le_succ i)) y
      | succ d =>
        cases d with
        | zero => exact f2Restrict_surj (Nat.le_succ i) y
        | succ d => exact ⟨y, rfl⟩
  · let ω : (invLimMod f2InvSys 2).carrier := ⟨fun _ _ => true, fun _ => rfl⟩
    have hnotIm : ∀ t : (modTensor (invLimMod f2InvSys 1) (invLimMod f2InvSys 1)).carrier,
        tensorLimCmp f2InvSys 1 1 t ≠ invLimComulRaw f2InvSys 1 1 ω := by
      intro t
      revert t
      refine Quot.ind (fun l hEq => ?_)
      let m := l.length
      let N := 2 ^ m + 1
      have hlen : 2 ^ m < (List.range N).length := by
        rw [List.length_range]
        exact Nat.lt_succ_self (2 ^ m)
      have hnd : List.Nodup (List.range N) := List.nodup_range
      let f : Nat → Fin m → Bool := fun p r =>
        if hp : 2 * p < 2 * N then
          ((l.get r).1.1 N) ⟨2 * p, hp⟩
        else
          false
      rcases bool_tuple_pigeonhole m (List.range N) f hlen hnd with ⟨p1, p2, hp1, hp2, hne, hrow⟩
      have hp1lt : p1 < N := List.mem_range.mp hp1
      have hp2lt : p2 < N := List.mem_range.mp hp2
      have h2p1 : 2 * p1 < 2 * N := Nat.mul_lt_mul_of_pos_left hp1lt (Nat.zero_lt_succ 1)
      have h2p2 : 2 * p2 < 2 * N := Nat.mul_lt_mul_of_pos_left hp2lt (Nat.zero_lt_succ 1)
      have h2p1_odd : 2 * p1 + 1 < 2 * N := by
        have h1 : 2 * (p1 + 1) ≤ 2 * N := Nat.mul_le_mul_left 2 hp1lt
        have h2 : 2 * p1 + 2 ≤ 2 * N := by simpa [Nat.mul_add] using h1
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * p1 + 1)) h2
      have hAtN := congrFun (congrArg Subtype.val hEq) N
      have hEval1 := congrArg (evalTensorAt ⟨2 * p1, h2p1⟩ ⟨2 * p1 + 1, h2p1_odd⟩) hAtN
      have hEval2 := congrArg (evalTensorAt ⟨2 * p2, h2p2⟩ ⟨2 * p1 + 1, h2p1_odd⟩) hAtN
      have hSame :
          evalTensorAt ⟨2 * p1, h2p1⟩ ⟨2 * p1 + 1, h2p1_odd⟩
            ((tensorLimCmp f2InvSys 1 1 (Quot.mk _ l)).1 N) =
          evalTensorAt ⟨2 * p2, h2p2⟩ ⟨2 * p1 + 1, h2p1_odd⟩
            ((tensorLimCmp f2InvSys 1 1 (Quot.mk _ l)).1 N) := by
        apply eval_list_eq_of_row_eq
        intro pair hmem
        rcases List.mem_map.mp hmem with ⟨orig, horig, hpair⟩
        rcases List.mem_iff_get.mp horig with ⟨idx, hidx⟩
        rw [← hpair, ← hidx]
        have hr := hrow idx
        simp only [f, dif_pos h2p1, dif_pos h2p2] at hr
        exact hr
      rw [hEval1, hEval2] at hSame
      change evalTensorAt ⟨2 * p1, h2p1⟩ ⟨2 * p1 + 1, h2p1_odd⟩
          (Quot.mk _ (sympTerms N (fun _ => true) N (Nat.le_refl N))) =
        evalTensorAt ⟨2 * p2, h2p2⟩ ⟨2 * p1 + 1, h2p1_odd⟩
          (Quot.mk _ (sympTerms N (fun _ => true) N (Nat.le_refl N))) at hSame
      rw [evalTensorAt_sympTerms N N (Nat.le_refl N) p1 p1 h2p1 h2p1_odd,
        evalTensorAt_sympTerms N N (Nat.le_refl N) p2 p1 h2p2 h2p1_odd] at hSame
      have htrue : decide (p1 = p1 ∧ p1 < N) = true := by simp [hp1lt]
      have hfalse : decide (p2 = p1 ∧ p2 < N) = false := by
        have : ¬ (p2 = p1 ∧ p2 < N) := fun h => hne h.1.symm
        simp [this]
      rw [htrue, hfalse] at hSame
      cases hSame
    refine ⟨⟨ω, hnotIm⟩, ?_⟩
    intro L
    have hEq : tensorLimCmp f2InvSys 1 1 ((L.comul 1 1).toFun ω) = invLimComulRaw f2InvSys 1 1 ω := by
      apply Subtype.ext
      funext i
      exact L.compat_comul i 1 1 ω
    exact hnotIm ((L.comul 1 1).toFun ω) hEq

end Mo460734Proof

theorem OMA.solution : type_of% @OMA.S_mo_460734.main :=
  ⟨Mo460734Proof.part1_universal,
   Mo460734Proof.part2_stabilization,
   Mo460734Proof.part3_counterexample⟩
