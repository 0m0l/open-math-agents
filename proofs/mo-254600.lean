import OMAStatements.S_mo_254600

namespace OMA_mo_254600_Proof

open OMA.S_mo_254600

universe u

-- ============================================================================
-- Section 1: Universal Coend = Diagonal in sSet
-- ============================================================================

private theorem simplexHom_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

private def diagIsCoend (X : BisimplicialSet.{u}) : IsCoend X X.diag where
  cowedge :=
    { leg := fun n =>
        { app := fun k p => X.hmap p.1.down p.2
          nat := fun {m k} θ p => by
            dsimp [SSetProd, StdSimplexU, BisimplicialSet.slice, BisimplicialSet.diag]
            rw [X.hv_comm, X.hmap_comp] }
      dinat := fun {m n k} θ σ x => by
        dsimp
        rw [X.hmap_comp] }
  desc := fun {Z} ω =>
    { app := fun k x => (ω.leg k).app k (ULift.up (SimplexHom.id k), x)
      nat := fun {m k} θ x => by
        dsimp [BisimplicialSet.diag]
        have h1 := (ω.dinat θ (SimplexHom.id m) (X.vmap θ x)).symm
        have h2 := (ω.leg k).nat θ (ULift.up (SimplexHom.id k), x)
        dsimp [SSetProd, StdSimplexU, BisimplicialSet.slice] at h2
        have hhv : X.hmap θ (X.vmap θ x) = X.vmap θ (X.hmap θ x) := X.hv_comm θ θ x
        exact (congrArg (fun y => (ω.leg m).app m (ULift.up (SimplexHom.id m), y)) hhv.symm).trans
          (h1.trans h2) }
  desc_leg := fun {Z} ω n k σ x => by
    dsimp
    have h := (ω.dinat σ (SimplexHom.id k) x).symm
    exact h
  uniq := fun {Z} ω u hu k c => by
    have h1 := hu k k (SimplexHom.id k) c
    dsimp at h1
    exact (congrArg (u.app k) (X.hmap_id c).symm).trans h1

private def discreteIsCoend (B : SSet.{u}) : IsCoend (discreteVertical B) B where
  cowedge :=
    { leg := fun n =>
        { app := fun k p => B.map p.1.down p.2
          nat := fun {m k} θ p => by
            dsimp [SSetProd, StdSimplexU, BisimplicialSet.slice, discreteVertical]
            rw [B.map_comp] }
      dinat := fun {m n k} θ σ x => B.map_comp θ σ x }
  desc := fun {Z} ω =>
    { app := fun k x => (ω.leg k).app k (ULift.up (SimplexHom.id k), x)
      nat := fun {m k} θ x => by
        have h1 := ω.dinat θ (SimplexHom.id m) x
        dsimp [discreteVertical] at h1
        have h2 := (ω.leg k).nat θ (ULift.up (SimplexHom.id k), x)
        dsimp [SSetProd, StdSimplexU, BisimplicialSet.slice, discreteVertical] at h2
        have hcomp : SimplexHom.comp θ (SimplexHom.id m) = SimplexHom.comp (SimplexHom.id k) θ := rfl
        rw [hcomp] at h1
        exact h1.symm.trans h2 }
  desc_leg := fun {Z} ω n k σ x => (ω.dinat σ (SimplexHom.id k) x).symm
  uniq := fun {Z} ω u hu k c => by
    have h1 := hu k k (SimplexHom.id k) c
    dsimp at h1
    rw [B.map_id] at h1
    exact h1

-- ============================================================================
-- Section 2: Bar Simplex Composition Algebra and BarSSet
-- ============================================================================

private theorem barSimplex_ext {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    {s t : BarSimplex A A0 B0 n}
    (hobjs : s.objs = t.objs)
    (hhead : HEq s.head t.head)
    (hstep : ∀ i : Fin n, HEq (s.step i) (t.step i))
    (htail : HEq s.tail t.tail) : s = t := by
  cases s with
  | mk os hs ss ts =>
    cases t with
    | mk ot ht st tt =>
      dsimp at hobjs hhead hstep htail
      subst hobjs
      have h1 : hs = ht := eq_of_heq hhead
      have h2 : ss = st := funext fun i => eq_of_heq (hstep i)
      have h3 : ts = tt := eq_of_heq htail
      subst h1; subst h2; subst h3; rfl

private theorem barChainComp_cast {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) {d1 d2 : Nat} (hd : d1 = d2) (i : Nat)
    (h1 : i + d1 ≤ n) (h2 : i + d2 ≤ n) :
    HEq (barChainComp s d1 i h1) (barChainComp s d2 i h2) := by
  subst hd; rfl

private theorem barSeg_eqRec_heq {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a : Fin (n + 1)) (k : Nat) (hk : a.val + k ≤ n)
    (b : Fin (n + 1)) (hfin : (⟨a.val + k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = b) :
    HEq (hfin ▸ barChainComp s k a.val hk) (barChainComp s k a.val hk) := by
  subst hfin; rfl

private theorem barChainComp_cast_i {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (d : Nat) {i1 i2 : Nat} (hi : i1 = i2)
    (h1 : i1 + d ≤ n) (h2 : i2 + d ≤ n) :
    HEq (barChainComp s d i1 h1) (barChainComp s d i2 h2) := by
  subst hi; rfl

private theorem barStep_heq {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) {i j : Fin n} (h : i = j) :
    HEq (s.step i) (s.step j) := by
  subst h; rfl

private theorem barSeg_eq_barChainComp {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (d : Nat) (hd : a.val + d = b.val) (hle : a.val + d ≤ n) :
    HEq (barSeg s a b hab) (barChainComp s d a.val hle) := by
  have hd' : b.val - a.val = d := by omega
  unfold barSeg
  dsimp only
  exact (barSeg_eqRec_heq s a (b.val - a.val) _ b _).trans (barChainComp_cast s hd' a.val _ hle)

private theorem barSeg_self {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a : Fin (n + 1)) (h : a.val ≤ a.val) :
    barSeg s a a h = A.id (s.objs a) := by
  have h0 : a.val + 0 = a.val := Nat.add_zero a.val
  have hle : a.val + 0 ≤ n := Nat.le_of_lt_succ a.isLt
  have heq := barSeg_eq_barChainComp s a a h 0 h0 hle
  exact eq_of_heq heq

private theorem barSeg_step {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (i : Fin n) :
    barSeg s i.castSucc i.succ (Nat.le_succ i.val) = s.step i := by
  have h1 : i.val + 1 = i.succ.val := rfl
  have hle : i.val + 1 ≤ n := i.isLt
  have heq := barSeg_eq_barChainComp s i.castSucc i.succ (Nat.le_succ i.val) 1 h1 hle
  exact eq_of_heq (heq.trans (heq_of_eq (A.comp_id (s.step i))))

private theorem barChainComp_add {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (d1 : Nat) :
    ∀ (d2 i : Nat) (h1 : i + d1 ≤ n) (h2 : (i + d1) + d2 ≤ n) (h12 : i + (d1 + d2) ≤ n),
      HEq (A.comp (barChainComp s d2 (i + d1) h2) (barChainComp s d1 i h1))
          (barChainComp s (d1 + d2) i h12)
  | 0, i, h1, _, h12 => by
    change HEq (A.comp (A.id _) (barChainComp s d1 i h1)) (barChainComp s (d1 + 0) i h12)
    rw [A.id_comp]
    rfl
  | d2 + 1, i, h1, h2, h12 => by
    have hprev2 : (i + d1) + d2 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2
    have hprev12 : i + (d1 + d2) < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h12
    have ih := barChainComp_add s d1 d2 i h1 (Nat.le_of_lt hprev2) (Nat.le_of_lt hprev12)
    have hidx : (⟨(i + d1) + d2, hprev2⟩ : Fin n) = ⟨i + (d1 + d2), hprev12⟩ :=
      Fin.ext (Nat.add_assoc i d1 d2)
    change HEq
      (A.comp (A.comp (s.step ⟨(i + d1) + d2, hprev2⟩) (barChainComp s d2 (i + d1) (Nat.le_of_lt hprev2)))
        (barChainComp s d1 i h1))
      (A.comp (s.step ⟨i + (d1 + d2), hprev12⟩) (barChainComp s (d1 + d2) i (Nat.le_of_lt hprev12)))
    rw [← A.comp_assoc]
    have hcomp_eq : ∀ {X Y Z Y' Z' : A.Obj} (f : A.Hom Y Z) (f' : A.Hom Y' Z')
        (g : A.Hom X Y) (g' : A.Hom X Y'),
        Y = Y' → Z = Z' → HEq f f' → HEq g g' → HEq (A.comp f g) (A.comp f' g') := by
      intro X Y Z Y' Z' f f' g g' hY hZ hf hg
      subst hY; subst hZ
      rw [eq_of_heq hf, eq_of_heq hg]
    apply hcomp_eq
    · exact congrArg s.objs (Fin.ext (Nat.add_assoc i d1 d2))
    · exact congrArg s.objs (Fin.ext (by dsimp [Fin.succ]; omega))
    · exact barStep_heq s hidx
    · exact ih

private theorem barSeg_trans {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a b c : Fin (n + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    A.comp (barSeg s b c hbc) (barSeg s a b hab) = barSeg s a c (Nat.le_trans hab hbc) := by
  have h1 : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have h2 : b.val + (c.val - b.val) = c.val := Nat.add_sub_of_le hbc
  have h12 : a.val + ((b.val - a.val) + (c.val - b.val)) = c.val := by omega
  have hle1 : a.val + (b.val - a.val) ≤ n := by omega
  have hle2 : (a.val + (b.val - a.val)) + (c.val - b.val) ≤ n := by omega
  have hle12 : a.val + ((b.val - a.val) + (c.val - b.val)) ≤ n := by omega
  have heq_ab := barSeg_eq_barChainComp s a b hab (b.val - a.val) h1 hle1
  have heq_bc : HEq (barSeg s b c hbc) (barChainComp s (c.val - b.val) (a.val + (b.val - a.val)) hle2) :=
    (barSeg_eq_barChainComp s b c hbc (c.val - b.val) h2 (by omega)).trans
      (barChainComp_cast_i s (c.val - b.val) h1.symm _ hle2)
  have heq_ac := barSeg_eq_barChainComp s a c (Nat.le_trans hab hbc)
    ((b.val - a.val) + (c.val - b.val)) h12 hle12
  have hadd := barChainComp_add s (b.val - a.val) (c.val - b.val) a.val hle1 hle2 hle12
  have hcomp_eq : ∀ {X Y Z Y' Z' : A.Obj} (f : A.Hom Y Z) (f' : A.Hom Y' Z')
      (g : A.Hom X Y) (g' : A.Hom X Y'),
      Y = Y' → Z = Z' → HEq f f' → HEq g g' → HEq (A.comp f g) (A.comp f' g') := by
    intro X Y Z Y' Z' f f' g g' hY hZ hf hg
    subst hY; subst hZ
    rw [eq_of_heq hf, eq_of_heq hg]
  have hL : HEq (A.comp (barSeg s b c hbc) (barSeg s a b hab))
      (A.comp (barChainComp s (c.val - b.val) (a.val + (b.val - a.val)) hle2)
        (barChainComp s (b.val - a.val) a.val hle1)) :=
    hcomp_eq _ _ _ _ (congrArg s.objs (Fin.ext h1.symm)) (congrArg s.objs (Fin.ext (by dsimp; omega))) heq_bc heq_ab
  exact eq_of_heq (hL.trans (hadd.trans heq_ac.symm))

private theorem barSeg_barMap_aux {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) :
    ∀ (d : Nat) (a b : Fin (m + 1)) (hab : a.val ≤ b.val), b.val - a.val = d →
      barSeg (barMap θ s) a b hab = barSeg s (θ.toFun a) (θ.toFun b) (θ.mono hab)
  | 0, a, b, hab, hd => by
    have hEq : a = b := Fin.ext (by omega)
    subst hEq
    rw [barSeg_self, barSeg_self]; rfl
  | d + 1, a, b, hab, hd => by
    obtain ⟨b', hb'_succ⟩ : ∃ b' : Fin m, b'.succ = b :=
      ⟨⟨b.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    subst hb'_succ
    have hab' : a.val ≤ b'.castSucc.val := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have hd' : b'.castSucc.val - a.val = d := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have ih := barSeg_barMap_aux θ s d a b'.castSucc hab' hd'
    rw [← barSeg_trans (barMap θ s) a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)]
    rw [ih, barSeg_step]
    dsimp [barMap]
    exact barSeg_trans s (θ.toFun a) (θ.toFun b'.castSucc) (θ.toFun b'.succ)
      (θ.mono hab') (θ.mono (Nat.le_succ b'.val))

private theorem barSeg_barMap {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) (a b : Fin (m + 1)) (hab : a.val ≤ b.val) :
    barSeg (barMap θ s) a b hab = barSeg s (θ.toFun a) (θ.toFun b) (θ.mono hab) :=
  barSeg_barMap_aux θ s (b.val - a.val) a b hab rfl

private theorem barMap_id {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) : barMap (SimplexHom.id n) s = s := by
  apply barSimplex_ext
  · rfl
  · exact heq_of_eq ((congrArg (fun g => A.comp g s.head) (barSeg_self s ⟨0, Nat.zero_lt_succ n⟩ (Nat.zero_le _))).trans (A.id_comp s.head))
  · intro i
    exact heq_of_eq (barSeg_step s i)
  · exact heq_of_eq ((congrArg (A.comp s.tail) (barSeg_self s ⟨n, Nat.lt_succ_self n⟩ (Nat.le_refl _))).trans (A.comp_id s.tail))

private theorem barMap_comp {A : SmallCat.{u}} {A0 B0 : A.Obj} {k m n : Nat}
    (g : SimplexHom m n) (f : SimplexHom k m) (s : BarSimplex A A0 B0 n) :
    barMap (SimplexHom.comp g f) s = barMap f (barMap g s) := by
  apply barSimplex_ext
  · rfl
  · refine heq_of_eq ?_
    change A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ k⟩)) (Nat.zero_le _)) s.head =
      A.comp (barSeg (barMap g s) ⟨0, Nat.zero_lt_succ m⟩ (f.toFun ⟨0, Nat.zero_lt_succ k⟩) (Nat.zero_le _))
        (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (g.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head)
    rw [barSeg_barMap g s ⟨0, Nat.zero_lt_succ m⟩ (f.toFun ⟨0, Nat.zero_lt_succ k⟩) (Nat.zero_le _)]
    exact ((A.comp_assoc _ _ _).trans (congrArg (fun h => A.comp h s.head) (barSeg_trans s _ _ _ _ _))).symm
  · intro i
    exact heq_of_eq (barSeg_barMap g s (f.toFun i.castSucc) (f.toFun i.succ) (f.mono (Nat.le_succ i.val))).symm
  · refine heq_of_eq ?_
    change A.comp s.tail (barSeg s (g.toFun (f.toFun ⟨k, Nat.lt_succ_self k⟩)) ⟨n, Nat.lt_succ_self n⟩
      (Nat.le_of_lt_succ (g.toFun (f.toFun ⟨k, Nat.lt_succ_self k⟩)).isLt)) =
      A.comp (A.comp s.tail (barSeg s (g.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
        (Nat.le_of_lt_succ (g.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
        (barSeg (barMap g s) (f.toFun ⟨k, Nat.lt_succ_self k⟩) ⟨m, Nat.lt_succ_self m⟩
          (Nat.le_of_lt_succ (f.toFun ⟨k, Nat.lt_succ_self k⟩).isLt))
    rw [barSeg_barMap g s (f.toFun ⟨k, Nat.lt_succ_self k⟩) ⟨m, Nat.lt_succ_self m⟩
      (Nat.le_of_lt_succ (f.toFun ⟨k, Nat.lt_succ_self k⟩).isLt)]
    exact ((A.comp_assoc _ _ _).symm.trans (congrArg (A.comp s.tail) (barSeg_trans s _ _ _ _ _))).symm

private theorem barTotalComp_barMap {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) :
    barTotalComp (barMap θ s) = barTotalComp s := by
  dsimp only [barTotalComp]
  rw [barSeg_barMap θ s ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ (Nat.zero_le _)]
  dsimp only [barMap]
  have h1 : A.comp (barSeg s (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (θ.toFun ⟨m, Nat.lt_succ_self m⟩)
      (θ.mono (Nat.zero_le _)))
      (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head) =
      A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨m, Nat.lt_succ_self m⟩) (Nat.zero_le _)) s.head :=
    (A.comp_assoc _ _ _).trans (congrArg (fun g => A.comp g s.head) (barSeg_trans s _ _ _ _ _))
  rw [h1]
  have h2 : A.comp (A.comp s.tail (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
      (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
      (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨m, Nat.lt_succ_self m⟩) (Nat.zero_le _)) s.head) =
      A.comp s.tail (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le _)) s.head) := by
    rw [← A.comp_assoc s.tail, A.comp_assoc (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) _ _), barSeg_trans]
  exact h2

private def BarSSet (A : SmallCat.{u}) (A0 B0 : A.Obj) : SSet.{u} where
  obj := BarSimplex A A0 B0
  map := barMap
  map_id := barMap_id
  map_comp := barMap_comp

-- ============================================================================
-- Section 3: Strong Deformation Retraction BarSSet A A0 B0 -> ConstSSet (A.Hom A0 B0)
-- ============================================================================

private def barConstSimplex {A : SmallCat.{u}} {A0 B0 : A.Obj} (n : Nat) (f : A.Hom A0 B0) :
    BarSimplex A A0 B0 n where
  objs := fun _ => A0
  head := A.id A0
  step := fun _ => A.id A0
  tail := f

private theorem barSeg_const_aux {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (f : A.Hom A0 B0) :
    ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a.val ≤ b.val), b.val - a.val = d →
      barSeg (barConstSimplex (A0 := A0) n f) a b hab = A.id A0
  | 0, a, b, hab, hd => by
    have hEq : a = b := Fin.ext (by omega)
    subst hEq; exact barSeg_self _ _ _
  | d + 1, a, b, hab, hd => by
    obtain ⟨b', hb'_succ⟩ : ∃ b' : Fin n, b'.succ = b :=
      ⟨⟨b.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    subst hb'_succ
    have hab' : a.val ≤ b'.castSucc.val := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have hd' : b'.castSucc.val - a.val = d := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have ih := barSeg_const_aux f d a b'.castSucc hab' hd'
    rw [← barSeg_trans _ a b'.castSucc b'.succ hab' (Nat.le_succ b'.val), ih, barSeg_step]
    exact A.id_comp (A.id A0)

private theorem barSeg_const {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (f : A.Hom A0 B0) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    barSeg (barConstSimplex (A0 := A0) n f) a b hab = A.id A0 :=
  barSeg_const_aux f (b.val - a.val) a b hab rfl

private def barRetract (A : SmallCat.{u}) (A0 B0 : A.Obj) :
    SSetHom (BarSSet A A0 B0) (ConstSSet (A.Hom A0 B0)) where
  app := fun _ s => barTotalComp s
  nat := fun θ s => barTotalComp_barMap θ s

private def barSection (A : SmallCat.{u}) (A0 B0 : A.Obj) :
    SSetHom (ConstSSet (A.Hom A0 B0)) (BarSSet A A0 B0) where
  app := fun n f => barConstSimplex n f
  nat := fun {m n} θ f => by
    dsimp [ConstSSet, BarSSet]
    apply barSimplex_ext
    · rfl
    · exact heq_of_eq (((congrArg (fun g => A.comp g (A.id A0))
        (barSeg_const f _ _ _)).trans (A.id_comp (A.id A0))).symm)
    · intro i
      exact heq_of_eq (barSeg_const f (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val))).symm
    · exact heq_of_eq (((congrArg (A.comp f) (barSeg_const f _ _ _)).trans (A.comp_id f)).symm)

private theorem barRetract_section (A : SmallCat.{u}) (A0 B0 : A.Obj) (n : Nat) (f : A.Hom A0 B0) :
    (barRetract A A0 B0).app n ((barSection A A0 B0).app n f) = f :=
  (congrArg (A.comp f) ((congrArg (fun g => A.comp g (A.id A0))
    (barSeg_const f _ _ _)).trans (A.id_comp (A.id A0)))).trans (A.comp_id f)

-- Simplicial contracting homotopy H : BarSSet A A0 B0 x Delta[1] -> BarSSet A A0 B0
private def htObj {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (i : Fin (n + 1)) : A.Obj :=
  if (α.toFun i).val = 0 then A0 else s.objs i

private def htStep {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    A.Hom (htObj s α a) (htObj s α b) := by
  unfold htObj
  split
  · split
    · exact A.id A0
    · exact A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _)) s.head
  · rename_i ha
    split
    · rename_i hb
      have hle : (α.toFun a).val ≤ (α.toFun b).val := α.mono hab
      omega
    · exact barSeg s a b hab

private theorem htObj_zero {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) {i : Fin (n + 1)}
    (h : (α.toFun i).val = 0) : htObj s α i = A0 := by
  unfold htObj; rw [if_pos h]

private theorem htObj_ne {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) {i : Fin (n + 1)}
    (h : (α.toFun i).val ≠ 0) : htObj s α i = s.objs i := by
  unfold htObj; rw [if_neg h]

private theorem decidable_rec_pos {P : Prop} {motive : Decidable P → Sort _}
    (fF : ∀ h : ¬P, motive (isFalse h)) (fT : ∀ h : P, motive (isTrue h))
    (d : Decidable P) (h : P) :
    HEq (@Decidable.rec P motive fF fT d) (fT h) := by
  cases d with
  | isFalse hne => exact absurd h hne
  | isTrue _ => rfl

private theorem decidable_rec_neg {P : Prop} {motive : Decidable P → Sort _}
    (fF : ∀ h : ¬P, motive (isFalse h)) (fT : ∀ h : P, motive (isTrue h))
    (d : Decidable P) (h : ¬P) :
    HEq (@Decidable.rec P motive fF fT d) (fF h) := by
  cases d with
  | isFalse _ => rfl
  | isTrue heq => exact absurd heq h

private theorem eq_mpr_heq {α β : Sort _} (h : α = β) (x : β) : HEq (h.mpr x) x := by
  subst h; rfl

private theorem htStep_zz {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (ha : (α.toFun a).val = 0) (hb : (α.toFun b).val = 0) :
    HEq (htStep s α a b hab) (A.id A0) := by
  dsimp [htStep, htObj]
  apply HEq.trans (decidable_rec_pos _ _ _ ha)
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (decidable_rec_pos _ _ _ hb)
  exact cast_heq _ _

private theorem htStep_zn {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (ha : (α.toFun a).val = 0) (hb : (α.toFun b).val ≠ 0) :
    HEq (htStep s α a b hab) (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _)) s.head) := by
  dsimp [htStep, htObj]
  apply HEq.trans (decidable_rec_pos _ _ _ ha)
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (decidable_rec_neg _ _ _ hb)
  exact cast_heq _ _

private theorem htStep_nn {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (ha : (α.toFun a).val ≠ 0) (hb : (α.toFun b).val ≠ 0) :
    HEq (htStep s α a b hab) (barSeg s a b hab) := by
  dsimp [htStep, htObj]
  apply HEq.trans (decidable_rec_neg _ _ _ ha)
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (decidable_rec_neg _ _ _ hb)
  exact cast_heq _ _

private theorem comp_heq {A : SmallCat.{u}} {X X' Y Y' Z Z' : A.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {g : A.Hom Y Z} {g' : A.Hom Y' Z'} {f : A.Hom X Y} {f' : A.Hom X' Y'}
    (hg : HEq g g') (hf : HEq f f') :
    HEq (A.comp g f) (A.comp g' f') := by
  subst hX; subst hY; subst hZ; cases eq_of_heq hg; cases eq_of_heq hf; rfl

private theorem id_heq {A : SmallCat.{u}} {X X' : A.Obj} (h : X = X') :
    HEq (A.id X) (A.id X') := by
  subst h; rfl

private theorem htStep_self {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a : Fin (n + 1)) (h : a.val ≤ a.val) :
    htStep s α a a h = A.id (htObj s α a) := by
  match Nat.decEq (α.toFun a).val 0 with
  | isTrue ha =>
    exact eq_of_heq ((htStep_zz s α a a h ha ha).trans (id_heq (htObj_zero s α ha).symm))
  | isFalse ha =>
    exact eq_of_heq ((htStep_nn s α a a h ha ha).trans
      ((heq_of_eq (barSeg_self s a h)).trans (id_heq (htObj_ne s α ha).symm)))

private theorem htStep_trans {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b c : Fin (n + 1))
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    A.comp (htStep s α b c hbc) (htStep s α a b hab) = htStep s α a c (Nat.le_trans hab hbc) := by
  match Nat.decEq (α.toFun a).val 0, Nat.decEq (α.toFun b).val 0, Nat.decEq (α.toFun c).val 0 with
  | isTrue ha, isTrue hb, isTrue hc =>
    have hL := comp_heq (htObj_zero s α ha) (htObj_zero s α hb) (htObj_zero s α hc)
      (htStep_zz s α b c hbc hb hc) (htStep_zz s α a b hab ha hb)
    have hR := htStep_zz s α a c (Nat.le_trans hab hbc) ha hc
    exact eq_of_heq (hL.trans ((heq_of_eq (A.id_comp (A.id A0))).trans hR.symm))
  | isTrue ha, isTrue hb, isFalse hc =>
    have hL := comp_heq (htObj_zero s α ha) (htObj_zero s α hb) (htObj_ne s α hc)
      (htStep_zn s α b c hbc hb hc) (htStep_zz s α a b hab ha hb)
    have hR := htStep_zn s α a c (Nat.le_trans hab hbc) ha hc
    exact eq_of_heq (hL.trans ((heq_of_eq (A.comp_id _)).trans hR.symm))
  | isTrue ha, isFalse hb, isTrue hc =>
    have hle : (α.toFun b).val ≤ (α.toFun c).val := α.mono hbc; omega
  | isTrue ha, isFalse hb, isFalse hc =>
    have hL := comp_heq (htObj_zero s α ha) (htObj_ne s α hb) (htObj_ne s α hc)
      (htStep_nn s α b c hbc hb hc) (htStep_zn s α a b hab ha hb)
    have hR := htStep_zn s α a c (Nat.le_trans hab hbc) ha hc
    have hEq : A.comp (barSeg s b c hbc) (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _)) s.head) =
        A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ c (Nat.zero_le _)) s.head := by
      rw [A.comp_assoc, barSeg_trans]
    exact eq_of_heq (hL.trans ((heq_of_eq hEq).trans hR.symm))
  | isFalse ha, isTrue hb, _ =>
    have hle : (α.toFun a).val ≤ (α.toFun b).val := α.mono hab; omega
  | isFalse ha, isFalse hb, isTrue hc =>
    have hle : (α.toFun b).val ≤ (α.toFun c).val := α.mono hbc; omega
  | isFalse ha, isFalse hb, isFalse hc =>
    have hL := comp_heq (htObj_ne s α ha) (htObj_ne s α hb) (htObj_ne s α hc)
      (htStep_nn s α b c hbc hb hc) (htStep_nn s α a b hab ha hb)
    have hR := htStep_nn s α a c (Nat.le_trans hab hbc) ha hc
    exact eq_of_heq (hL.trans ((heq_of_eq (barSeg_trans s a b c hab hbc)).trans hR.symm))

private def barHomotopyApp {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) : BarSimplex A A0 B0 n where
  objs := htObj s α
  head := by
    unfold htObj
    split
    · exact A.id A0
    · exact s.head
  step := fun i => htStep s α i.castSucc i.succ (Nat.le_succ i.val)
  tail := by
    unfold htObj
    split
    · exact barTotalComp s
    · exact s.tail

private theorem barSeg_homotopy_aux {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) :
    ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a.val ≤ b.val), b.val - a.val = d →
      barSeg (barHomotopyApp s α) a b hab = htStep s α a b hab
  | 0, a, b, hab, hd => by
    have hEq : a = b := Fin.ext (by omega)
    subst hEq
    rw [barSeg_self, htStep_self]
    rfl
  | d + 1, a, b, hab, hd => by
    obtain ⟨b', hb'_succ⟩ : ∃ b' : Fin n, b'.succ = b :=
      ⟨⟨b.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    subst hb'_succ
    have hab' : a.val ≤ b'.castSucc.val := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have hd' : b'.castSucc.val - a.val = d := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have ih := barSeg_homotopy_aux s α d a b'.castSucc hab' hd'
    rw [← barSeg_trans (barHomotopyApp s α) a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)]
    rw [ih, barSeg_step]
    exact htStep_trans s α a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)

private theorem barSeg_homotopy {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    barSeg (barHomotopyApp s α) a b hab = htStep s α a b hab :=
  barSeg_homotopy_aux s α (b.val - a.val) a b hab rfl

private theorem barHomotopyApp_head_zero {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1)
    (h : (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val = 0) :
    HEq (barHomotopyApp s α).head (A.id A0) := by
  dsimp [barHomotopyApp, htObj]
  exact (decidable_rec_pos _ _ _ h).trans (eq_mpr_heq _ _)

private theorem barHomotopyApp_head_ne {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1)
    (h : (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val ≠ 0) :
    HEq (barHomotopyApp s α).head s.head := by
  dsimp [barHomotopyApp, htObj]
  exact (decidable_rec_neg _ _ _ h).trans (eq_mpr_heq _ _)

private theorem barHomotopyApp_tail_zero {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1)
    (h : (α.toFun ⟨n, Nat.lt_succ_self n⟩).val = 0) :
    HEq (barHomotopyApp s α).tail (barTotalComp s) := by
  dsimp [barHomotopyApp, htObj]
  exact (decidable_rec_pos _ _ _ h).trans (cast_heq _ _)

private theorem barHomotopyApp_tail_ne {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1)
    (h : (α.toFun ⟨n, Nat.lt_succ_self n⟩).val ≠ 0) :
    HEq (barHomotopyApp s α).tail s.tail := by
  dsimp [barHomotopyApp, htObj]
  exact (decidable_rec_neg _ _ _ h).trans (cast_heq _ _)

private theorem barHomotopy_nat {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) :
    barHomotopyApp (barMap θ s) (SimplexHom.comp α θ) = barMap θ (barHomotopyApp s α) := by
  apply barSimplex_ext
  · funext i; rfl
  · change HEq (barHomotopyApp (barMap θ s) (SimplexHom.comp α θ)).head
      (A.comp (barSeg (barHomotopyApp s α) ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _))
        (barHomotopyApp s α).head)
    rw [barSeg_homotopy]
    match Nat.decEq (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val 0,
          Nat.decEq (α.toFun (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)).val 0 with
    | isTrue h0, isTrue hθ0 =>
      have hL := barHomotopyApp_head_zero (barMap θ s) (SimplexHom.comp α θ) hθ0
      have hR := comp_heq rfl (htObj_zero s α h0) (htObj_zero s α hθ0)
        (htStep_zz s α ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _) h0 hθ0)
        (barHomotopyApp_head_zero s α h0)
      exact hL.trans ((heq_of_eq (A.id_comp (A.id A0)).symm).trans hR.symm)
    | isTrue h0, isFalse hθ0 =>
      have hL := barHomotopyApp_head_ne (barMap θ s) (SimplexHom.comp α θ) hθ0
      have hR := comp_heq rfl (htObj_zero s α h0) (htObj_ne s α hθ0)
        (htStep_zn s α ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _) h0 hθ0)
        (barHomotopyApp_head_zero s α h0)
      exact hL.trans ((heq_of_eq (A.comp_id _).symm).trans hR.symm)
    | isFalse h0, isTrue hθ0 =>
      have hle : (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val ≤ (α.toFun (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)).val :=
        α.mono (Nat.zero_le _)
      omega
    | isFalse h0, isFalse hθ0 =>
      have hL := barHomotopyApp_head_ne (barMap θ s) (SimplexHom.comp α θ) hθ0
      have hR := comp_heq rfl (htObj_ne s α h0) (htObj_ne s α hθ0)
        (htStep_nn s α ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _) h0 hθ0)
        (barHomotopyApp_head_ne s α h0)
      exact hL.trans hR.symm
  · intro i
    change HEq (htStep (barMap θ s) (SimplexHom.comp α θ) i.castSucc i.succ (Nat.le_succ i.val))
      (barSeg (barHomotopyApp s α) (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)))
    rw [barSeg_homotopy]
    match Nat.decEq (α.toFun (θ.toFun i.castSucc)).val 0,
          Nat.decEq (α.toFun (θ.toFun i.succ)).val 0 with
    | isTrue ha, isTrue hb =>
      have hL := htStep_zz (barMap θ s) (SimplexHom.comp α θ) i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := htStep_zz s α (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)) ha hb
      exact hL.trans hR.symm
    | isTrue ha, isFalse hb =>
      have hL := htStep_zn (barMap θ s) (SimplexHom.comp α θ) i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := htStep_zn s α (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)) ha hb
      have hEq : A.comp (barSeg (barMap θ s) ⟨0, Nat.zero_lt_succ m⟩ i.succ (Nat.zero_le _)) (barMap θ s).head =
          A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun i.succ) (Nat.zero_le _)) s.head := by
        rw [barSeg_barMap θ s ⟨0, Nat.zero_lt_succ m⟩ i.succ (Nat.zero_le _)]
        dsimp only [barMap]
        exact (A.comp_assoc _ _ _).trans (congrArg (fun g => A.comp g s.head) (barSeg_trans s _ _ _ _ _))
      exact hL.trans ((heq_of_eq hEq).trans hR.symm)
    | isFalse ha, isTrue hb =>
      have hle : (α.toFun (θ.toFun i.castSucc)).val ≤ (α.toFun (θ.toFun i.succ)).val :=
        α.mono (θ.mono (Nat.le_succ i.val))
      omega
    | isFalse ha, isFalse hb =>
      have hL := htStep_nn (barMap θ s) (SimplexHom.comp α θ) i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := htStep_nn s α (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)) ha hb
      exact hL.trans ((heq_of_eq (barSeg_barMap θ s i.castSucc i.succ (Nat.le_succ i.val))).trans hR.symm)
  · change HEq (barHomotopyApp (barMap θ s) (SimplexHom.comp α θ)).tail
      (A.comp (barHomotopyApp s α).tail
        (barSeg (barHomotopyApp s α) (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
    rw [barSeg_homotopy]
    match Nat.decEq (α.toFun (θ.toFun ⟨m, Nat.lt_succ_self m⟩)).val 0,
          Nat.decEq (α.toFun ⟨n, Nat.lt_succ_self n⟩).val 0 with
    | isTrue hθm, isTrue hn =>
      have hL := barHomotopyApp_tail_zero (barMap θ s) (SimplexHom.comp α θ) hθm
      have hR := comp_heq (htObj_zero s α hθm) (htObj_zero s α hn) rfl
        (barHomotopyApp_tail_zero s α hn)
        (htStep_zz s α (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt) hθm hn)
      have hEq : barTotalComp (barMap θ s) = A.comp (barTotalComp s) (A.id A0) := by
        rw [barTotalComp_barMap, A.comp_id]
      exact hL.trans ((heq_of_eq hEq).trans hR.symm)
    | isTrue hθm, isFalse hn =>
      have hL := barHomotopyApp_tail_zero (barMap θ s) (SimplexHom.comp α θ) hθm
      have hR := comp_heq (htObj_zero s α hθm) (htObj_ne s α hn) rfl
        (barHomotopyApp_tail_ne s α hn)
        (htStep_zn s α (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt) hθm hn)
      have hEq : barTotalComp (barMap θ s) =
          A.comp s.tail (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le _)) s.head) :=
        barTotalComp_barMap θ s
      exact hL.trans ((heq_of_eq hEq).trans hR.symm)
    | isFalse hθm, isTrue hn =>
      have hle : (α.toFun (θ.toFun ⟨m, Nat.lt_succ_self m⟩)).val ≤
          (α.toFun ⟨n, Nat.lt_succ_self n⟩).val :=
        α.mono (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)
      omega
    | isFalse hθm, isFalse hn =>
      have hL := barHomotopyApp_tail_ne (barMap θ s) (SimplexHom.comp α θ) hθm
      have hR := comp_heq (htObj_ne s α hθm) (htObj_ne s α hn) rfl
        (barHomotopyApp_tail_ne s α hn)
        (htStep_nn s α (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt) hθm hn)
      exact hL.trans hR.symm

private theorem barHomotopy_zero {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) :
    barHomotopyApp s (SimplexHom.const n 1 ⟨0, by decide⟩) = barConstSimplex n (barTotalComp s) := by
  apply barSimplex_ext
  · funext i; simp [barHomotopyApp, barConstSimplex, htObj, SimplexHom.const]
  · simp [barHomotopyApp, barConstSimplex, htObj, SimplexHom.const]; rfl
  · intro i
    simp [barHomotopyApp, barConstSimplex, htStep, htObj, SimplexHom.const]; rfl
  · simp [barHomotopyApp, barConstSimplex, htObj, SimplexHom.const]; rfl

private theorem barHomotopy_one {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) :
    barHomotopyApp s (SimplexHom.const n 1 ⟨1, by decide⟩) = s := by
  apply barSimplex_ext
  · funext i; simp [barHomotopyApp, htObj, SimplexHom.const]
  · simp [barHomotopyApp, htObj, SimplexHom.const]; rfl
  · intro i
    simp [barHomotopyApp, htStep, htObj, SimplexHom.const]
    exact barSeg_step s i
  · simp [barHomotopyApp, htObj, SimplexHom.const]; rfl

private def barDeformationRetract (A : SmallCat.{u}) (A0 B0 : A.Obj) :
    SimplicialDeformationRetract (BarSSet A A0 B0) (ConstSSet (A.Hom A0 B0)) where
  retract := barRetract A A0 B0
  sectionMap := barSection A A0 B0
  retract_section := barRetract_section A A0 B0
  homotopy :=
    { H :=
        { app := fun _ p => barHomotopyApp p.1 p.2.down
          nat := fun θ p => barHomotopy_nat θ p.1 p.2.down }
      at_zero := fun _ s => barHomotopy_zero s
      at_one := fun _ s => barHomotopy_one s }

-- ============================================================================
-- Section 4: Simplicial Category Case (Bisimplicial Bar Object & Diagonal)
-- ============================================================================

private theorem barSeg_simpBarVMap_aux {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a.val ≤ b.val), b.val - a.val = d →
      barSeg (simpBarVMap φ s) a b hab =
        (A.Hom (s.objs a) (s.objs b)).map φ (barSeg s a b hab)
  | 0, a, b, hab, hd => by
    have hEq : a = b := Fin.ext (by omega)
    subst hEq
    rw [barSeg_self (A := A.levelCat l) (simpBarVMap φ s) a hab, barSeg_self (A := A.levelCat k) s a hab]
    exact (A.id_nat φ).symm
  | d + 1, a, b, hab, hd => by
    obtain ⟨b', hb'_succ⟩ : ∃ b' : Fin n, b'.succ = b :=
      ⟨⟨b.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    subst hb'_succ
    have hab' : a.val ≤ b'.castSucc.val := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have hd' : b'.castSucc.val - a.val = d := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have ih := barSeg_simpBarVMap_aux φ s d a b'.castSucc hab' hd'
    rw [← barSeg_trans (simpBarVMap φ s) a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)]
    rw [← barSeg_trans s a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)]
    rw [ih, barSeg_step (A := A.levelCat l) (simpBarVMap φ s) b', barSeg_step (A := A.levelCat k) s b']
    exact (A.comp_nat φ (s.step b') (barSeg s a b'.castSucc hab')).symm

private theorem barSeg_simpBarVMap {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n)
    (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    barSeg (simpBarVMap φ s) a b hab =
      (A.Hom (s.objs a) (s.objs b)).map φ (barSeg s a b hab) :=
  barSeg_simpBarVMap_aux φ s (b.val - a.val) a b hab rfl

private theorem simpBarVMap_id {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n k : Nat}
    (s : BarSimplex (A.levelCat k) A0 B0 n) :
    simpBarVMap (SimplexHom.id k) s = s := by
  apply barSimplex_ext
  · rfl
  · exact heq_of_eq ((A.Hom A0 _).map_id s.head)
  · intro i; exact heq_of_eq ((A.Hom _ _).map_id (s.step i))
  · exact heq_of_eq ((A.Hom _ B0).map_id s.tail)

private theorem simpBarVMap_comp {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n j l k : Nat}
    (g : SimplexHom l k) (f : SimplexHom j l) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    simpBarVMap (SimplexHom.comp g f) s = simpBarVMap f (simpBarVMap g s) := by
  apply barSimplex_ext
  · rfl
  · exact heq_of_eq ((A.Hom A0 _).map_comp g f s.head)
  · intro i; exact heq_of_eq ((A.Hom _ _).map_comp g f (s.step i))
  · exact heq_of_eq ((A.Hom _ B0).map_comp g f s.tail)

private theorem barMap_simpBarVMap_comm {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {m n l k : Nat}
    (θ : SimplexHom m n) (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    barMap θ (simpBarVMap φ s) = simpBarVMap φ (barMap θ s) := by
  apply barSimplex_ext
  · rfl
  · refine heq_of_eq ?_
    change A.comp l (barSeg (simpBarVMap φ s) ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _))
      ((A.Hom A0 (s.objs ⟨0, Nat.zero_lt_succ n⟩)).map φ s.head) =
      (A.Hom A0 (s.objs (θ.toFun ⟨0, Nat.zero_lt_succ m⟩))).map φ
        (A.comp k (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head)
    rw [barSeg_simpBarVMap]
    exact (A.comp_nat φ _ _).symm
  · intro i
    exact heq_of_eq (barSeg_simpBarVMap φ s (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)))
  · refine heq_of_eq ?_
    change A.comp l ((A.Hom (s.objs ⟨n, Nat.lt_succ_self n⟩) B0).map φ s.tail)
      (barSeg (simpBarVMap φ s) (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
        (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)) =
      (A.Hom (s.objs (θ.toFun ⟨m, Nat.lt_succ_self m⟩)) B0).map φ
        (A.comp k s.tail (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
    rw [barSeg_simpBarVMap]
    exact (A.comp_nat φ _ _).symm

private theorem barTotalComp_simpBarVMap {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    barTotalComp (simpBarVMap φ s) = (A.Hom A0 B0).map φ (barTotalComp s) := by
  change A.comp l ((A.Hom (s.objs ⟨n, Nat.lt_succ_self n⟩) B0).map φ s.tail)
    (A.comp l (barSeg (simpBarVMap φ s) ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le _))
      ((A.Hom A0 (s.objs ⟨0, Nat.zero_lt_succ n⟩)).map φ s.head)) =
    (A.Hom A0 B0).map φ
      (A.comp k s.tail (A.comp k (barSeg s ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le _)) s.head))
  rw [barSeg_simpBarVMap]
  exact (congrArg (A.comp l _) (A.comp_nat φ _ _).symm).trans (A.comp_nat φ _ _).symm

private theorem simpHom_map_heq {A : SimplicialCat.{u}} {l k : Nat} (φ : SimplexHom l k)
    {X X' Y Y' : A.Obj} (hX : X = X') (hY : Y = Y')
    {f : (A.Hom X Y).obj k} {f' : (A.Hom X' Y').obj k} (hf : HEq f f') :
    HEq ((A.Hom X Y).map φ f) ((A.Hom X' Y').map φ f') := by
  subst hX; subst hY; cases eq_of_heq hf; rfl

private theorem barHomotopyApp_simpBarVMap {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) (α : SimplexHom n 1) :
    barHomotopyApp (simpBarVMap φ s) α = simpBarVMap φ (barHomotopyApp s α) := by
  apply barSimplex_ext
  · funext i; rfl
  · match Nat.decEq (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val 0 with
    | isTrue h =>
      have hL := barHomotopyApp_head_zero (A := A.levelCat l) (simpBarVMap φ s) α h
      have hR := simpHom_map_heq φ rfl (htObj_zero (A := A.levelCat k) s α h)
        (barHomotopyApp_head_zero (A := A.levelCat k) s α h)
      exact hL.trans ((heq_of_eq (A.id_nat φ).symm).trans hR.symm)
    | isFalse h =>
      have hL := barHomotopyApp_head_ne (A := A.levelCat l) (simpBarVMap φ s) α h
      have hR := simpHom_map_heq φ rfl (htObj_ne (A := A.levelCat k) s α h)
        (barHomotopyApp_head_ne (A := A.levelCat k) s α h)
      exact hL.trans hR.symm
  · intro i
    match Nat.decEq (α.toFun i.castSucc).val 0, Nat.decEq (α.toFun i.succ).val 0 with
    | isTrue ha, isTrue hb =>
      have hL := htStep_zz (A := A.levelCat l) (simpBarVMap φ s) α i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := simpHom_map_heq φ (htObj_zero (A := A.levelCat k) s α ha)
        (htObj_zero (A := A.levelCat k) s α hb)
        (htStep_zz (A := A.levelCat k) s α i.castSucc i.succ (Nat.le_succ i.val) ha hb)
      exact hL.trans ((heq_of_eq (A.id_nat φ).symm).trans hR.symm)
    | isTrue ha, isFalse hb =>
      have hL := htStep_zn (A := A.levelCat l) (simpBarVMap φ s) α i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := simpHom_map_heq φ (htObj_zero (A := A.levelCat k) s α ha)
        (htObj_ne (A := A.levelCat k) s α hb)
        (htStep_zn (A := A.levelCat k) s α i.castSucc i.succ (Nat.le_succ i.val) ha hb)
      have hEq : A.comp l (barSeg (simpBarVMap φ s) ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_le _))
          ((A.Hom A0 (s.objs ⟨0, Nat.zero_lt_succ n⟩)).map φ s.head) =
          (A.Hom A0 (s.objs i.succ)).map φ
            (A.comp k (barSeg s ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_le _)) s.head) := by
        rw [barSeg_simpBarVMap φ s ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_le _)]
        exact (A.comp_nat φ (barSeg s ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_le _)) s.head).symm
      exact hL.trans ((heq_of_eq hEq).trans hR.symm)
    | isFalse ha, isTrue hb =>
      have hle : (α.toFun i.castSucc).val ≤ (α.toFun i.succ).val := α.mono (Nat.le_succ i.val)
      omega
    | isFalse ha, isFalse hb =>
      have hL := htStep_nn (A := A.levelCat l) (simpBarVMap φ s) α i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := simpHom_map_heq φ (htObj_ne (A := A.levelCat k) s α ha)
        (htObj_ne (A := A.levelCat k) s α hb)
        (htStep_nn (A := A.levelCat k) s α i.castSucc i.succ (Nat.le_succ i.val) ha hb)
      exact hL.trans ((heq_of_eq (barSeg_simpBarVMap φ s i.castSucc i.succ (Nat.le_succ i.val))).trans hR.symm)
  · match Nat.decEq (α.toFun ⟨n, Nat.lt_succ_self n⟩).val 0 with
    | isTrue h =>
      have hL := barHomotopyApp_tail_zero (A := A.levelCat l) (simpBarVMap φ s) α h
      have hR := simpHom_map_heq φ (htObj_zero (A := A.levelCat k) s α h) rfl
        (barHomotopyApp_tail_zero (A := A.levelCat k) s α h)
      exact hL.trans ((heq_of_eq (barTotalComp_simpBarVMap φ s)).trans hR.symm)
    | isFalse h =>
      have hL := barHomotopyApp_tail_ne (A := A.levelCat l) (simpBarVMap φ s) α h
      have hR := simpHom_map_heq φ (htObj_ne (A := A.levelCat k) s α h) rfl
        (barHomotopyApp_tail_ne (A := A.levelCat k) s α h)
      exact hL.trans hR.symm

private def SimpBarBisimplicial (A : SimplicialCat.{u}) (A0 B0 : A.Obj) : BisimplicialSet.{u} where
  obj := fun n k => BarSimplex (A.levelCat k) A0 B0 n
  hmap := barMap
  vmap := simpBarVMap
  hmap_id := barMap_id
  hmap_comp := barMap_comp
  vmap_id := simpBarVMap_id
  vmap_comp := simpBarVMap_comp
  hv_comm := barMap_simpBarVMap_comm

private def simpBarDeformationRetract (A : SimplicialCat.{u}) (A0 B0 : A.Obj) :
    SimplicialDeformationRetract (SimpBarBisimplicial A A0 B0).diag (A.Hom A0 B0) where
  retract :=
    { app := fun _ s => barTotalComp s
      nat := fun {l k} θ s => by
        dsimp [BisimplicialSet.diag, SimpBarBisimplicial]
        exact (barTotalComp_simpBarVMap θ (barMap (A := A.levelCat k) θ s)).trans
          (congrArg ((A.Hom A0 B0).map θ) (barTotalComp_barMap (A := A.levelCat k) θ s)) }
  sectionMap :=
    { app := fun k f => barConstSimplex (A := A.levelCat k) (A0 := A0) (B0 := B0) k f
      nat := fun {l k} θ f => by
        change barConstSimplex (A := A.levelCat l) l ((A.Hom A0 B0).map θ f) =
          simpBarVMap θ (barMap (A := A.levelCat k) θ (barConstSimplex (A := A.levelCat k) k f))
        refine Eq.trans ?_ (congrArg (simpBarVMap θ) ((barSection (A.levelCat k) A0 B0).nat θ f))
        apply barSimplex_ext
        · rfl
        · exact heq_of_eq (A.id_nat θ).symm
        · intro i
          exact heq_of_eq (A.id_nat θ).symm
        · rfl }
  retract_section := fun k f => barRetract_section (A.levelCat k) A0 B0 k f
  homotopy :=
    { H :=
        { app := fun _ p => barHomotopyApp p.1 p.2.down
          nat := fun {l k} θ p => by
            dsimp [SSetProd, StdSimplexU, BisimplicialSet.diag, SimpBarBisimplicial]
            exact (barHomotopyApp_simpBarVMap θ (barMap (A := A.levelCat k) θ p.1)
              (SimplexHom.comp p.2.down θ)).trans
              (congrArg (simpBarVMap θ) (barHomotopy_nat (A := A.levelCat k) θ p.1 p.2.down)) }
      at_zero := fun _ s => barHomotopy_zero s
      at_one := fun _ s => barHomotopy_one s }

-- ============================================================================
-- Section 5: Non-Degenerate Witnesses (Conjuncts 3 & 4)
-- ============================================================================

private theorem boolCat_witness :
    ∃ (B : SSet.{0}) (e : ∀ n, B.obj n ≃ BarSimplex BoolCat false true n),
      (∀ {m n} (θ : SimplexHom m n) (x : B.obj n), e m (B.map θ x) = barMap θ (e n x)) ∧
      Nonempty (IsCoend (discreteVertical B) B) ∧
      Nonempty (SimplicialDeformationRetract B (ConstSSet (BoolCat.Hom false true))) ∧
      (∃ x y : B.obj 0, x ≠ y) ∧
      IsEmpty (SSetIso B (ConstSSet (BoolCat.Hom false true))) := by
  refine ⟨BarSSet BoolCat false true, fun _ => Equiv.refl _, fun _ _ => rfl,
    ⟨discreteIsCoend _⟩, ⟨barDeformationRetract BoolCat false true⟩, ?_, ?_⟩
  · let x0 : BarSimplex BoolCat false true 0 :=
      { objs := fun _ => false
        head := ⟨Or.inl rfl⟩
        step := fun i => Fin.elim0 i
        tail := ⟨Or.inl rfl⟩ }
    let x1 : BarSimplex BoolCat false true 0 :=
      { objs := fun _ => true
        head := ⟨Or.inl rfl⟩
        step := fun i => Fin.elim0 i
        tail := ⟨Or.inr rfl⟩ }
    refine ⟨x0, x1, fun h => ?_⟩
    have hobj := congrFun (congrArg BarSimplex.objs h) ⟨0, by decide⟩
    exact Bool.noConfusion hobj
  · refine ⟨fun iso => ?_⟩
    let x0 : BarSimplex BoolCat false true 0 :=
      { objs := fun _ => false
        head := ⟨Or.inl rfl⟩
        step := fun i => Fin.elim0 i
        tail := ⟨Or.inl rfl⟩ }
    let x1 : BarSimplex BoolCat false true 0 :=
      { objs := fun _ => true
        head := ⟨Or.inl rfl⟩
        step := fun i => Fin.elim0 i
        tail := ⟨Or.inr rfl⟩ }
    have heq : iso.hom.app 0 x0 = iso.hom.app 0 x1 := by
      cases iso.hom.app 0 x0
      cases iso.hom.app 0 x1
      rfl
    have hinv : x0 = x1 := by
      rw [← iso.inv_hom 0 x0, ← iso.inv_hom 0 x1, heq]
    have hobj := congrFun (congrArg BarSimplex.objs hinv) ⟨0, by decide⟩
    exact Bool.noConfusion hobj

private theorem simplexHom01_cases (σ : SimplexHom 0 1) :
    σ = SimplexHom.const 0 1 ⟨0, by decide⟩ ∨ σ = SimplexHom.const 0 1 ⟨1, by decide⟩ := by
  have hv := (σ.toFun ⟨0, by decide⟩).isLt
  match h : (σ.toFun ⟨0, by decide⟩).val with
  | 0 =>
    left
    apply simplexHom_ext
    intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    exact Fin.ext h
  | 1 =>
    right
    apply simplexHom_ext
    intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    exact Fin.ext h
  | k + 2 => omega

private theorem arrowSimpCat_witness :
    ∃ (B : BisimplicialSet.{0})
      (e : ∀ n k, B.obj n k ≃ BarSimplex (ArrowSimpCat.levelCat k) false true n),
      (∀ {m n k} (θ : SimplexHom m n) (x : B.obj n k), e m k (B.hmap θ x) = barMap θ (e n k x)) ∧
      (∀ {n l k} (φ : SimplexHom l k) (x : B.obj n k), e n l (B.vmap φ x) = simpBarVMap φ (e n k x)) ∧
      Nonempty (IsCoend B B.diag) ∧
      Nonempty (SimplicialDeformationRetract B.diag (ArrowSimpCat.Hom false true)) ∧
      (SimplexHom.id 1 ≠ SimplexHom.const 1 1 ⟨0, by decide⟩ ∧
       SimplexHom.id 1 ≠ SimplexHom.const 1 1 ⟨1, by decide⟩) ∧
      IsEmpty (SSetIso B.diag (ArrowSimpCat.Hom false true)) := by
  refine ⟨SimpBarBisimplicial ArrowSimpCat false true, fun _ _ => Equiv.refl _,
    fun _ _ => rfl, fun _ _ => rfl, ⟨diagIsCoend _⟩,
    ⟨simpBarDeformationRetract ArrowSimpCat false true⟩, ?_, ?_⟩
  · constructor
    · intro h
      have h1 := congrArg (fun f : SimplexHom 1 1 => (f.toFun ⟨1, by decide⟩).val) h
      exact Nat.noConfusion h1
    · intro h
      have h0 := congrArg (fun f : SimplexHom 1 1 => (f.toFun ⟨0, by decide⟩).val) h
      exact Nat.noConfusion h0
  · refine ⟨fun iso => ?_⟩
    let c0 : SimplexHom 0 1 := SimplexHom.const 0 1 ⟨0, by decide⟩
    let c1 : SimplexHom 0 1 := SimplexHom.const 0 1 ⟨1, by decide⟩
    let x1 : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
      { objs := fun _ => false, head := PUnit.unit, step := fun i => Fin.elim0 i, tail := c0 }
    let x2 : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
      { objs := fun _ => true, head := c0, step := fun i => Fin.elim0 i, tail := PUnit.unit }
    let x3 : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
      { objs := fun _ => false, head := PUnit.unit, step := fun i => Fin.elim0 i, tail := c1 }
    have h12 : x1 ≠ x2 := fun h =>
      Bool.noConfusion (congrFun (congrArg BarSimplex.objs h) ⟨0, by decide⟩)
    have h23 : x2 ≠ x3 := fun h =>
      Bool.noConfusion (congrFun (congrArg BarSimplex.objs h) ⟨0, by decide⟩)
    have h13 : x1 ≠ x3 := fun h => by
      have ht : c0 = c1 := congrArg (barTotalComp (A := ArrowSimpCat.levelCat 0)) h
      have hv := congrArg (fun f : SimplexHom 0 1 => (f.toFun ⟨0, by decide⟩).val) ht
      exact Nat.noConfusion hv
    have hinj : ∀ a b : BarSimplex (ArrowSimpCat.levelCat 0) false true 0,
        iso.hom.app 0 a = iso.hom.app 0 b → a = b := fun a b hab => by
      rw [← iso.inv_hom 0 a, ← iso.inv_hom 0 b, hab]
    rcases simplexHom01_cases (iso.hom.app 0 x1) with h1 | h1 <;>
    rcases simplexHom01_cases (iso.hom.app 0 x2) with h2 | h2 <;>
    rcases simplexHom01_cases (iso.hom.app 0 x3) with h3 | h3
    · exact h12 (hinj x1 x2 (h1.trans h2.symm))
    · exact h12 (hinj x1 x2 (h1.trans h2.symm))
    · exact h13 (hinj x1 x3 (h1.trans h3.symm))
    · exact h23 (hinj x2 x3 (h2.trans h3.symm))
    · exact h23 (hinj x2 x3 (h2.trans h3.symm))
    · exact h13 (hinj x1 x3 (h1.trans h3.symm))
    · exact h12 (hinj x1 x2 (h1.trans h2.symm))
    · exact h12 (hinj x1 x2 (h1.trans h2.symm))

end OMA_mo_254600_Proof

theorem OMA.solution : type_of% @OMA.S_mo_254600.main := by
  refine ⟨?_, ?_, OMA_mo_254600_Proof.boolCat_witness, OMA_mo_254600_Proof.arrowSimpCat_witness⟩
  · intro A A0 B0
    exact ⟨OMA_mo_254600_Proof.BarSSet A A0 B0, fun _ => Equiv.refl _,
      fun _ _ => rfl, ⟨OMA_mo_254600_Proof.discreteIsCoend _⟩,
      OMA_mo_254600_Proof.barDeformationRetract A A0 B0, fun _ _ => rfl⟩
  · intro A A0 B0
    exact ⟨OMA_mo_254600_Proof.SimpBarBisimplicial A A0 B0, fun _ _ => Equiv.refl _,
      fun _ _ => rfl, fun _ _ => rfl, ⟨OMA_mo_254600_Proof.diagIsCoend _⟩,
      OMA_mo_254600_Proof.simpBarDeformationRetract A A0 B0, fun _ _ => rfl⟩
