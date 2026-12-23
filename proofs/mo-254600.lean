import OMAStatements.S_mo_254600
import Mathlib

open OMA.S_mo_254600

namespace MO254600

universe u

variable {A : SmallCat.{u}} {A0 B0 : A.Obj}

theorem barSeg_heq {n : Nat} (s : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (h : a.val + (b.val - a.val) ≤ n) :
    HEq (barSeg s a b hab) (barChainComp s (b.val - a.val) a.val h) := by
  simp only [barSeg, eqRec_heq_iff]
  exact HEq.rfl

theorem barSeg_chain {n : Nat} (s : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (d : Nat)
    (hd : b.val = a.val + d) (hab : a.val ≤ b.val) (h : a.val + d ≤ n) :
    HEq (barSeg s a b hab) (barChainComp s d a.val h) := by
  have hd' : d = b.val - a.val := by omega
  subst hd'
  exact barSeg_heq s a b hab h

theorem barSeg_self {n : Nat} (s : BarSimplex A A0 B0 n) (a : Fin (n + 1)) :
    barSeg s a a (le_refl _) = A.id (s.objs a) := by
  apply eq_of_heq
  exact barSeg_chain s a a 0 (by simp) (le_refl _) (by have := a.isLt; omega)

theorem barSeg_snoc {n : Nat} (s : BarSimplex A A0 B0 n) (a : Fin (n + 1)) (c : Nat) (hc : c < n)
    (hac : a.val ≤ c) :
    barSeg s a ⟨c + 1, by omega⟩ (Nat.le_succ_of_le hac) =
      A.comp (s.step ⟨c, hc⟩) (barSeg s a ⟨c, by omega⟩ hac) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  have h1 : barSeg s a ⟨a.val + d + 1, by omega⟩ (Nat.le_succ_of_le hac) =
      barChainComp s (d + 1) a.val (by omega) :=
    eq_of_heq (barSeg_chain s a _ (d + 1) (by show a.val + d + 1 = a.val + (d + 1); omega) _ _)
  have h2 : barSeg s a ⟨a.val + d, by omega⟩ hac = barChainComp s d a.val (by omega) :=
    eq_of_heq (barSeg_chain s a _ d rfl _ _)
  rw [h1, h2]
  rfl

theorem barSeg_comp_aux {n : Nat} (s : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    ∀ (k : Nat) (c : Fin (n + 1)), c.val = b.val + k → ∀ (hbc : b.val ≤ c.val),
      barSeg s a c (hab.trans hbc) = A.comp (barSeg s b c hbc) (barSeg s a b hab) := by
  intro k
  induction k with
  | zero =>
    intro c hc hbc
    have hcb : c = b := Fin.ext (by omega)
    subst hcb
    rw [barSeg_self, A.id_comp]
  | succ k ih =>
    intro c hc hbc
    obtain ⟨cv, hcv⟩ := c
    obtain ⟨m, rfl⟩ : ∃ m, cv = m + 1 := ⟨cv - 1, by simp at hc; omega⟩
    simp only at hc
    have hmn : m < n := by omega
    have e1 := barSeg_snoc s a m hmn (by omega)
    have e2 := barSeg_snoc s b m hmn (by omega)
    have e3 := ih ⟨m, by omega⟩ (by simp; omega) (by simp; omega)
    rw [e1, e2, e3, A.comp_assoc]

theorem barSeg_comp {n : Nat} (s : BarSimplex A A0 B0 n) (a b c : Fin (n + 1)) (hab : a.val ≤ b.val)
    (hbc : b.val ≤ c.val) :
    barSeg s a c (hab.trans hbc) = A.comp (barSeg s b c hbc) (barSeg s a b hab) :=
  barSeg_comp_aux s a b hab (c.val - b.val) c (by omega) hbc

theorem barSeg_step {n : Nat} (s : BarSimplex A A0 B0 n) (i : Fin n) :
    barSeg s i.castSucc i.succ (Nat.le_succ _) = s.step i := by
  have := barSeg_snoc s i.castSucc i.val i.isLt (le_refl _)
  have h0 : barSeg s i.castSucc ⟨i.val, by omega⟩ (le_refl _) = A.id (s.objs i.castSucc) :=
    barSeg_self s i.castSucc
  rw [h0, A.comp_id] at this
  exact this

theorem BS_ext {n : Nat} {s t : BarSimplex A A0 B0 n} (ho : s.objs = t.objs) (hh : HEq s.head t.head)
    (hs : ∀ i, HEq (s.step i) (t.step i)) (ht : HEq s.tail t.tail) : s = t := by
  obtain ⟨o1, h1, s1, t1⟩ := s
  obtain ⟨o2, h2, s2, t2⟩ := t
  dsimp only at ho hh hs ht
  subst ho
  have e1 := eq_of_heq hh
  have e3 := eq_of_heq ht
  have e2 : s1 = s2 := funext fun i => eq_of_heq (hs i)
  subst e1 e2 e3
  rfl

theorem barSeg_map {m n : Nat} (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) (a : Fin (m + 1))
    (b : Fin (m + 1)) (hab : a.val ≤ b.val) :
    barSeg (barMap θ s) a b hab = barSeg s (θ.toFun a) (θ.toFun b) (θ.mono hab) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
  induction k generalizing b with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    subst hba
    rw [barSeg_self, barSeg_self]
    rfl
  | succ k ih =>
    obtain ⟨bv, hbv⟩ := b
    obtain ⟨c, rfl⟩ : ∃ c, bv = c + 1 := ⟨bv - 1, by simp at hk; omega⟩
    simp only at hk
    have hcm : c < m := by omega
    rw [barSeg_snoc _ a c hcm (by omega)]
    have e1 := ih ⟨c, by omega⟩ (by simp; omega) (by simp; omega)
    rw [e1]
    rw [barSeg_comp s (θ.toFun a) (θ.toFun ⟨c, by omega⟩) (θ.toFun ⟨c + 1, hbv⟩) (θ.mono (by show a.val ≤ c; omega))
      (θ.mono (by show c ≤ c + 1; omega))]
    rfl

theorem barMap_head {m n : Nat} (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) :
    (barMap θ s).head =
      A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head := rfl

theorem barMap_step {m n : Nat} (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) (i : Fin m) :
    (barMap θ s).step i = barSeg s (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ _)) := rfl

theorem barMap_tail {m n : Nat} (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) :
    (barMap θ s).tail =
      A.comp s.tail (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
        (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)) := rfl

theorem barMap_id {n : Nat} (s : BarSimplex A A0 B0 n) : barMap (SimplexHom.id n) s = s := by
  refine BS_ext rfl (heq_of_eq ?_) (fun i => heq_of_eq ?_) (heq_of_eq ?_)
  · rw [barMap_head]
    exact (congrArg (fun t => A.comp t s.head) (barSeg_self s _)).trans (A.id_comp _)
  · rw [barMap_step]
    exact barSeg_step s i
  · rw [barMap_tail]
    exact (congrArg (fun t => A.comp s.tail t) (barSeg_self s _)).trans (A.comp_id _)

theorem assoc5 {V W X Y Z U : A.Obj} (T : A.Hom Z U) (S3 : A.Hom Y Z) (S2 : A.Hom X Y) (S1 : A.Hom W X)
    (H : A.Hom V W) :
    A.comp (A.comp T S3) (A.comp S2 (A.comp S1 H)) = A.comp T (A.comp (A.comp S3 (A.comp S2 S1)) H) := by
  simp only [A.comp_assoc]

theorem barMap_comp {k m n : Nat} (g : SimplexHom m n) (f : SimplexHom k m) (s : BarSimplex A A0 B0 n) :
    barMap (SimplexHom.comp g f) s = barMap f (barMap g s) := by
  refine BS_ext rfl (heq_of_eq ?_) (fun i => heq_of_eq ?_) (heq_of_eq ?_)
  · show A.comp (barSeg s _ (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ k⟩)) (Nat.zero_le _)) s.head =
      A.comp (barSeg (barMap g s) _ (f.toFun ⟨0, Nat.zero_lt_succ k⟩) (Nat.zero_le _))
        (A.comp (barSeg s _ (g.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head)
    rw [barSeg_comp s _ (g.toFun ⟨0, Nat.zero_lt_succ m⟩) (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ k⟩))
      (Nat.zero_le _) (g.mono (Nat.zero_le _)), barSeg_map]
    exact (A.comp_assoc _ _ _).symm
  · show barSeg s (g.toFun (f.toFun i.castSucc)) (g.toFun (f.toFun i.succ))
        (g.mono (f.mono (Nat.le_succ _))) =
      barSeg (barMap g s) (f.toFun i.castSucc) (f.toFun i.succ) (f.mono (Nat.le_succ _))
    rw [barSeg_map]
  · show A.comp s.tail (barSeg s (g.toFun (f.toFun ⟨k, Nat.lt_succ_self k⟩)) ⟨n, Nat.lt_succ_self n⟩
        (Nat.le_of_lt_succ (Fin.isLt _))) =
      A.comp (A.comp s.tail (barSeg s (g.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (Fin.isLt _))))
        (barSeg (barMap g s) (f.toFun ⟨k, Nat.lt_succ_self k⟩) ⟨m, Nat.lt_succ_self m⟩
          (Nat.le_of_lt_succ (Fin.isLt _)))
    rw [barSeg_comp s (g.toFun (f.toFun ⟨k, Nat.lt_succ_self k⟩)) (g.toFun ⟨m, Nat.lt_succ_self m⟩)
      ⟨n, Nat.lt_succ_self n⟩ (g.mono (Nat.le_of_lt_succ (Fin.isLt _))) (Nat.le_of_lt_succ (Fin.isLt _)),
      barSeg_map]
    exact A.comp_assoc _ _ _

theorem total_barMap {m n : Nat} (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) :
    barTotalComp (barMap θ s) = barTotalComp s := by
  unfold barTotalComp
  show A.comp (A.comp s.tail (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
        (Nat.le_of_lt_succ (Fin.isLt _))))
      (A.comp (barSeg (barMap θ s) ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ (Nat.zero_le _))
        (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head)) =
    A.comp s.tail (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le n)) s.head)
  rw [barSeg_comp s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
    (Nat.zero_le _) (Nat.le_of_lt_succ (Fin.isLt _)),
    barSeg_comp s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)
      (θ.toFun ⟨m, Nat.lt_succ_self m⟩) (Nat.zero_le _) (θ.mono (Nat.zero_le _)), barSeg_map]
  exact assoc5 _ _ _ _ _

def barSSet (A : SmallCat.{u}) (A0 B0 : A.Obj) : OMA.S_mo_254600.SSet.{u} where
  obj := fun n => BarSimplex A A0 B0 n
  map := fun θ s => barMap θ s
  map_id := fun s => barMap_id s
  map_comp := fun g f s => barMap_comp g f s

theorem comp_id_eq {k m : Nat} (θ : SimplexHom k m) : SimplexHom.comp θ (SimplexHom.id k) = θ := rfl

theorem id_comp_eq {k m : Nat} (θ : SimplexHom k m) : SimplexHom.comp (SimplexHom.id m) θ = θ := rfl

def isCoendDiscrete (X : OMA.S_mo_254600.SSet.{u}) : IsCoend (discreteVertical X) X where
  cowedge :=
    { leg := fun n =>
        { app := fun k p => X.map p.1.down p.2
          nat := fun θ p => (X.map_comp p.1.down θ p.2) }
      dinat := fun θ σ x => X.map_comp θ σ x }
  desc := fun {Z} ω =>
    { app := fun k c => (ω.leg k).app k (ULift.up (SimplexHom.id k), c)
      nat := fun {l k} θ c => by
        have h1 := (ω.leg k).nat θ (ULift.up (SimplexHom.id k), c)
        have h2 := ω.dinat θ (SimplexHom.id l) c
        exact h2.symm.trans h1 }
  desc_leg := fun {Z} ω n k σ x => by
    have h2 := ω.dinat σ (SimplexHom.id k) x
    exact h2.symm
  uniq := fun {Z} ω u hu k c => by
    have := hu k k (SimplexHom.id k) c
    exact (congrArg (u.app k) (X.map_id c).symm).trans this

def isCoendDiag (X : BisimplicialSet.{u}) : IsCoend X X.diag where
  cowedge :=
    { leg := fun n =>
        { app := fun k p => X.hmap p.1.down p.2
          nat := fun {l k} θ p => by
            obtain ⟨σ, x⟩ := p
            exact (X.hmap_comp σ.down θ (X.vmap θ x)).trans
              ((congrArg (X.hmap θ) (X.hv_comm σ.down θ x)).trans (X.hv_comm θ θ (X.hmap σ.down x))) }
      dinat := fun θ σ x => X.hmap_comp θ σ x }
  desc := fun {Z} ω =>
    { app := fun k c => (ω.leg k).app k (ULift.up (SimplexHom.id k), c)
      nat := fun {l k} θ c => by
        have h1 := (ω.leg k).nat θ (ULift.up (SimplexHom.id k), c)
        have h2 := ω.dinat θ (SimplexHom.id l) (X.vmap θ c)
        have h3 := X.hv_comm θ θ c
        show (ω.leg l).app l (ULift.up (SimplexHom.id l), X.vmap θ (X.hmap θ c)) = _
        rw [← h3]
        exact h2.symm.trans h1 }
  desc_leg := fun {Z} ω n k σ x => by
    have h2 := ω.dinat σ (SimplexHom.id k) x
    exact h2.symm
  uniq := fun {Z} ω u hu k c => by
    have := hu k k (SimplexHom.id k) c
    exact (congrArg (u.app k) (X.hmap_id c).symm).trans this

theorem barSeg_vmap {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n k l : Nat} (φ : SimplexHom l k)
    (s : BarSimplex (A.levelCat k) A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    barSeg (simpBarVMap φ s) a b hab = (A.Hom (s.objs a) (s.objs b)).map φ (barSeg s a b hab) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    subst hba
    exact (barSeg_self (A := A.levelCat l) (simpBarVMap φ s) b).trans
      ((A.id_nat φ).symm.trans
        (congrArg ((A.Hom (s.objs b) (s.objs b)).map φ) (barSeg_self (A := A.levelCat k) s b)).symm)
  | succ d ih =>
    obtain ⟨bv, hbv⟩ := b
    obtain ⟨c, rfl⟩ : ∃ c, bv = c + 1 := ⟨bv - 1, by simp at hd; omega⟩
    simp only at hd
    have hcn : c < n := by omega
    have e1 := ih ⟨c, by omega⟩ (by simp; omega) (by simp; omega)
    have e2 := barSeg_snoc (A := A.levelCat l) (simpBarVMap φ s) a c hcn (by omega)
    have e3 := barSeg_snoc (A := A.levelCat k) s a c hcn (by omega)
    refine e2.trans ?_
    refine Eq.trans (congrArg (fun t => A.comp l ((A.Hom _ _).map φ (s.step ⟨c, hcn⟩)) t) e1) ?_
    exact (A.comp_nat φ _ _).symm.trans (congrArg ((A.Hom _ _).map φ) e3.symm)

theorem barMap_vmap {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n k l m : Nat} (θ : SimplexHom m n)
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    barMap θ (simpBarVMap φ s) = simpBarVMap φ (barMap θ s) := by
  refine BS_ext rfl (heq_of_eq ?_) (fun _ => heq_of_eq ?_) (heq_of_eq ?_)
  · exact (congrArg (fun t => A.comp l t ((A.Hom _ _).map φ s.head)) (barSeg_vmap φ s _ _ _)).trans
      (A.comp_nat φ _ _).symm
  · exact barSeg_vmap φ s _ _ (θ.mono (Nat.le_succ _))
  · exact (congrArg (fun t => A.comp l ((A.Hom _ _).map φ s.tail) t) (barSeg_vmap φ s _ _ _)).trans
      (A.comp_nat φ _ _).symm

theorem total_vmap {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n k l : Nat} (φ : SimplexHom l k)
    (s : BarSimplex (A.levelCat k) A0 B0 n) :
    barTotalComp (simpBarVMap φ s) = (A.Hom A0 B0).map φ (barTotalComp s) :=
  (congrArg (fun t => A.comp l ((A.Hom _ _).map φ s.tail) (A.comp l t ((A.Hom _ _).map φ s.head)))
      (barSeg_vmap φ s _ _ _)).trans
    ((congrArg (A.comp l ((A.Hom _ _).map φ s.tail)) (A.comp_nat φ _ _).symm).trans
      (A.comp_nat φ _ _).symm)

def simpBar (A : SimplicialCat.{u}) (A0 B0 : A.Obj) : BisimplicialSet.{u} where
  obj := fun n k => BarSimplex (A.levelCat k) A0 B0 n
  hmap := fun θ x => barMap θ x
  vmap := fun φ x => simpBarVMap φ x
  hmap_id := fun x => barMap_id x
  hmap_comp := fun g f x => barMap_comp g f x
  vmap_id := fun _ =>
    BS_ext rfl (heq_of_eq ((A.Hom _ _).map_id _)) (fun _ => heq_of_eq ((A.Hom _ _).map_id _))
      (heq_of_eq ((A.Hom _ _).map_id _))
  vmap_comp := fun g f _ =>
    BS_ext rfl (heq_of_eq ((A.Hom _ _).map_comp g f _)) (fun _ => heq_of_eq ((A.Hom _ _).map_comp g f _))
      (heq_of_eq ((A.Hom _ _).map_comp g f _))
  hv_comm := fun θ φ x => barMap_vmap θ φ x

/-- The extra degeneracy: prepend the object `A0` with the identity. -/
def barExt {n : Nat} (x : BarSimplex A A0 B0 n) : BarSimplex A A0 B0 (n + 1) where
  objs := Fin.cons A0 x.objs
  head := A.id A0
  step := fun i =>
    Fin.cases (motive := fun i : Fin (n + 1) =>
      A.Hom ((Fin.cons A0 x.objs : Fin (n + 2) → A.Obj) i.castSucc)
        ((Fin.cons A0 x.objs : Fin (n + 2) → A.Obj) i.succ)) x.head (fun j => x.step j) i
  tail := x.tail

theorem barExt_step_succ {n : Nat} (x : BarSimplex A A0 B0 n) (j : Fin n) :
    (barExt x).step j.succ = x.step j := rfl

theorem barExt_step_zero {n : Nat} (x : BarSimplex A A0 B0 n) :
    (barExt x).step 0 = x.head := rfl

def deltaS (n : Nat) : SimplexHom n (n + 1) where
  toFun := Fin.succ
  mono := fun h => Fin.succ_le_succ_iff.mpr h

theorem barMap_delta {n : Nat} (x : BarSimplex A A0 B0 n) : barMap (deltaS n) (barExt x) = x := by
  refine BS_ext rfl (heq_of_eq ?_) (fun i => heq_of_eq ?_) (heq_of_eq ?_)
  · exact (congrArg (fun t => A.comp t (A.id A0)) (barSeg_step (barExt x) 0)).trans (A.comp_id _)
  · exact barSeg_step (barExt x) i.succ
  · exact (congrArg (fun t => A.comp x.tail t) (barSeg_self (barExt x) _)).trans (A.comp_id _)

theorem barSeg_ext_succ {n : Nat} (x : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (hab' : a.succ.val ≤ b.succ.val) :
    barSeg (barExt x) a.succ b.succ hab' = barSeg x a b hab := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    subst hba
    exact (barSeg_self (barExt x) _).trans (barSeg_self x _).symm
  | succ d ih =>
    obtain ⟨bv, hbv⟩ := b
    obtain ⟨c, rfl⟩ : ∃ c, bv = c + 1 := ⟨bv - 1, by simp at hd; omega⟩
    simp only at hd
    have hcn : c < n := by omega
    have e1 := ih ⟨c, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
    have e2 := barSeg_snoc (barExt x) a.succ (c + 1) (by omega) (by simp; omega)
    have e3 := barSeg_snoc x a c hcn (by omega)
    exact e2.trans ((congrArg (fun t => A.comp (x.step ⟨c, hcn⟩) t) e1).trans e3.symm)

theorem barSeg_ext_zero {n : Nat} (x : BarSimplex A A0 B0 n) (b : Fin (n + 1)) :
    barSeg (barExt x) 0 b.succ (Nat.zero_le _) = A.comp (barSeg x 0 b (Nat.zero_le _)) x.head := by
  have e1 := barSeg_comp (barExt x) (0 : Fin (n + 2)) (1 : Fin (n + 2)) b.succ (Nat.zero_le _)
    (by simp)
  have e2 := barSeg_ext_succ x 0 b (Nat.zero_le _) (by simp)
  have e3 := barSeg_step (barExt x) (0 : Fin (n + 1))
  exact e1.trans (congrArg₂ (fun p q => A.comp p q) e2 e3)

def barSec (A : SmallCat.{u}) (A0 B0 : A.Obj) (n : Nat) (f : A.Hom A0 B0) : BarSimplex A A0 B0 n where
  objs := fun _ => A0
  head := A.id A0
  step := fun _ => A.id A0
  tail := f

theorem simplexHom_ext {m n : Nat} {f g : SimplexHom m n} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  congr
  funext i
  exact h i

def rho {n : Nat} (σ : SimplexHom n 1) : SimplexHom n (n + 1) where
  toFun := fun i =>
    if σ.toFun i = ⟨0, by decide⟩ then (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)) else i.succ
  mono := by
    intro i j h
    have hs : (σ.toFun i).val ≤ (σ.toFun j).val := σ.mono h
    by_cases h0 : σ.toFun i = ⟨0, by decide⟩
    · simp only [h0, if_true]
      exact Nat.zero_le _
    · have h1 : ¬ σ.toFun j = ⟨0, by decide⟩ := by
        intro hj
        apply h0
        have hj' : (σ.toFun j).val = 0 := congrArg Fin.val hj
        exact Fin.ext (by simp only; omega)
      simp only [h0, h1, if_false]
      exact Fin.succ_le_succ_iff.mpr h

def thetaPlus {m n : Nat} (θ : SimplexHom m n) : SimplexHom (m + 1) (n + 1) where
  toFun := fun i =>
    Fin.cases (motive := fun _ => Fin (n + 2)) ⟨0, Nat.zero_lt_succ _⟩ (fun j => (θ.toFun j).succ) i
  mono := by
    intro i j h
    obtain ⟨iv, hi⟩ := i
    obtain ⟨jv, hj⟩ := j
    cases iv with
    | zero => exact Nat.zero_le _
    | succ iv' =>
      cases jv with
      | zero => exact absurd h (by simp)
      | succ jv' =>
        exact Fin.succ_le_succ_iff.mpr (θ.mono (by simpa [Fin.le_def] using h))

theorem barExt_barMap {m n : Nat} (θ : SimplexHom m n) (x : BarSimplex A A0 B0 n) :
    barExt (barMap θ x) = barMap (thetaPlus θ) (barExt x) := by
  refine BS_ext ?_ ?_ ?_ ?_
  · funext i
    obtain ⟨iv, hi⟩ := i
    cases iv <;> rfl
  · exact heq_of_eq ((congrArg (fun t => A.comp t (A.id A0)) (barSeg_self (barExt x) _)).trans
      (A.id_comp _)).symm
  · intro i
    induction i using Fin.cases with
    | zero => exact heq_of_eq (barSeg_ext_zero x (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)).symm
    | succ j => exact heq_of_eq (barSeg_ext_succ x _ _ (θ.mono (Nat.le_succ _))
        (Nat.succ_le_succ (θ.mono (Nat.le_succ _)))).symm
  · exact heq_of_eq (congrArg (fun t => A.comp x.tail t) (barSeg_ext_succ x (θ.toFun ⟨m, Nat.lt_succ_self m⟩)
      ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ (Fin.isLt _))
      (Nat.succ_le_succ (Nat.le_of_lt_succ (Fin.isLt _))))).symm

theorem rho_nat {m n : Nat} (σ : SimplexHom n 1) (θ : SimplexHom m n) :
    SimplexHom.comp (rho σ) θ = SimplexHom.comp (thetaPlus θ) (rho (SimplexHom.comp σ θ)) := by
  apply simplexHom_ext
  intro i
  by_cases h : σ.toFun (θ.toFun i) = ⟨0, by decide⟩
  · show (if σ.toFun (θ.toFun i) = ⟨0, by decide⟩ then (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2))
        else (θ.toFun i).succ) =
      (thetaPlus θ).toFun (if σ.toFun (θ.toFun i) = ⟨0, by decide⟩ then
        (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) else i.succ)
    rw [if_pos h, if_pos h]
    rfl
  · show (if σ.toFun (θ.toFun i) = ⟨0, by decide⟩ then (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2))
        else (θ.toFun i).succ) =
      (thetaPlus θ).toFun (if σ.toFun (θ.toFun i) = ⟨0, by decide⟩ then
        (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) else i.succ)
    rw [if_neg h, if_neg h]
    rfl

theorem rho_const0 (n : Nat) :
    rho (SimplexHom.const n 1 ⟨0, by decide⟩) = SimplexHom.const n (n + 1) ⟨0, Nat.zero_lt_succ _⟩ := by
  apply simplexHom_ext
  intro i
  show (if (SimplexHom.const n 1 ⟨0, by decide⟩).toFun i = (⟨0, by decide⟩ : Fin 2) then
    (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)) else i.succ) = _
  exact if_pos rfl

theorem rho_const1 (n : Nat) : rho (SimplexHom.const n 1 ⟨1, by decide⟩) = deltaS n := by
  apply simplexHom_ext
  intro i
  show (if (SimplexHom.const n 1 ⟨1, by decide⟩).toFun i = (⟨0, by decide⟩ : Fin 2) then
    (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)) else i.succ) = _
  exact if_neg (fun h => Nat.one_ne_zero (congrArg Fin.val h))

theorem barMap_const0 {n : Nat} (x : BarSimplex A A0 B0 n) :
    barMap (SimplexHom.const n (n + 1) ⟨0, Nat.zero_lt_succ _⟩) (barExt x) =
      barSec A A0 B0 n (barTotalComp x) := by
  refine BS_ext rfl (heq_of_eq ?_) (fun i => heq_of_eq ?_) (heq_of_eq ?_)
  · exact (congrArg (fun t => A.comp t (A.id A0)) (barSeg_self (barExt x) _)).trans (A.id_comp _)
  · exact barSeg_self (barExt x) ⟨0, Nat.zero_lt_succ _⟩
  · exact congrArg (fun t => A.comp x.tail t) (barSeg_ext_zero x ⟨n, Nat.lt_succ_self n⟩)

theorem barSeg_sec {n : Nat} (f : A.Hom A0 B0) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    barSeg (barSec A A0 B0 n f) a b hab = A.id A0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    subst hba
    exact barSeg_self _ _
  | succ d ih =>
    obtain ⟨bv, hbv⟩ := b
    obtain ⟨c, rfl⟩ : ∃ c, bv = c + 1 := ⟨bv - 1, by simp at hd; omega⟩
    simp only at hd
    have hcn : c < n := by omega
    have e1 := ih ⟨c, by omega⟩ (by simp; omega) (by simp; omega)
    have e2 := barSeg_snoc (barSec A A0 B0 n f) a c hcn (by omega)
    exact e2.trans ((congrArg (fun t => A.comp (A.id A0) t) e1).trans (A.id_comp _))

theorem barMap_sec {m n : Nat} (θ : SimplexHom m n) (f : A.Hom A0 B0) :
    barMap θ (barSec A A0 B0 n f) = barSec A A0 B0 m f := by
  refine BS_ext rfl (heq_of_eq ?_) (fun i => heq_of_eq ?_) (heq_of_eq ?_)
  · exact (congrArg (fun t => A.comp t (A.id A0)) (barSeg_sec f _ _ _)).trans (A.id_comp _)
  · exact barSeg_sec f _ _ (θ.mono (Nat.le_succ _))
  · exact (congrArg (fun t => A.comp f t) (barSeg_sec f _ _ _)).trans (A.comp_id _)

theorem total_sec {n : Nat} (f : A.Hom A0 B0) : barTotalComp (barSec A A0 B0 n f) = f := by
  unfold barTotalComp
  exact (congrArg (fun t => A.comp f (A.comp t (A.id A0))) (barSeg_sec f _ _ _)).trans
    ((congrArg (A.comp f) (A.id_comp _)).trans (A.comp_id _))

theorem homotopy_nat {m n : Nat} (θ : SimplexHom m n) (σ : SimplexHom n 1) (x : BarSimplex A A0 B0 n) :
    barMap (rho (SimplexHom.comp σ θ)) (barExt (barMap θ x)) =
      barMap θ (barMap (rho σ) (barExt x)) := by
  rw [barExt_barMap, ← barMap_comp, ← barMap_comp, rho_nat]

def barDR (A : SmallCat.{u}) (A0 B0 : A.Obj) :
    SimplicialDeformationRetract (barSSet A A0 B0) (ConstSSet (A.Hom A0 B0)) where
  retract :=
    { app := fun _ x => barTotalComp x
      nat := fun θ x => total_barMap θ x }
  sectionMap :=
    { app := fun n f => barSec A A0 B0 n f
      nat := fun θ f => (barMap_sec θ f).symm }
  retract_section := fun _ f => total_sec f
  homotopy :=
    { H :=
        { app := fun _ p => barMap (rho p.2.down) (barExt p.1)
          nat := fun {m n} θ p => by
            obtain ⟨x, σ⟩ := p
            exact homotopy_nat θ σ.down x }
      at_zero := fun n x => by
        show barMap (rho (SimplexHom.const n 1 ⟨0, by decide⟩)) (barExt x) =
          barSec A A0 B0 n (barTotalComp x)
        rw [rho_const0]
        exact barMap_const0 x
      at_one := fun n x => by
        show barMap (rho (SimplexHom.const n 1 ⟨1, by decide⟩)) (barExt x) = x
        rw [rho_const1]
        exact barMap_delta x }

theorem barExt_vmap {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n k l : Nat} (φ : SimplexHom l k)
    (x : BarSimplex (A.levelCat k) A0 B0 n) :
    barExt (simpBarVMap φ x) = simpBarVMap φ (barExt x) := by
  refine BS_ext rfl (heq_of_eq (A.id_nat φ).symm) ?_ (heq_of_eq rfl)
  intro i
  induction i using Fin.cases with
  | zero => exact heq_of_eq rfl
  | succ j => exact heq_of_eq rfl

theorem vmap_sec {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n k l : Nat} (φ : SimplexHom l k)
    (f : (A.Hom A0 B0).obj k) :
    simpBarVMap φ (barSec (A.levelCat k) A0 B0 n f) =
      barSec (A.levelCat l) A0 B0 n ((A.Hom A0 B0).map φ f) :=
  BS_ext rfl (heq_of_eq (A.id_nat φ)) (fun _ => heq_of_eq (A.id_nat φ)) (heq_of_eq rfl)

def simpDR (A : SimplicialCat.{u}) (A0 B0 : A.Obj) :
    SimplicialDeformationRetract (simpBar A A0 B0).diag (A.Hom A0 B0) where
  retract :=
    { app := fun _ x => barTotalComp x
      nat := fun θ x => (total_vmap θ (barMap θ x)).trans (congrArg _ (total_barMap θ x)) }
  sectionMap :=
    { app := fun k f => barSec (A.levelCat k) A0 B0 k f
      nat := fun θ f =>
        (vmap_sec θ f).symm.trans (congrArg (simpBarVMap θ) (barMap_sec θ f)).symm }
  retract_section := fun k f => total_sec (A := A.levelCat k) f
  homotopy :=
    { H :=
        { app := fun _ p => barMap (rho p.2.down) (barExt p.1)
          nat := fun {m n} θ p => by
            obtain ⟨x, σ⟩ := p
            show barMap (rho (SimplexHom.comp σ.down θ)) (barExt (simpBarVMap θ (barMap θ x))) =
              simpBarVMap θ (barMap θ (barMap (rho σ.down) (barExt x)))
            rw [barExt_vmap, barMap_vmap]
            exact congrArg (simpBarVMap θ) (homotopy_nat (A := A.levelCat n) θ σ.down x) }
      at_zero := fun n x => by
        show barMap (rho (SimplexHom.const n 1 ⟨0, by decide⟩)) (barExt x) =
          barSec (A.levelCat n) A0 B0 n (barTotalComp x)
        rw [rho_const0]
        exact barMap_const0 x
      at_one := fun n x => by
        show barMap (rho (SimplexHom.const n 1 ⟨1, by decide⟩)) (barExt x) = x
        rw [rho_const1]
        exact barMap_delta x }

theorem sh_zero_ext (f g : SimplexHom 0 1) (h : f.toFun ⟨0, Nat.zero_lt_succ 0⟩ = g.toFun ⟨0, Nat.zero_lt_succ 0⟩) :
    f = g := by
  apply simplexHom_ext
  intro i
  have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := i.isLt; omega)
  subst hi
  exact h

def zA : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
  BarSimplex.mk (fun _ => false) PUnit.unit (fun i => Fin.elim0 i)
    (SimplexHom.const 0 1 ⟨0, by decide⟩)

def zB : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
  BarSimplex.mk (fun _ => false) PUnit.unit (fun i => Fin.elim0 i)
    (SimplexHom.const 0 1 ⟨1, by decide⟩)

def zC : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
  BarSimplex.mk (fun _ => true) (SimplexHom.const 0 1 ⟨0, by decide⟩) (fun i => Fin.elim0 i)
    PUnit.unit

theorem zA_ne_zB : zA ≠ zB := by
  intro h
  have h4 := eq_of_heq (BarSimplex.mk.inj h).2.2.2
  have h5 := congrArg (fun f : SimplexHom 0 1 => (f.toFun ⟨0, Nat.zero_lt_succ 0⟩).val) h4
  exact absurd h5 (by decide)

theorem zA_ne_zC : zA ≠ zC := by
  intro h
  have h1 := congrArg (fun s : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 =>
    s.objs ⟨0, Nat.zero_lt_succ 0⟩) h
  exact Bool.false_ne_true h1

theorem zB_ne_zC : zB ≠ zC := by
  intro h
  have h1 := congrArg (fun s : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 =>
    s.objs ⟨0, Nat.zero_lt_succ 0⟩) h
  exact Bool.false_ne_true h1

theorem arrow_not_iso :
    IsEmpty (SSetIso (simpBar ArrowSimpCat false true).diag (ArrowSimpCat.Hom false true)) := by
  refine ⟨fun iso => ?_⟩
  have key : ∀ a b : BarSimplex (ArrowSimpCat.levelCat 0) false true 0,
      (iso.hom.app 0 a).toFun ⟨0, Nat.zero_lt_succ 0⟩ = (iso.hom.app 0 b).toFun ⟨0, Nat.zero_lt_succ 0⟩ →
        a = b := by
    intro a b h
    have h' := sh_zero_ext _ _ h
    have ha := iso.inv_hom 0 a
    have hb := iso.inv_hom 0 b
    exact ha.symm.trans ((congrArg (iso.inv.app 0) h').trans hb)
  have pig : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
  rcases pig ((iso.hom.app 0 zA).toFun ⟨0, Nat.zero_lt_succ 0⟩)
    ((iso.hom.app 0 zB).toFun ⟨0, Nat.zero_lt_succ 0⟩)
    ((iso.hom.app 0 zC).toFun ⟨0, Nat.zero_lt_succ 0⟩) with h | h | h
  · exact zA_ne_zB (key _ _ h)
  · exact zA_ne_zC (key _ _ h)
  · exact zB_ne_zC (key _ _ h)

def xF : BarSimplex BoolCat false true 0 :=
  BarSimplex.mk (fun _ => false) ⟨Or.inl rfl⟩ (fun i => Fin.elim0 i) ⟨Or.inl rfl⟩

def xT : BarSimplex BoolCat false true 0 :=
  BarSimplex.mk (fun _ => true) ⟨Or.inl rfl⟩ (fun i => Fin.elim0 i) ⟨Or.inr rfl⟩

theorem bool_not_iso : IsEmpty (SSetIso (barSSet BoolCat false true) (ConstSSet (BoolCat.Hom false true))) := by
  refine ⟨fun iso => ?_⟩
  have hs : ∀ a b : BoolCat.Hom false true, a = b := by
    intro a b
    cases a
    cases b
    rfl
  have h1 := hs (iso.hom.app 0 xF) (iso.hom.app 0 xT)
  have h2 : xF = xT := (iso.inv_hom 0 xF).symm.trans ((congrArg (iso.inv.app 0) h1).trans (iso.inv_hom 0 xT))
  have h3 := congrArg (fun s : BarSimplex BoolCat false true 0 => s.objs ⟨0, Nat.zero_lt_succ 0⟩) h2
  exact Bool.false_ne_true h3

theorem main_proof : type_of% @OMA.S_mo_254600.main := by
  refine ⟨fun A A0 B0 => ⟨barSSet A A0 B0, fun n => Equiv.refl _, fun θ x => rfl,
      ⟨isCoendDiscrete _⟩, barDR A A0 B0, fun n x => rfl⟩,
    fun A A0 B0 => ⟨simpBar A A0 B0, fun n k => Equiv.refl _, fun θ x => rfl, fun φ x => rfl,
      ⟨isCoendDiag _⟩, simpDR A A0 B0, fun k x => rfl⟩,
    ⟨barSSet BoolCat false true, fun n => Equiv.refl _, fun θ x => rfl, ⟨isCoendDiscrete _⟩,
      ⟨barDR BoolCat false true⟩, ⟨xF, xT, fun h => ?_⟩, bool_not_iso⟩,
    ⟨simpBar ArrowSimpCat false true, fun n k => Equiv.refl _, fun θ x => rfl, fun φ x => rfl,
      ⟨isCoendDiag _⟩, ⟨simpDR ArrowSimpCat false true⟩, ⟨?_, ?_⟩, arrow_not_iso⟩⟩
  · have h3 := congrArg (fun s : BarSimplex BoolCat false true 0 => s.objs ⟨0, Nat.zero_lt_succ 0⟩) h
    exact Bool.false_ne_true h3
  · intro h
    have h1 := congrArg (fun f : SimplexHom 1 1 => (f.toFun ⟨1, by decide⟩).val) h
    exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg (fun f : SimplexHom 1 1 => (f.toFun ⟨0, by decide⟩).val) h
    exact absurd h1 (by decide)


end MO254600

theorem OMA.solution : type_of% @OMA.S_mo_254600.main :=
  MO254600.main_proof
