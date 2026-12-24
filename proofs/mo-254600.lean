import OMAStatements.S_mo_254600
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_254600

universe w

def coYonedaCowedge (B : SSet.{w}) : CoendCowedge (discreteVertical B) B where
  leg := fun n =>
    { app := fun _ p => B.map p.1.down p.2
      nat := fun θ x => B.map_comp x.1.down θ x.2 }
  dinat := fun θ σ x => B.map_comp θ σ x

def coYonedaCoend (B : SSet.{w}) : IsCoend (discreteVertical B) B where
  cowedge := coYonedaCowedge B
  desc := fun ω =>
    { app := fun k c => (ω.leg k).app k (ULift.up (SimplexHom.id k), c)
      nat := fun {m k} θ c => by
        have h1 := ω.dinat θ (SimplexHom.id m) c
        have h2 := (ω.leg k).nat θ (ULift.up (SimplexHom.id k), c)
        exact h1.symm.trans h2 }
  desc_leg := fun ω n k σ x => by
    have h1 := ω.dinat σ (SimplexHom.id k) x
    exact h1.symm
  uniq := fun ω u hu k c => by
    have := hu k k (SimplexHom.id k) c
    show u.app k c = (ω.leg k).app k (ULift.up (SimplexHom.id k), c)
    rw [← this]
    show u.app k c = u.app k (B.map (SimplexHom.id k) c)
    rw [B.map_id]

def diagCowedge (X : BisimplicialSet.{w}) : CoendCowedge X X.diag where
  leg := fun n =>
    { app := fun _ p => X.hmap p.1.down p.2
      nat := fun {l k} φ x => by
        obtain ⟨⟨σ⟩, y⟩ := x
        show X.hmap (SimplexHom.comp σ φ) (X.vmap φ y) =
          X.vmap φ (X.hmap φ (X.hmap σ y))
        rw [X.hmap_comp]
        exact (congrArg (X.hmap φ) (X.hv_comm σ φ y)).trans (X.hv_comm φ φ _) }
  dinat := fun θ σ x => X.hmap_comp θ σ x

def diagCoend (X : BisimplicialSet.{w}) : IsCoend X X.diag where
  cowedge := diagCowedge X
  desc := fun ω =>
    { app := fun k c => (ω.leg k).app k (ULift.up (SimplexHom.id k), c)
      nat := fun {m k} θ c => by
        have h1 := ω.dinat θ (SimplexHom.id m) (X.vmap θ c)
        have h2 := (ω.leg k).nat θ (ULift.up (SimplexHom.id k), c)
        show (ω.leg m).app m (ULift.up (SimplexHom.id m), X.vmap θ (X.hmap θ c)) = _
        have h3 : X.hmap θ (X.vmap θ (c : X.obj k k)) = X.vmap θ (X.hmap θ c) := X.hv_comm θ θ c
        rw [← h3]
        refine h1.symm.trans (Eq.trans ?_ h2)
        show (ω.leg k).app m (ULift.up (SimplexHom.comp θ (SimplexHom.id m)), X.vmap θ c) =
          (ω.leg k).app m (ULift.up (SimplexHom.comp (SimplexHom.id k) θ), X.vmap θ c)
        rfl }
  desc_leg := fun ω n k σ x => by
    have h1 := ω.dinat σ (SimplexHom.id k) x
    exact h1.symm
  uniq := fun ω u hu k c => by
    have := hu k k (SimplexHom.id k) c
    show u.app k c = (ω.leg k).app k (ULift.up (SimplexHom.id k), c)
    rw [← this]
    exact congrArg (u.app k) (X.hmap_id (n := k) (k := k) c).symm

section bar
variable {A : SmallCat.{w}} {A0 B0 : A.Obj} {n : Nat}

theorem chain_heq (s : BarSimplex A A0 B0 n) (d d' i : Nat) (hd : d = d') (h : i + d ≤ n)
    (h' : i + d' ≤ n) : barChainComp s d i h ≍ barChainComp s d' i h' := by
  subst hd; rfl

theorem seg_heq (s : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) (d : Nat)
    (hd : a.val + d ≤ n) (hdb : a.val + d = b.val) :
    barSeg s a b hab ≍ barChainComp s d a.val hd := by
  unfold barSeg
  dsimp only
  rw [eqRec_heq_iff_heq]
  exact chain_heq s _ _ _ (by omega) _ _

theorem comp_heq {X X' Y Y' Z Z' : A.Obj} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {g : A.Hom Y Z} {g' : A.Hom Y' Z'} {f : A.Hom X Y} {f' : A.Hom X' Y'}
    (hg : g ≍ g') (hf : f ≍ f') : A.comp g f ≍ A.comp g' f' := by
  subst hX hY hZ; cases hg; cases hf; rfl

theorem seg_self (s : BarSimplex A A0 B0 n) (a : Fin (n + 1)) (h : a.val ≤ a.val) :
    barSeg s a a h = A.id (s.objs a) := by
  apply eq_of_heq
  refine (seg_heq s a a h 0 (by omega) (by omega)).trans ?_
  rfl

theorem seg_succ (s : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (hb : b.val < n) (hab' : a.val ≤ b.val + 1) :
    barSeg s a ⟨b.val + 1, by omega⟩ hab' =
      A.comp (s.step ⟨b.val, hb⟩) (barSeg s a b hab) := by
  apply eq_of_heq
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  refine (seg_heq s a _ hab' (d + 1) (by omega) (by simp; omega)).trans ?_
  show A.comp _ (barChainComp s d a.val _) ≍ _
  refine comp_heq ?_ ?_ ?_ ?_ ((seg_heq s a b hab d (by omega) (by omega)).symm)
  all_goals first
    | rfl
    | (congr 1; ext; simp; omega)
    | (congr 1; ext; simp)

theorem seg_trans (s : BarSimplex A A0 B0 n) (a b c : Fin (n + 1)) (hab : a.val ≤ b.val)
    (hbc : b.val ≤ c.val) (hac : a.val ≤ c.val) :
    barSeg s a c hac = A.comp (barSeg s b c hbc) (barSeg s a b hab) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hbc
  induction d generalizing c with
  | zero =>
    have : c = b := Fin.ext (by omega)
    subst this
    rw [seg_self, A.id_comp]
  | succ d ih =>
    obtain ⟨cv, hcv⟩ := c
    simp only at hd
    obtain rfl : cv = (b.val + d) + 1 := by omega
    have hlt : b.val + d < n := by omega
    have h1 := seg_succ s a ⟨b.val + d, by omega⟩ (by simp; omega) hlt hac
    have h2 := seg_succ s b ⟨b.val + d, by omega⟩ (by simp) hlt hbc
    rw [h1, h2, ih ⟨b.val + d, by omega⟩ (by simp) (by simp; omega) rfl, A.comp_assoc]

theorem seg_barMap {m : Nat} (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val) :
    barSeg (barMap θ s) i j hij = barSeg s (θ.toFun i) (θ.toFun j) (θ.mono hij) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have : j = i := Fin.ext (by omega)
    subst this
    rw [seg_self, seg_self]; rfl
  | succ d ih =>
    obtain ⟨jv, hjv⟩ := j
    simp only at hd
    obtain rfl : jv = (i.val + d) + 1 := by omega
    have hlt : i.val + d < m := by omega
    have h1 := seg_succ (barMap θ s) i ⟨i.val + d, by omega⟩ (by simp) hlt hij
    rw [h1, ih ⟨i.val + d, by omega⟩ (by simp) rfl]
    have hm : (θ.toFun i).val ≤ (θ.toFun ⟨i.val + d, by omega⟩).val :=
      θ.mono (by rw [Fin.le_def]; show i.val ≤ i.val + d; omega)
    have hm2 : (θ.toFun ⟨i.val + d, by omega⟩).val ≤ (θ.toFun ⟨i.val + d + 1, hjv⟩).val :=
      θ.mono (by rw [Fin.le_def]; show i.val + d ≤ i.val + d + 1; omega)
    exact (seg_trans s _ _ _ hm hm2 _).symm

theorem bar_ext {m : Nat} (s t : BarSimplex A A0 B0 m) (ho : s.objs = t.objs)
    (hh : s.head ≍ t.head) (hs : ∀ i, s.step i ≍ t.step i) (ht : s.tail ≍ t.tail) : s = t := by
  cases s; cases t
  simp only at ho
  subst ho
  simp only [heq_eq_eq] at hh hs ht
  subst hh ht
  have : _ := funext hs
  subst this
  rfl

theorem barMap_id' (s : BarSimplex A A0 B0 n) : barMap (SimplexHom.id n) s = s := by
  refine bar_ext (barMap (SimplexHom.id n) s) s rfl ?_ ?_ ?_
  · apply heq_of_eq
    show A.comp (barSeg s _ _ _) s.head = s.head
    erw [seg_self, A.id_comp]
  · intro i
    apply heq_of_eq
    show barSeg s i.castSucc i.succ (by simp) = s.step i
    have := seg_succ s i.castSucc i.castSucc (le_refl _) i.isLt (by simp)
    erw [this, seg_self, A.comp_id]
    rfl
  · apply heq_of_eq
    show A.comp s.tail (barSeg s _ _ _) = s.tail
    erw [seg_self, A.comp_id]

theorem barMap_comp' {k m : Nat} (g : SimplexHom m n) (f : SimplexHom k m)
    (s : BarSimplex A A0 B0 n) :
    barMap (SimplexHom.comp g f) s = barMap f (barMap g s) := by
  refine bar_ext (barMap (SimplexHom.comp g f) s) (barMap f (barMap g s)) rfl ?_ ?_ ?_
  · apply heq_of_eq
    show A.comp (barSeg s _ _ _) s.head =
      A.comp (barSeg (barMap g s) _ _ _) (A.comp (barSeg s _ _ _) s.head)
    erw [seg_barMap, A.comp_assoc, ← seg_trans]
    rfl
  · intro i
    apply heq_of_eq
    show barSeg s _ _ (g.mono (f.mono (Nat.le_succ i.val))) =
      barSeg (barMap g s) _ _ (f.mono (Nat.le_succ i.val))
    erw [seg_barMap]
  · apply heq_of_eq
    show A.comp s.tail (barSeg s _ _ _) =
      A.comp (A.comp s.tail (barSeg s _ _ _)) (barSeg (barMap g s) _ _ _)
    erw [seg_barMap, ← A.comp_assoc, ← seg_trans]
    rfl

/-- The bar simplicial set. -/
def barSSet (A : SmallCat.{w}) (A0 B0 : A.Obj) : SSet.{w} where
  obj := fun n => BarSimplex A A0 B0 n
  map := fun θ s => barMap θ s
  map_id := fun s => barMap_id' s
  map_comp := fun g f s => barMap_comp' g f s

end bar

section ext
variable {A : SmallCat.{w}} {A0 B0 : A.Obj}

def extObjs {n : Nat} (x : BarSimplex A A0 B0 n) : Fin (n + 2) → A.Obj
  | ⟨0, _⟩ => A0
  | ⟨i + 1, h⟩ => x.objs ⟨i, by omega⟩

def extStep {n : Nat} (x : BarSimplex A A0 B0 n) :
    ∀ i : Fin (n + 1), A.Hom (extObjs x i.castSucc) (extObjs x i.succ)
  | ⟨0, _⟩ => x.head
  | ⟨i + 1, h⟩ => x.step ⟨i, by omega⟩

def barExt {n : Nat} (x : BarSimplex A A0 B0 n) : BarSimplex A A0 B0 (n + 1) where
  objs := extObjs x
  head := A.id A0
  step := extStep x
  tail := x.tail

def plusHom {m n : Nat} (θ : SimplexHom m n) : SimplexHom (m + 1) (n + 1) where
  toFun := Fin.cases 0 (fun i => (θ.toFun i).succ)
  mono := by
    intro i j h
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (by simp [Fin.le_def])
      | succ j => simpa [Fin.succ_le_succ_iff] using θ.mono (Fin.succ_le_succ_iff.mp h)

theorem seg_ext_succ {n : Nat} (x : BarSimplex A A0 B0 n) (i j : Fin (n + 1)) (h : i.val ≤ j.val)
    (h' : i.succ.val ≤ j.succ.val) :
    barSeg (barExt x) i.succ j.succ h' = barSeg x i j h := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing j with
  | zero =>
    have : j = i := Fin.ext (by omega)
    subst this
    erw [seg_self, seg_self]; rfl
  | succ d ih =>
    obtain ⟨jv, hjv⟩ := j
    simp only at hd
    obtain rfl : jv = (i.val + d) + 1 := by omega
    have hlt : i.val + d < n := by omega
    have h1 := seg_succ (barExt x) i.succ ⟨i.val + d + 1, by omega⟩ (by simp) (by omega) h'
    have h2 := seg_succ x i ⟨i.val + d, by omega⟩ (by simp) hlt h
    have ih' := ih ⟨i.val + d, by omega⟩ (by simp) (by simp) rfl
    exact Eq.trans h1 (Eq.trans (congrArg (A.comp (x.step ⟨i.val + d, hlt⟩)) ih') h2.symm)

theorem seg_ext_zero {n : Nat} (x : BarSimplex A A0 B0 n) (j : Fin (n + 1)) (h' : (0 : Fin (n+2)).val ≤ j.succ.val) :
    barSeg (barExt x) 0 j.succ h' = A.comp (barSeg x 0 j (Nat.zero_le _)) x.head := by
  have h1 := seg_trans (barExt x) 0 (0 : Fin (n+1)).succ j.succ (by simp) (by simp) h'
  erw [h1, seg_ext_succ x 0 j (Nat.zero_le _)]
  congr 1
  have := seg_succ (barExt x) 0 0 (le_refl _) (by simp) (by simp)
  erw [this, seg_self, A.comp_id]
  rfl

theorem ext_barMap {m n : Nat} (θ : SimplexHom m n) (x : BarSimplex A A0 B0 n) :
    barExt (barMap θ x) = barMap (plusHom θ) (barExt x) := by
  have ho : (barExt (barMap θ x)).objs = (barMap (plusHom θ) (barExt x)).objs := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  refine bar_ext _ _ ho ?_ ?_ ?_
  · apply heq_of_eq
    show A.id A0 = A.comp (barSeg (barExt x) 0 0 (le_refl _)) (A.id A0)
    erw [seg_self, A.comp_id]; rfl
  · intro i
    induction i using Fin.cases with
    | zero =>
      apply heq_of_eq
      show A.comp (barSeg x 0 (θ.toFun 0) (Nat.zero_le _)) x.head =
        barSeg (barExt x) 0 (θ.toFun 0).succ (Nat.zero_le _)
      erw [seg_ext_zero]
    | succ i =>
      apply heq_of_eq
      have hh : (θ.toFun i.castSucc).val ≤ (θ.toFun i.succ).val :=
        θ.mono (Fin.castSucc_le_succ i)
      show barSeg x (θ.toFun i.castSucc) (θ.toFun i.succ) hh =
        barSeg (barExt x) (θ.toFun i.castSucc).succ (θ.toFun i.succ).succ (by simp; omega)
      erw [seg_ext_succ]
  · apply heq_of_eq
    have hh : (θ.toFun (Fin.last m)).val ≤ (Fin.last n).val := Fin.le_last _
    show A.comp x.tail (barSeg x (θ.toFun (Fin.last m)) (Fin.last n) hh) =
      A.comp x.tail (barSeg (barExt x) (θ.toFun (Fin.last m)).succ (Fin.last n).succ (by simp; omega))
    erw [seg_ext_succ x _ _ hh]
    rfl

theorem hom_ext' {m n : Nat} (f g : SimplexHom m n) (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g
  simp only at h
  have := funext h
  subst this; rfl

def psiHom {n : Nat} (α : SimplexHom n 1) : SimplexHom n (n + 1) where
  toFun := fun i => if α.toFun i = 0 then 0 else i.succ
  mono := by
    intro i j h
    have hα := α.mono h
    by_cases hi : α.toFun i = 0
    · simp [hi]
    · have hj : α.toFun j ≠ 0 := by
        intro hj; erw [hj] at hα; exact hi (le_antisymm hα (Fin.zero_le _))
      simp [hi, hj, Fin.succ_le_succ_iff, h]

theorem psi_nat {m n : Nat} (θ : SimplexHom m n) (α : SimplexHom n 1) :
    SimplexHom.comp (plusHom θ) (psiHom (SimplexHom.comp α θ)) = SimplexHom.comp (psiHom α) θ := by
  apply hom_ext'
  intro i
  show (plusHom θ).toFun (if α.toFun (θ.toFun i) = 0 then 0 else i.succ) =
    (if α.toFun (θ.toFun i) = 0 then 0 else (θ.toFun i).succ)
  split_ifs <;> rfl

def barPoint (f : A.Hom A0 B0) : BarSimplex A A0 B0 0 where
  objs := fun _ => A0
  head := A.id A0
  step := fun i => i.elim0
  tail := f

theorem total_barMap {m n : Nat} (θ : SimplexHom m n) (x : BarSimplex A A0 B0 n) :
    barTotalComp (barMap θ x) = barTotalComp x := by
  unfold barTotalComp
  erw [seg_barMap]
  have p1 : (θ.toFun ⟨m, Nat.lt_succ_self m⟩).val ≤ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val :=
    Nat.le_of_lt_succ (θ.toFun _).isLt
  have p2 : (θ.toFun ⟨0, Nat.zero_lt_succ m⟩).val ≤ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).val :=
    θ.mono (Nat.zero_le _)
  have p3 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val ≤ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩).val :=
    Nat.zero_le _
  have p4 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val ≤ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val :=
    Nat.zero_le _
  show A.comp (A.comp x.tail (barSeg x (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩ p1))
    (A.comp (barSeg x (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (θ.toFun ⟨m, Nat.lt_succ_self m⟩) p2)
      (A.comp (barSeg x ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) p3) x.head)) =
    A.comp x.tail (A.comp (barSeg x ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ p4) x.head)
  erw [A.comp_assoc, ← A.comp_assoc x.tail, ← seg_trans, ← A.comp_assoc x.tail,
    A.comp_assoc (barSeg x _ _ _), ← seg_trans]
  exact le_trans p2 p1

theorem total_point (f : A.Hom A0 B0) : barTotalComp (barPoint f) = f := by
  unfold barTotalComp
  show A.comp f (A.comp (barSeg (barPoint f) 0 0 (le_refl _)) (A.id A0)) = f
  erw [seg_self, A.comp_id]; exact A.comp_id f

theorem const_ext {n : Nat} (x : BarSimplex A A0 B0 n) :
    barMap (SimplexHom.const 0 (n + 1) 0) (barExt x) = barPoint (barTotalComp x) := by
  refine bar_ext _ _ rfl ?_ ?_ ?_
  · apply heq_of_eq
    show A.comp (barSeg (barExt x) 0 0 (le_refl _)) (A.id A0) = A.id A0
    erw [seg_self, A.comp_id]; rfl
  · intro i; exact i.elim0
  · apply heq_of_eq
    show A.comp x.tail (barSeg (barExt x) 0 (Fin.last n).succ (Nat.zero_le _)) = _
    erw [seg_ext_zero]; rfl

def succHom' (n : Nat) : SimplexHom n (n + 1) where
  toFun := fun i => i.succ
  mono := fun h => Fin.succ_le_succ_iff.mpr h

theorem succ_ext {n : Nat} (x : BarSimplex A A0 B0 n) :
    barMap (succHom' n) (barExt x) = x := by
  refine bar_ext _ _ rfl ?_ ?_ ?_
  · apply heq_of_eq
    show A.comp (barSeg (barExt x) 0 (0 : Fin (n+1)).succ (Nat.zero_le _)) (A.id A0) = x.head
    erw [seg_ext_zero, seg_self, A.id_comp, A.comp_id]
  · intro i
    apply heq_of_eq
    show barSeg (barExt x) i.castSucc.succ i.succ.succ (by simp) = x.step i
    erw [seg_ext_succ x i.castSucc i.succ (by simp)]
    have := seg_succ x i.castSucc i.castSucc (le_refl _) i.isLt (by simp)
    erw [this, seg_self, A.comp_id]
    rfl
  · apply heq_of_eq
    show A.comp x.tail (barSeg (barExt x) (Fin.last n).succ (Fin.last n).succ (le_refl _)) = x.tail
    erw [seg_self, A.comp_id]

theorem psi_zero (n : Nat) : psiHom (SimplexHom.const n 1 ⟨0, by decide⟩) =
    SimplexHom.comp (SimplexHom.const 0 (n + 1) 0) (SimplexHom.const n 0 0) := by
  apply hom_ext'; intro i; rfl

theorem psi_one (n : Nat) : psiHom (SimplexHom.const n 1 ⟨1, by decide⟩) = succHom' n := by
  apply hom_ext'; intro i
  show (if (⟨1, by decide⟩ : Fin 2) = 0 then 0 else i.succ) = i.succ
  erw [if_neg (by decide)]

variable (A A0 B0) in
def barDR : SimplicialDeformationRetract (barSSet A A0 B0) (ConstSSet (A.Hom A0 B0)) where
  retract := { app := fun _ x => barTotalComp x, nat := fun θ x => total_barMap θ x }
  sectionMap := { app := fun n f => barMap (SimplexHom.const n 0 0) (barPoint f),
                  nat := fun {m n} θ f => by
                    show _ = barMap θ (barMap _ _)
                    erw [← barMap_comp']; rfl }
  retract_section := fun n f => by
    show barTotalComp (barMap _ _) = f
    erw [total_barMap, total_point]
  homotopy :=
    { H := { app := fun _ p => barMap (psiHom p.2.down) (barExt p.1)
             nat := fun {m n} θ p => by
               show barMap (psiHom (SimplexHom.comp p.2.down θ)) (barExt (barMap θ p.1)) =
                 barMap θ (barMap (psiHom p.2.down) (barExt p.1))
               erw [ext_barMap, ← barMap_comp', ← barMap_comp', psi_nat] }
      at_zero := fun n x => by
        show barMap (psiHom _) (barExt x) = barMap _ (barPoint (barTotalComp x))
        erw [psi_zero, barMap_comp', const_ext]
      at_one := fun n x => by
        show barMap (psiHom _) (barExt x) = x
        erw [psi_one, succ_ext] }

end ext
section simp
variable {A : SimplicialCat.{w}} {A0 B0 : A.Obj}

theorem seg_vmap {n l k : Nat} (φ : SimplexHom l k) (x : BarSimplex (A.levelCat k) A0 B0 n)
    (a b : Fin (n + 1)) (h : a.val ≤ b.val) :
    (A.Hom (x.objs a) (x.objs b)).map φ (barSeg x a b h) = barSeg (simpBarVMap φ x) a b h := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing b with
  | zero =>
    have : b = a := Fin.ext (by omega)
    subst this
    erw [seg_self, seg_self]
    exact A.id_nat φ
  | succ d ih =>
    obtain ⟨bv, hbv⟩ := b
    simp only at hd
    obtain rfl : bv = (a.val + d) + 1 := by omega
    have hlt : a.val + d < n := by omega
    have h1 := seg_succ x a ⟨a.val + d, by omega⟩ (by simp) hlt h
    have h2 := seg_succ (simpBarVMap φ x) a ⟨a.val + d, by omega⟩ (by simp) hlt h
    erw [h1, h2, ← ih ⟨a.val + d, by omega⟩ (by simp) rfl]
    exact A.comp_nat φ _ _

theorem vmap_id' {n k : Nat} (x : BarSimplex (A.levelCat k) A0 B0 n) :
    simpBarVMap (SimplexHom.id k) x = x := by
  refine bar_ext _ _ rfl ?_ ?_ ?_
  · exact heq_of_eq ((A.Hom _ _).map_id _)
  · intro i; exact heq_of_eq ((A.Hom _ _).map_id _)
  · exact heq_of_eq ((A.Hom _ _).map_id _)

theorem vmap_comp' {n j l k : Nat} (g : SimplexHom l k) (f : SimplexHom j l)
    (x : BarSimplex (A.levelCat k) A0 B0 n) :
    simpBarVMap (SimplexHom.comp g f) x = simpBarVMap f (simpBarVMap g x) := by
  refine bar_ext _ _ rfl ?_ ?_ ?_
  · exact heq_of_eq ((A.Hom _ _).map_comp _ _ _)
  · intro i; exact heq_of_eq ((A.Hom _ _).map_comp _ _ _)
  · exact heq_of_eq ((A.Hom _ _).map_comp _ _ _)

theorem hv' {m n l k : Nat} (θ : SimplexHom m n) (φ : SimplexHom l k)
    (x : BarSimplex (A.levelCat k) A0 B0 n) :
    barMap θ (simpBarVMap φ x) = simpBarVMap φ (barMap θ x) := by
  refine bar_ext _ _ rfl ?_ ?_ ?_
  · apply heq_of_eq
    show A.comp l (barSeg (simpBarVMap φ x) _ _ _) ((A.Hom _ _).map φ x.head) =
      (A.Hom _ _).map φ (A.comp k (barSeg x _ _ _) x.head)
    erw [A.comp_nat, seg_vmap]; rfl
  · intro i
    apply heq_of_eq
    exact (seg_vmap φ x _ _ (θ.mono (Nat.le_succ i.val))).symm
  · apply heq_of_eq
    show A.comp l ((A.Hom _ _).map φ x.tail) (barSeg (simpBarVMap φ x) _ _ _) =
      (A.Hom _ _).map φ (A.comp k x.tail (barSeg x _ _ _))
    erw [A.comp_nat, seg_vmap]; rfl

theorem ext_vmap {n l k : Nat} (φ : SimplexHom l k) (x : BarSimplex (A.levelCat k) A0 B0 n) :
    barExt (simpBarVMap φ x) = simpBarVMap φ (barExt x) := by
  refine bar_ext _ _ rfl ?_ ?_ ?_
  · exact heq_of_eq (A.id_nat φ).symm
  · intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  · rfl

theorem point_vmap {l k : Nat} (φ : SimplexHom l k) (f : (A.Hom A0 B0).obj k) :
    simpBarVMap φ (barPoint (A := A.levelCat k) f) = barPoint (A := A.levelCat l) ((A.Hom A0 B0).map φ f) := by
  refine bar_ext _ _ rfl ?_ ?_ ?_
  · exact heq_of_eq (A.id_nat φ)
  · intro i; exact i.elim0
  · rfl

theorem total_vmap {n l k : Nat} (φ : SimplexHom l k) (x : BarSimplex (A.levelCat k) A0 B0 n) :
    barTotalComp (simpBarVMap φ x) = (A.Hom A0 B0).map φ (barTotalComp x) := by
  unfold barTotalComp
  show A.comp l ((A.Hom _ _).map φ x.tail)
    (A.comp l (barSeg (simpBarVMap φ x) _ _ _) ((A.Hom _ _).map φ x.head)) =
    (A.Hom A0 B0).map φ (A.comp k x.tail (A.comp k (barSeg x _ _ _) x.head))
  erw [A.comp_nat, A.comp_nat, seg_vmap]; rfl

variable (A A0 B0) in
def barBi : BisimplicialSet.{w} where
  obj := fun n k => BarSimplex (A.levelCat k) A0 B0 n
  hmap := fun θ x => barMap θ x
  vmap := fun φ x => simpBarVMap φ x
  hmap_id := fun x => barMap_id' x
  hmap_comp := fun g f x => barMap_comp' g f x
  vmap_id := fun x => vmap_id' x
  vmap_comp := fun g f x => vmap_comp' g f x
  hv_comm := fun θ φ x => hv' θ φ x

variable (A A0 B0) in
def biDR : SimplicialDeformationRetract (barBi A A0 B0).diag (A.Hom A0 B0) where
  retract := { app := fun _ x => barTotalComp x,
               nat := fun θ x => by
                 show barTotalComp (simpBarVMap θ (barMap θ x)) = _
                 erw [total_vmap, total_barMap] }
  sectionMap := { app := fun n f => barMap (SimplexHom.const n 0 0) (barPoint (A := A.levelCat n) (A0 := A0) (B0 := B0) f),
                  nat := fun {m n} θ f => by
                    show _ = simpBarVMap θ (barMap θ (barMap _ _))
                    erw [← barMap_comp', ← hv', point_vmap]; rfl }
  retract_section := fun n f => by
    exact (total_barMap _ _).trans (total_point (A := A.levelCat n) (A0 := A0) (B0 := B0) f)
  homotopy :=
    { H := { app := fun _ p => barMap (psiHom p.2.down) (barExt p.1)
             nat := fun {m n} θ p => by
               show barMap (psiHom (SimplexHom.comp p.2.down θ))
                   (barExt (simpBarVMap θ (barMap θ p.1))) =
                 simpBarVMap θ (barMap θ (barMap (psiHom p.2.down) (barExt p.1)))
               erw [ext_vmap, hv', ext_barMap, ← barMap_comp', ← barMap_comp', psi_nat] }
      at_zero := fun n x => by
        show barMap (psiHom _) (barExt x) = barMap _ (barPoint (barTotalComp x))
        erw [psi_zero, barMap_comp', const_ext]
      at_one := fun n x => by
        show barMap (psiHom _) (barExt x) = x
        erw [psi_one, succ_ext] }

end simp
def boolX : BarSimplex BoolCat false true 0 :=
  { objs := fun _ => false, head := ⟨Or.inl rfl⟩, step := fun i => i.elim0, tail := ⟨Or.inl rfl⟩ }
def boolY : BarSimplex BoolCat false true 0 :=
  { objs := fun _ => true, head := ⟨Or.inr rfl⟩, step := fun i => i.elim0, tail := ⟨Or.inr rfl⟩ }

theorem boolXY : boolX ≠ boolY := by
  intro h
  have := congrArg (fun s => s.objs 0) h
  simp [boolX, boolY] at this

theorem part3 : (∃ (B : SSet.{0}) (e : ∀ n, B.obj n ≃ BarSimplex BoolCat false true n),
      (∀ {m n} (θ : SimplexHom m n) (x : B.obj n), e m (B.map θ x) = barMap θ (e n x)) ∧
      Nonempty (IsCoend (discreteVertical B) B) ∧
      Nonempty (SimplicialDeformationRetract B (ConstSSet (BoolCat.Hom false true))) ∧
      (∃ x y : B.obj 0, x ≠ y) ∧
      IsEmpty (SSetIso B (ConstSSet (BoolCat.Hom false true)))) := by
  refine ⟨barSSet BoolCat false true, fun n => Equiv.refl _, fun θ x => rfl,
    ⟨coYonedaCoend _⟩, ⟨barDR _ _ _⟩, ⟨boolX, boolY, boolXY⟩, ⟨fun I => ?_⟩⟩
  apply boolXY
  have h1 := I.inv_hom 0 boolX
  have h2 := I.inv_hom 0 boolY
  have : I.hom.app 0 boolX = I.hom.app 0 boolY := by
    cases I.hom.app 0 boolX; cases I.hom.app 0 boolY; rfl
  erw [← h1, ← h2, this]

def arrA : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
  { objs := fun _ => false, head := PUnit.unit, step := fun i => i.elim0,
    tail := (SimplexHom.const 0 1 0 : SimplexHom 0 1) }
def arrB : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
  { objs := fun _ => false, head := PUnit.unit, step := fun i => i.elim0,
    tail := (SimplexHom.const 0 1 1 : SimplexHom 0 1) }
def arrC : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
  { objs := fun _ => true, head := (SimplexHom.const 0 1 0 : SimplexHom 0 1),
    step := fun i => i.elim0, tail := PUnit.unit }

theorem arrAB : arrA ≠ arrB := by
  intro h
  injection h with h1 h2 h3 h4
  have h5 := congrArg (fun s : SimplexHom 0 1 => s.toFun 0) h4
  simp [SimplexHom.const] at h5

theorem arrAC : arrA ≠ arrC := by
  intro h
  have := congrArg (fun s => s.objs 0) h
  simp [arrA, arrC] at this

theorem arrBC : arrB ≠ arrC := by
  intro h
  have := congrArg (fun s => s.objs 0) h
  simp [arrB, arrC] at this

theorem fin2_pig (a b c : Fin 2) : a = b ∨ a = c ∨ b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem part4 : (∃ (B : BisimplicialSet.{0}) (e : ∀ n k, B.obj n k ≃ BarSimplex (ArrowSimpCat.levelCat k) false true n),
      (∀ {m n k} (θ : SimplexHom m n) (x : B.obj n k), e m k (B.hmap θ x) = barMap θ (e n k x)) ∧
      (∀ {n l k} (φ : SimplexHom l k) (x : B.obj n k), e n l (B.vmap φ x) = simpBarVMap φ (e n k x)) ∧
      Nonempty (IsCoend B B.diag) ∧
      Nonempty (SimplicialDeformationRetract B.diag (ArrowSimpCat.Hom false true)) ∧
      (SimplexHom.id 1 ≠ SimplexHom.const 1 1 ⟨0, by decide⟩ ∧
       SimplexHom.id 1 ≠ SimplexHom.const 1 1 ⟨1, by decide⟩) ∧
      IsEmpty (SSetIso B.diag (ArrowSimpCat.Hom false true))) := by
  refine ⟨barBi ArrowSimpCat false true, fun n k => Equiv.refl _, fun θ x => rfl, fun φ x => rfl,
    ⟨diagCoend _⟩, ⟨biDR _ _ _⟩, ⟨?_, ?_⟩, ⟨fun I => ?_⟩⟩
  · intro h
    have := congrArg (fun s : SimplexHom 1 1 => s.toFun 1) h
    simp [SimplexHom.id, SimplexHom.const] at this
  · intro h
    have := congrArg (fun s : SimplexHom 1 1 => s.toFun 0) h
    simp [SimplexHom.id, SimplexHom.const] at this
  · have inj : ∀ x y : BarSimplex (ArrowSimpCat.levelCat 0) false true 0,
        (I.hom.app 0 x : SimplexHom 0 1).toFun 0 = (I.hom.app 0 y : SimplexHom 0 1).toFun 0 →
          x = y := by
      intro x y hxy
      have : I.hom.app 0 x = I.hom.app 0 y := by
        apply hom_ext'
        intro i
        have : i = 0 := Fin.ext (by have := i.isLt; simp)
        subst this; exact hxy
      erw [← I.inv_hom 0 x, ← I.inv_hom 0 y, this]
    rcases fin2_pig ((I.hom.app 0 arrA : SimplexHom 0 1).toFun 0)
      ((I.hom.app 0 arrB : SimplexHom 0 1).toFun 0) ((I.hom.app 0 arrC : SimplexHom 0 1).toFun 0)
      with h | h | h
    · exact arrAB (inj _ _ h)
    · exact arrAC (inj _ _ h)
    · exact arrBC (inj _ _ h)

end OMA.S_mo_254600

theorem OMA.solution : type_of% @OMA.S_mo_254600.main :=
  ⟨fun A A0 B0 => ⟨OMA.S_mo_254600.barSSet A A0 B0, fun n => Equiv.refl _, fun θ x => rfl,
      ⟨OMA.S_mo_254600.coYonedaCoend _⟩, OMA.S_mo_254600.barDR A A0 B0, fun n x => rfl⟩,
   fun A A0 B0 => ⟨OMA.S_mo_254600.barBi A A0 B0, fun n k => Equiv.refl _, fun θ x => rfl,
      fun φ x => rfl, ⟨OMA.S_mo_254600.diagCoend _⟩, OMA.S_mo_254600.biDR A A0 B0, fun k x => rfl⟩,
   OMA.S_mo_254600.part3, OMA.S_mo_254600.part4⟩
