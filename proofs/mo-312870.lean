import OMAStatements.S_mo_312870
import Mathlib
-- Credit: @pankajarm

namespace X211w2F
open OMA.S_mo_312870

universe u v

instance homZero {Obj : Type u} (D : AddCat.{u, v} Obj) (X Y : Obj) : Zero (D.Hom X Y) :=
  ⟨D.zero X Y⟩
instance homAdd {Obj : Type u} (D : AddCat.{u, v} Obj) (X Y : Obj) : Add (D.Hom X Y) :=
  ⟨D.add⟩
instance homNeg {Obj : Type u} (D : AddCat.{u, v} Obj) (X Y : Obj) : Neg (D.Hom X Y) :=
  ⟨D.neg⟩

instance homACG {Obj : Type u} (D : AddCat.{u, v} Obj) (X Y : Obj) : AddCommGroup (D.Hom X Y) where
  add_assoc := D.add_assoc
  zero_add := D.zero_add
  add_zero := fun f => by
    show D.add f (D.zero X Y) = f
    rw [D.add_comm]; exact D.zero_add f
  add_comm := D.add_comm
  neg_add_cancel := D.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem hadd {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (f g : D.Hom X Y) :
    D.add f g = f + g := rfl
theorem hzero {Obj : Type u} (D : AddCat.{u, v} Obj) (X Y : Obj) :
    D.zero X Y = 0 := rfl
theorem hneg {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (f : D.Hom X Y) :
    D.neg f = -f := rfl

def compL {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g : D.Hom Y Z) :
    D.Hom X Y →+ D.Hom X Z := AddMonoidHom.mk' (D.comp g) (D.comp_add g)

def compR {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (f : D.Hom X Y) :
    D.Hom Y Z →+ D.Hom X Z := AddMonoidHom.mk' (fun g => D.comp g f) (fun g₁ g₂ => D.add_comp g₁ g₂ f)

theorem comp_zero' {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g : D.Hom Y Z) :
    D.comp g (0 : D.Hom X Y) = 0 := (compL D g).map_zero
theorem zero_comp' {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (f : D.Hom X Y) :
    D.comp (0 : D.Hom Y Z) f = 0 := (compR D f).map_zero
theorem comp_add' {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g : D.Hom Y Z) (f₁ f₂ : D.Hom X Y) :
    D.comp g (f₁ + f₂) = D.comp g f₁ + D.comp g f₂ := D.comp_add g f₁ f₂
theorem add_comp' {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g₁ g₂ : D.Hom Y Z) (f : D.Hom X Y) :
    D.comp (g₁ + g₂) f = D.comp g₁ f + D.comp g₂ f := D.add_comp g₁ g₂ f
theorem comp_neg' {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g : D.Hom Y Z) (f : D.Hom X Y) :
    D.comp g (-f) = -D.comp g f := (compL D g).map_neg f
theorem neg_comp' {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g : D.Hom Y Z) (f : D.Hom X Y) :
    D.comp (-g) f = -D.comp g f := (compR D f).map_neg g
theorem comp_sub' {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g : D.Hom Y Z) (f₁ f₂ : D.Hom X Y) :
    D.comp g (f₁ - f₂) = D.comp g f₁ - D.comp g f₂ := (compL D g).map_sub f₁ f₂
theorem sub_comp' {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g₁ g₂ : D.Hom Y Z) (f : D.Hom X Y) :
    D.comp (g₁ - g₂) f = D.comp g₁ f - D.comp g₂ f := (compR D f).map_sub g₁ g₂

theorem fromZero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (hX : D.id X = D.zero X X)
    (f : D.Hom X Y) : f = 0 := by
  rw [← D.comp_id f, hX, hzero, comp_zero']

theorem toZero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (hX : D.id X = D.zero X X)
    (f : D.Hom Y X) : f = 0 := by
  rw [← D.id_comp f, hX, hzero, zero_comp']

theorem finiteStage (I : DirPoset.{v}) (P : Int → I.Idx → Prop) (a b : Int) (i0 : I.Idx)
    (hup : ∀ n i j, I.le i j → P n i → P n j) (hout : ∀ n i, (n < a ∨ b < n) → I.le i0 i → P n i)
    (hin : ∀ n, ∃ i, P n i) : ∃ i, I.le i0 i ∧ ∀ n, P n i := by
  have claim : ∀ N : Nat, ∃ i, I.le i0 i ∧ ∀ n, n < a + N → P n i := by
    intro N
    induction N with
    | zero =>
      exact ⟨i0, I.refl i0, fun n hn => hout n i0 (Or.inl (by simpa using hn)) (I.refl i0)⟩
    | succ N ih =>
      obtain ⟨i, hi0, hi⟩ := ih
      obtain ⟨i', hi'⟩ := hin (a + N)
      obtain ⟨j, hij, hi'j⟩ := I.directed i i'
      refine ⟨j, I.trans hi0 hij, fun n hn => ?_⟩
      by_cases h : n < a + N
      · exact hup n i j hij (hi n h)
      · have : n = a + N := by push_cast at hn; omega
        subst this
        exact hup _ i' j hi'j hi'
  obtain ⟨i, hi0, hi⟩ := claim (b - a + 1).toNat
  refine ⟨i, hi0, fun n => ?_⟩
  by_cases h : n < a + ((b - a + 1).toNat : Int)
  · exact hi n h
  · exact hout n i (Or.inr (by omega)) hi0

section P1
variable {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v}) (X : ChainCx D) (a b : Int)
  (hb : IsBounded D X a b) (F : ChainDirSys D I) (c : ChainCocone D F)
  (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
include hb hcomp

theorem liftFam (deg : Int → Int) (f : ∀ n, D.Hom (X.obj n) (c.pt.obj (deg n))) :
    ∃ i, ∃ g : ∀ n, D.Hom (X.obj n) ((F.obj i).obj (deg n)),
      ∀ n, D.comp ((c.ι i).map (deg n)) (g n) = f n := by
  obtain ⟨i0⟩ := I.nonempty
  obtain ⟨i, _, hi⟩ := finiteStage I
    (fun n i => ∃ g : D.Hom (X.obj n) ((F.obj i).obj (deg n)), D.comp ((c.ι i).map (deg n)) g = f n)
    a b i0
    (fun n i j hij ⟨g, hg⟩ => ⟨D.comp ((F.map hij).map (deg n)) g, by
      rw [← D.comp_assoc, c.comm hij]; exact hg⟩)
    (fun n i hn _ => ⟨0, by rw [fromZero D (hb n hn) (f n)]; exact comp_zero' D _⟩)
    (fun n => (hcomp n (deg n)).1 (f n))
  choose g hg using hi
  exact ⟨i, g, hg⟩

theorem famEq (deg : Int → Int) (i j : I.Idx) (p : ∀ n, D.Hom (X.obj n) ((F.obj i).obj (deg n)))
    (q : ∀ n, D.Hom (X.obj n) ((F.obj j).obj (deg n)))
    (h : ∀ n, D.comp ((c.ι i).map (deg n)) (p n) = D.comp ((c.ι j).map (deg n)) (q n)) :
    ∃ (l : I.Idx) (h₁ : I.le i l) (h₂ : I.le j l),
      ∀ n, D.comp ((F.map h₁).map (deg n)) (p n) = D.comp ((F.map h₂).map (deg n)) (q n) := by
  obtain ⟨m, him, hjm⟩ := I.directed i j
  obtain ⟨l, hml, hl⟩ := finiteStage I
    (fun n l => I.le m l ∧ ∀ (h₁ : I.le i l) (h₂ : I.le j l),
      D.comp ((F.map h₁).map (deg n)) (p n) = D.comp ((F.map h₂).map (deg n)) (q n))
    a b m
    (fun n l l' hll' ⟨hml, heq⟩ => ⟨I.trans hml hll', fun h₁ h₂ => by
      have e1 : F.map h₁ = F.map (I.trans (I.trans him hml) hll') := rfl
      have e2 : F.map h₂ = F.map (I.trans (I.trans hjm hml) hll') := rfl
      rw [e1, e2, F.map_trans (I.trans him hml) hll', F.map_trans (I.trans hjm hml) hll',
        D.comp_assoc, D.comp_assoc, heq (I.trans him hml) (I.trans hjm hml)]⟩)
    (fun n l hn hml => ⟨hml, fun _ _ => by
      rw [fromZero D (hb n hn) (D.comp _ (p n)), fromZero D (hb n hn) (D.comp _ (q n))]⟩)
    (fun n => by
      have e : D.comp ((c.ι m).map (deg n)) (D.comp ((F.map him).map (deg n)) (p n)) =
          D.comp ((c.ι m).map (deg n)) (D.comp ((F.map hjm).map (deg n)) (q n)) := by
        rw [← D.comp_assoc, ← D.comp_assoc, c.comm, c.comm]; exact h n
      obtain ⟨l, hml, hl⟩ := (hcomp n (deg n)).2 m _ _ e
      refine ⟨l, hml, fun h₁ h₂ => ?_⟩
      have e1 : F.map h₁ = F.map (I.trans him hml) := rfl
      have e2 : F.map h₂ = F.map (I.trans hjm hml) := rfl
      rw [e1, e2, F.map_trans him hml, F.map_trans hjm hml, D.comp_assoc, D.comp_assoc]
      exact hl)
  exact ⟨l, I.trans him hml, I.trans hjm hml, fun n => (hl n).2 _ _⟩

theorem part1a (k : Int) :
    (∀ f : DgHom D X c.pt k, ∃ α : ColimDgHom D X F k, colimDgComp D X c k α = f) ∧
    (∀ α β : ColimDgHom D X F k, colimDgComp D X c k α = colimDgComp D X c k β → α = β) := by
  constructor
  · intro f
    obtain ⟨i, g, hg⟩ := liftFam D I X a b hb F c hcomp (fun n => n + k) f
    exact ⟨Quot.mk _ ⟨i, g⟩, funext hg⟩
  · intro α β h
    induction α using Quot.ind with | _ p =>
    induction β using Quot.ind with | _ q =>
    obtain ⟨i, p⟩ := p
    obtain ⟨j, q⟩ := q
    obtain ⟨l, h₁, h₂, hl⟩ := famEq D I X a b hb F c hcomp (fun n => n + k) i j p q (congrFun h)
    exact Quot.sound ⟨l, h₁, h₂, hl⟩

omit hb hcomp in
theorem cm_ext {Y Z : ChainCx D} (f g : ChainMap D Y Z) (h : ∀ n, f.map n = g.map n) : f = g := by
  cases f; cases g; congr; funext n; exact h n

theorem part1b :
    (∀ f : ChainMap D X c.pt, ∃ α : ColimChHom D X F, colimChComp D X c α = f) ∧
    (∀ α β : ColimChHom D X F, colimChComp D X c α = colimChComp D X c β → α = β) := by
  constructor
  · intro f
    obtain ⟨i, g, hg⟩ := liftFam D I X a b hb F c hcomp (fun n => n) f.map
    obtain ⟨j, hij, hj⟩ := finiteStage I
      (fun n j => I.le i j ∧ ∀ h : I.le i j,
        D.comp ((F.map h).map (n + 1)) (D.comp ((F.obj i).d n) (g n)) =
        D.comp ((F.map h).map (n + 1)) (D.comp (g (n + 1)) (X.d n)))
      a b i
      (fun n j j' hjj' ⟨hij, heq⟩ => ⟨I.trans hij hjj', fun h => by
        have e1 : F.map h = F.map (I.trans hij hjj') := rfl
        rw [e1, F.map_trans hij hjj', D.comp_assoc, D.comp_assoc, heq hij]⟩)
      (fun n j hn hij => ⟨hij, fun _ => by
        rw [fromZero D (hb n hn) (D.comp _ (D.comp _ (g n))),
          fromZero D (hb n hn) (D.comp _ (D.comp (g (n + 1)) _))]⟩)
      (fun n => by
        have e : D.comp ((c.ι i).map (n + 1)) (D.comp ((F.obj i).d n) (g n)) =
            D.comp ((c.ι i).map (n + 1)) (D.comp (g (n + 1)) (X.d n)) := by
          rw [← D.comp_assoc, ← (c.ι i).comm n, D.comp_assoc, hg n, f.comm n, ← D.comp_assoc, hg]
        obtain ⟨l, hil, hl⟩ := (hcomp n (n + 1)).2 i _ _ e
        exact ⟨l, hil, fun h => hl⟩)
    let G : ChainMap D X (F.obj j) :=
      { map := fun n => D.comp ((F.map hij).map n) (g n)
        comm := fun n => by
          rw [← D.comp_assoc, (F.map hij).comm n, D.comp_assoc, (hj n).2 hij, D.comp_assoc] }
    refine ⟨Quot.mk _ ⟨j, G⟩, cm_ext D _ _ (fun n => ?_)⟩
    show D.comp ((c.ι j).map n) (D.comp ((F.map hij).map n) (g n)) = f.map n
    rw [← D.comp_assoc, c.comm hij]; exact hg n
  · intro α β h
    induction α using Quot.ind with | _ p =>
    induction β using Quot.ind with | _ q =>
    obtain ⟨i, p⟩ := p
    obtain ⟨j, q⟩ := q
    have h' : ∀ n, D.comp ((c.ι i).map n) (p.map n) = D.comp ((c.ι j).map n) (q.map n) :=
      fun n => congrArg (fun φ => ChainMap.map φ n) h
    obtain ⟨l, h₁, h₂, hl⟩ := famEq D I X a b hb F c hcomp (fun n => n) i j p.map q.map h'
    exact Quot.sound ⟨l, h₁, h₂, hl⟩

omit hb hcomp in
theorem htpy_equiv {Y Z : ChainCx D} : Equivalence (ChainHtpy D (X := Y) (Y := Z)) := by
  refine ⟨fun f => ⟨fun _ => 0, fun n => ?_⟩, fun {f g} ⟨h, hh⟩ => ⟨fun n => -h n, fun n => ?_⟩,
    fun {f g k} ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨fun n => h₁ n + h₂ n, fun n => ?_⟩⟩
  · simp only [hadd, hneg]
    rw [comp_zero', zero_comp', add_neg_cancel, add_zero]
  · have := hh n
    simp only [hadd, hneg] at this ⊢
    rw [comp_neg', neg_comp', ← neg_add, ← this]; abel
  · have e1 := hh₁ n
    have e2 := hh₂ n
    simp only [hadd, hneg] at e1 e2 ⊢
    rw [comp_add', add_comp']
    calc f.map (n + 1) + -k.map (n + 1)
        = (f.map (n + 1) + -g.map (n + 1)) + (g.map (n + 1) + -k.map (n + 1)) := by abel
      _ = _ := by rw [e1, e2]; abel

theorem part1c :
    (∀ φ : KHom D X c.pt, ∃ α : ColimKHom D X F, colimKComp D X c α = φ) ∧
    (∀ α β : ColimKHom D X F, colimKComp D X c α = colimKComp D X c β → α = β) := by
  constructor
  · intro φ
    induction φ using Quot.ind with | _ f =>
    obtain ⟨α, hα⟩ := (part1b D I X a b hb F c hcomp).1 f
    induction α using Quot.ind with | _ p =>
    exact ⟨Quot.mk _ p, by rw [← hα]; rfl⟩
  · intro α β h
    induction α using Quot.ind with | _ p =>
    induction β using Quot.ind with | _ q =>
    obtain ⟨i, p⟩ := p
    obtain ⟨j, q⟩ := q
    have hq := Quot.eqvGen_exact h
    obtain ⟨H, hH⟩ := (htpy_equiv D).eqvGen_iff.mp hq
    obtain ⟨m0, him0, hjm0⟩ := I.directed i j
    obtain ⟨m, hm0m, hm⟩ := finiteStage I
      (fun n l => ∃ g : D.Hom (X.obj (n + 1)) ((F.obj l).obj n), D.comp ((c.ι l).map n) g = H n)
      (a - 1) (b - 1) m0
      (fun n l l' hll' ⟨g, hg⟩ => ⟨D.comp ((F.map hll').map n) g, by
        rw [← D.comp_assoc, c.comm hll']; exact hg⟩)
      (fun n l hn _ => ⟨0, by
        rw [fromZero D (hb (n + 1) (by omega)) (H n)]; exact comp_zero' D _⟩)
      (fun n => (hcomp (n + 1) n).1 (H n))
    choose G hG using hm
    have him : I.le i m := I.trans him0 hm0m
    have hjm : I.le j m := I.trans hjm0 hm0m
    let E : ∀ n : Int, D.Hom (X.obj (n + 1)) ((F.obj m).obj (n + 1)) := fun n =>
      D.comp ((F.map him).map (n + 1)) (p.map (n + 1)) - D.comp ((F.map hjm).map (n + 1)) (q.map (n + 1)) -
        (D.comp ((F.obj m).d n) (G n) + D.comp (G (n + 1)) (X.d (n + 1)))
    have hE : ∀ n, D.comp ((c.ι m).map (n + 1)) (E n) = 0 := by
      intro n
      have e := hH n
      simp only [hadd, hneg, chainMapComp] at e
      simp only [E, comp_sub', comp_add']
      rw [← D.comp_assoc, c.comm, ← D.comp_assoc, c.comm, ← D.comp_assoc, ← (c.ι m).comm n,
        D.comp_assoc, hG, ← D.comp_assoc, hG, ← sub_eq_add_neg] at *
      rw [e, sub_self]
    obtain ⟨l, hml, hl⟩ := finiteStage I
      (fun n l => I.le m l ∧ ∀ h : I.le m l, D.comp ((F.map h).map (n + 1)) (E n) = 0)
      (a - 1) (b - 1) m
      (fun n l l' hll' ⟨hml, heq⟩ => ⟨I.trans hml hll', fun h => by
        have e1 : F.map h = F.map (I.trans hml hll') := rfl
        rw [e1, F.map_trans hml hll', D.comp_assoc, heq hml]; exact comp_zero' D _⟩)
      (fun n l hn hml => ⟨hml, fun _ => fromZero D (hb (n + 1) (by omega)) _⟩)
      (fun n => by
        have e : D.comp ((c.ι m).map (n + 1)) (E n) = D.comp ((c.ι m).map (n + 1)) 0 := by
          rw [hE, comp_zero']
        obtain ⟨l, hml, hl⟩ := (hcomp (n + 1) (n + 1)).2 m _ _ e
        refine ⟨l, hml, fun h => ?_⟩
        have hl' : D.comp ((F.map hml).map (n + 1)) (E n) = D.comp ((F.map hml).map (n + 1)) 0 := hl
        rw [show F.map h = F.map hml from rfl, hl']; exact comp_zero' D _)
    refine Quot.sound ⟨l, I.trans him hml, I.trans hjm hml,
      fun n => D.comp ((F.map hml).map n) (G n), fun n => ?_⟩
    have e := (hl n).2 hml
    simp only [E, comp_sub', comp_add', sub_eq_zero] at e
    simp only [hadd, hneg, chainMapComp]
    rw [F.map_trans him hml, F.map_trans hjm hml, D.comp_assoc, D.comp_assoc, ← sub_eq_add_neg, e,
      ← D.comp_assoc _ ((F.obj m).d n), ← (F.map hml).comm n, D.comp_assoc,
      ← D.comp_assoc _ (G (n + 1))]

end P1

theorem linZero {V W : F2Vec.{v}} (L : F2Lin V W) : L.toFun V.zero = W.zero := by
  have h := L.map_add V.zero V.zero
  rw [V.zero_add] at h
  rw [W.add_self] at h
  exact h

theorem linExt {V W : F2Vec.{v}} (f g : F2Lin V W) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem finCombine (I : DirPoset.{v}) (T : Type*) [Finite T] (P : T → I.Idx → Prop)
    (hup : ∀ t i j, I.le i j → P t i → P t j) (hin : ∀ t, ∃ i, P t i) : ∃ i, ∀ t, P t i := by
  classical
  haveI := Fintype.ofFinite T
  have claim : ∀ s : Finset T, ∃ i, ∀ t ∈ s, P t i := by
    intro s
    induction s using Finset.induction_on with
    | empty => obtain ⟨i0⟩ := I.nonempty; exact ⟨i0, fun t ht => absurd ht (Finset.notMem_empty t)⟩
    | insert t s _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨i', hi'⟩ := hin t
      obtain ⟨j, hij, hi'j⟩ := I.directed i i'
      refine ⟨j, fun t' ht' => ?_⟩
      rcases Finset.mem_insert.mp ht' with h | h
      · subst h; exact hup _ _ _ hi'j hi'
      · exact hup _ _ _ hij (hi t' h)
  obtain ⟨i, hi⟩ := claim Finset.univ
  exact ⟨i, fun t => hi t (Finset.mem_univ t)⟩

theorem finiteOfDim (V : F2Vec.{v}) (hV : IsFinDim2 V) : Finite V.Carrier := by
  obtain ⟨n, e, e', h1, _⟩ := hV
  haveI : Finite (finVec2.{v} n).Carrier := by
    show Finite (ULift (Fin n → Bool)); infer_instance
  exact Finite.of_injective e.toFun (fun x y hxy => by rw [← h1 x, ← h1 y, hxy])

theorem part2a (V : F2Vec.{v}) (hV : IsFinDim2 V) (I : DirPoset.{v})
    (F : DirSys Vect2Cat.{v} I) (c : Cocone Vect2Cat.{v} F) (hc : IsF2Colim c) :
    IsCompactAt Vect2Cat.{v} V c := by
  have := finiteOfDim V hV
  have ccomm : ∀ {i j} (h : I.le i j) (x : (F.obj i).Carrier),
      (c.ι j).toFun ((F.map h).toFun x) = (c.ι i).toFun x :=
    fun h x => congrArg (fun φ => F2Lin.toFun φ x) (c.comm h)
  have ftrans : ∀ {i j k} (hij : I.le i j) (hjk : I.le j k) (x : (F.obj i).Carrier),
      (F.map (I.trans hij hjk)).toFun x = (F.map hjk).toFun ((F.map hij).toFun x) :=
    fun hij hjk x => congrArg (fun φ => F2Lin.toFun φ x) (F.map_trans hij hjk)
  constructor
  · intro f
    obtain ⟨i, hi⟩ := finCombine I V.Carrier
      (fun v i => ∃ x : (F.obj i).Carrier, (c.ι i).toFun x = f.toFun v)
      (fun v i j hij ⟨x, hx⟩ => ⟨(F.map hij).toFun x, by rw [ccomm]; exact hx⟩)
      (fun v => hc.1 (f.toFun v))
    choose g hg using hi
    obtain ⟨j, hj⟩ := finCombine I (V.Carrier × V.Carrier)
      (fun vw j => I.le i j ∧ ∀ h : I.le i j, (F.map h).toFun (g (V.add vw.1 vw.2)) =
        (F.map h).toFun ((F.obj i).add (g vw.1) (g vw.2)))
      (fun vw j j' hjj' ⟨hij, heq⟩ => ⟨I.trans hij hjj', fun h => by
        rw [show F.map h = F.map (I.trans hij hjj') from rfl, ftrans hij hjj', ftrans hij hjj', heq hij]⟩)
      (fun vw => by
        have e : (c.ι i).toFun (g (V.add vw.1 vw.2)) = (c.ι i).toFun ((F.obj i).add (g vw.1) (g vw.2)) := by
          rw [(c.ι i).map_add, hg, hg, hg, f.map_add]
        obtain ⟨j, hij, hj⟩ := hc.2 i _ _ e
        exact ⟨j, hij, fun h => hj⟩)
    obtain ⟨v0⟩ : Nonempty V.Carrier := ⟨V.zero⟩
    have hij : I.le i j := (hj (v0, v0)).1
    refine ⟨j, ⟨fun v => (F.map hij).toFun (g v), fun v w => by
      rw [(hj (v, w)).2 hij, (F.map hij).map_add]⟩, ?_⟩
    apply linExt
    intro v
    show (c.ι j).toFun ((F.map hij).toFun (g v)) = f.toFun v
    rw [ccomm]; exact hg v
  · intro i f₁ f₂ h
    obtain ⟨j, hj⟩ := finCombine I V.Carrier
      (fun v j => I.le i j ∧ ∀ h : I.le i j, (F.map h).toFun (f₁.toFun v) = (F.map h).toFun (f₂.toFun v))
      (fun v j j' hjj' ⟨hij, heq⟩ => ⟨I.trans hij hjj', fun h => by
        rw [show F.map h = F.map (I.trans hij hjj') from rfl, ftrans hij hjj', ftrans hij hjj', heq hij]⟩)
      (fun v => by
        have e : (c.ι i).toFun (f₁.toFun v) = (c.ι i).toFun (f₂.toFun v) :=
          congrArg (fun φ => F2Lin.toFun φ v) h
        obtain ⟨j, hij, hj⟩ := hc.2 i _ _ e
        exact ⟨j, hij, fun h => hj⟩)
    have hij : I.le i j := (hj V.zero).1
    exact ⟨j, hij, linExt _ _ (fun v => (hj v).2 hij)⟩

theorem part4 (I : DirPoset.{v}) (F : ChainDirSys Vect2Cat.{v} I)
    (c : ChainCocone Vect2Cat.{v} F) (hc : ∀ n : Int, IsF2Colim (c.deg n)) (n : Int) :
      (∀ z : (c.pt.obj n).Carrier, (c.pt.d n).toFun z = (c.pt.obj (n + 1)).zero →
        ∃ (i : I.Idx) (x : ((F.obj i).obj n).Carrier),
          ((F.obj i).d n).toFun x = ((F.obj i).obj (n + 1)).zero ∧
          ((c.ι i).map n).toFun x = z) ∧
      (∀ (i : I.Idx) (x : ((F.obj i).obj (n + 1)).Carrier) (y : (c.pt.obj n).Carrier),
        (c.pt.d n).toFun y = ((c.ι i).map (n + 1)).toFun x →
        ∃ (j : I.Idx) (hij : I.le i j) (w : ((F.obj j).obj n).Carrier),
          ((F.obj j).d n).toFun w = ((F.map hij).map (n + 1)).toFun x) := by
  have ccomm : ∀ {i j} (h : I.le i j) (m : Int) (x : ((F.obj i).obj m).Carrier),
      ((c.ι j).map m).toFun (((F.map h).map m).toFun x) = ((c.ι i).map m).toFun x :=
    fun h m x => congrArg (fun φ => F2Lin.toFun φ x) (c.comm h m)
  have ftrans : ∀ {i j k} (hij : I.le i j) (hjk : I.le j k) (m : Int) (x : ((F.obj i).obj m).Carrier),
      ((F.map (I.trans hij hjk)).map m).toFun x = ((F.map hjk).map m).toFun (((F.map hij).map m).toFun x) :=
    fun hij hjk m x => congrArg (fun φ => F2Lin.toFun φ x) (F.map_trans hij hjk m)
  have icomm : ∀ i (x : ((F.obj i).obj n).Carrier),
      (c.pt.d n).toFun (((c.ι i).map n).toFun x) = ((c.ι i).map (n + 1)).toFun (((F.obj i).d n).toFun x) :=
    fun i x => congrArg (fun φ => F2Lin.toFun φ x) ((c.ι i).comm n)
  have fcomm : ∀ {i j} (h : I.le i j) (x : ((F.obj i).obj n).Carrier),
      ((F.obj j).d n).toFun (((F.map h).map n).toFun x) = ((F.map h).map (n + 1)).toFun (((F.obj i).d n).toFun x) :=
    fun h x => congrArg (fun φ => F2Lin.toFun φ x) ((F.map h).comm n)
  constructor
  · intro z hz
    obtain ⟨i, x, hx⟩ := (hc n).1 z
    change ((F.obj i).obj n).Carrier at x
    change ((c.ι i).map n).toFun x = z at hx
    have e : ((c.ι i).map (n + 1)).toFun (((F.obj i).d n).toFun x) =
        ((c.ι i).map (n + 1)).toFun ((F.obj i).obj (n + 1)).zero := by
      rw [← icomm, linZero]; show (c.pt.d n).toFun ((c.ι i).map n |>.toFun x) = _; rw [hx, hz]
    obtain ⟨j, hij, hj⟩ := (hc (n + 1)).2 i _ _ e
    refine ⟨j, ((F.map hij).map n).toFun x, ?_, ?_⟩
    · rw [fcomm]
      have hj' : ((F.map hij).map (n + 1)).toFun (((F.obj i).d n).toFun x) =
          ((F.map hij).map (n + 1)).toFun ((F.obj i).obj (n + 1)).zero := hj
      rw [hj', linZero]
    · rw [ccomm]; exact hx
  · intro i x y hy
    obtain ⟨i', w0, hw0⟩ := (hc n).1 y
    change ((F.obj i').obj n).Carrier at w0
    change ((c.ι i').map n).toFun w0 = y at hw0
    obtain ⟨m, him, hi'm⟩ := I.directed i i'
    let w1 := ((F.map hi'm).map n).toFun w0
    have e : ((c.ι m).map (n + 1)).toFun (((F.obj m).d n).toFun w1) =
        ((c.ι m).map (n + 1)).toFun (((F.map him).map (n + 1)).toFun x) := by
      rw [← icomm, ccomm, ccomm]
      rw [hw0, hy]
    obtain ⟨j, hmj, hj⟩ := (hc (n + 1)).2 m _ _ e
    refine ⟨j, I.trans him hmj, ((F.map hmj).map n).toFun w1, ?_⟩
    rw [fcomm, ftrans him hmj]
    exact hj

def sp (b : Bool) : F2Vec.{v} where
  Carrier := ULift.{v} {x : Bool // b = true ∨ x = false}
  zero := ⟨⟨false, Or.inr rfl⟩⟩
  add x y := ⟨⟨xor x.down.1 y.down.1, by
    rcases x.down.2 with h | h
    · exact Or.inl h
    · rcases y.down.2 with h' | h'
      · exact Or.inl h'
      · right; rw [h, h']; rfl⟩⟩
  add_assoc x y z := by
    apply ULift.ext; apply Subtype.ext; simp [Bool.xor_assoc]
  add_comm x y := by
    apply ULift.ext; apply Subtype.ext; simp [Bool.xor_comm]
  zero_add x := by
    apply ULift.ext; apply Subtype.ext; simp
  add_self x := by
    apply ULift.ext; apply Subtype.ext; simp

theorem spExt {b : Bool} (x y : (sp.{v} b).Carrier) (h : x.down.1 = y.down.1) : x = y := by
  apply ULift.ext; apply Subtype.ext; exact h

theorem spFalse (x : (sp.{v} false).Carrier) : x.down.1 = false :=
  x.down.2.resolve_left (by simp)

def incl (b b' : Bool) (h : b = true → b' = true) : F2Lin (sp.{v} b) (sp.{v} b') :=
  ⟨fun x => ⟨⟨x.down.1, by
    rcases x.down.2 with hb | hx
    · exact Or.inl (h hb)
    · exact Or.inr hx⟩⟩, fun _ _ => rfl⟩

def inR (N : Nat) (n : Int) : Bool := decide (-(N : Int) ≤ n ∧ n ≤ N)

def truncCx (N : Nat) : ChainCx Vect2Cat.{v} where
  obj n := sp (inR N n)
  d n := Vect2Cat.zero _ _
  d_sq n := rfl

def ptCx : ChainCx Vect2Cat.{v} where
  obj _ := sp true
  d n := Vect2Cat.zero _ _
  d_sq n := rfl

theorem inR_mono {N M : Nat} (h : N ≤ M) (n : Int) : inR N n = true → inR M n = true := by
  simp only [inR, decide_eq_true_eq]; omega

def wF : ChainDirSys Vect2Cat.{v} natDirPoset.{v} where
  obj N := truncCx N.down
  map {N M} h := { map := fun n => incl _ _ (inR_mono h n), comm := fun n => rfl }
  map_refl i n := rfl
  map_trans hij hjk n := rfl

def wC : ChainCocone Vect2Cat.{v} wF.{v} where
  pt := ptCx
  ι N := { map := fun n => incl (inR N.down n) true (fun _ => rfl), comm := fun n => rfl }
  comm h n := rfl

theorem spDim (b : Bool) : IsFinDim2 (sp.{v} b) := by
  cases b
  · refine ⟨0, ⟨fun _ => ⟨Fin.elim0⟩, fun _ _ => ?_⟩, ⟨fun _ => (sp false).zero, fun _ _ => ?_⟩,
      fun x => ?_, fun y => ?_⟩
    · apply ULift.ext; funext k; exact Fin.elim0 k
    · apply spExt; rfl
    · apply spExt; rw [spFalse x]; rfl
    · apply ULift.ext; funext k; exact Fin.elim0 k
  · refine ⟨1, ⟨fun x => ⟨fun _ => x.down.1⟩, fun _ _ => rfl⟩,
      ⟨fun y => ⟨⟨y.down 0, Or.inl rfl⟩⟩, fun _ _ => rfl⟩, fun x => ?_, fun y => ?_⟩
    · apply spExt; rfl
    · apply ULift.ext; funext k
      have : k = 0 := Subsingleton.elim _ _
      subst this; rfl

def oneT : (sp.{v} true).Carrier := ⟨⟨true, Or.inl rfl⟩⟩

theorem part23 :
     (∃ (F : ChainDirSys Vect2Cat.{v} natDirPoset.{v})
        (c : ChainCocone Vect2Cat.{v} F),
        (∀ n : Int, IsFinDim2 (c.pt.obj n)) ∧
        (∀ N : natDirPoset.{v}.Idx,
          IsBounded Vect2Cat.{v} (F.obj N) (-(Int.ofNat N.down)) (Int.ofNat N.down) ∧
          (∀ n : Int, IsFinDim2 ((F.obj N).obj n))) ∧
        (∀ n : Int, IsF2Colim (c.deg n)) ∧
        (¬ ∃ α : ColimKHom Vect2Cat.{v} c.pt F,
            colimKComp Vect2Cat.{v} c.pt c α = kHomMk Vect2Cat.{v} (chainMapId Vect2Cat.{v} c.pt)) ∧
        (∀ a b : Int, ¬ IsBounded Vect2Cat.{v} c.pt a b)) := by
  refine ⟨wF, wC, fun n => spDim true, fun N => ⟨fun n hn => ?_, fun n => spDim _⟩,
    fun n => ⟨fun y => ?_, fun i x₁ x₂ h => ?_⟩, ?_, fun a b hb => ?_⟩
  · have hf : inR N.down n = false := by
      simp only [inR, decide_eq_false_iff_not, not_and_or, not_le]
      simp only [Int.ofNat_eq_natCast] at hn; omega
    apply linExt
    intro x
    change (sp (inR N.down n)).Carrier at x
    show x = (sp (inR N.down n)).zero
    apply spExt
    exact x.down.2.resolve_left (by rw [hf]; simp)
  · refine ⟨⟨n.natAbs⟩, ⟨⟨y.down.1, Or.inl ?_⟩⟩, ?_⟩
    · simp only [inR, decide_eq_true_eq]; omega
    · apply spExt; rfl
  · refine ⟨i, natDirPoset.refl i, ?_⟩
    have : x₁ = x₂ := by
      apply spExt
      exact congrArg (fun y => (ULift.down y).1) h
    rw [this]
  · rintro ⟨α, hα⟩
    induction α using Quot.ind with | _ p =>
    obtain ⟨N, g⟩ := p
    have hq := Quot.eqvGen_exact hα
    obtain ⟨H, hH⟩ := (htpy_equiv Vect2Cat.{v}).eqvGen_iff.mp hq
    have e := congrArg (fun φ : F2Lin (sp.{v} true) (sp.{v} true) => ((F2Lin.toFun φ) oneT).down.1) (hH (N.down : Int))
    have hlin : (H ((N.down : Int) + 1)).toFun (sp.{v} true).zero = (sp.{v} true).zero :=
      linZero (H ((N.down : Int) + 1))
    have hg : ((g.map ((N.down : Int) + 1)).toFun oneT).down.1 = false := by
      have hf : inR N.down ((N.down : Int) + 1) = false := by
        simp only [inR, decide_eq_false_iff_not, not_and_or, not_le]; omega
      have := ((g.map ((N.down : Int) + 1)).toFun oneT).down.2
      exact this.resolve_left (by rw [hf]; simp)
    simp only [chainMapComp, chainMapId, Vect2Cat, wC, incl] at e
    change xor ((g.map ((N.down : Int) + 1)).toFun oneT).down.1 true =
      xor false ((H ((N.down : Int) + 1)).toFun (sp true).zero).down.1 at e
    rw [hg, hlin] at e
    exact absurd e (by decide)
  · have := congrArg (fun φ : F2Lin (sp.{v} true) (sp.{v} true) => ((F2Lin.toFun φ) oneT).down.1) (hb (b + 1) (Or.inr (by omega)))
    change true = false at this
    exact absurd this (by decide)

end X211w2F

theorem OMA.solution : type_of% @OMA.S_mo_312870.main :=
  ⟨fun Obj D I X a b hb F c hcomp => ⟨fun k => X211w2F.part1a D I X a b hb F c hcomp k,
      X211w2F.part1b D I X a b hb F c hcomp, X211w2F.part1c D I X a b hb F c hcomp⟩,
    ⟨fun V hV I F c hc => X211w2F.part2a V hV I F c hc, X211w2F.part23⟩,
    fun I F c hc n => X211w2F.part4 I F c hc n⟩

