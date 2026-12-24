import OMAStatements.S_mo_100670
import Mathlib
open OMA.S_mo_100670
namespace Aux
local instance (A : AbGrp) : Zero A.G := ⟨A.zero⟩
local instance (A : AbGrp) : Add A.G := ⟨A.add⟩
local instance (A : AbGrp) : Neg A.G := ⟨A.neg⟩
local instance (A : AbGrp) : AddCommGroup A.G where
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel x := (A.add_comm _ _).trans (A.add_neg_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

variable (M : MixedComplex)
def b (n : ℕ) : (M.deg (n+1)).G →+ (M.deg n).G :=
  AddMonoidHom.mk' (M.b n) (M.b_add n)
def B (n : ℕ) : (M.deg n).G →+ (M.deg (n+1)).G :=
  AddMonoidHom.mk' (M.B n) (M.B_add n)

lemma hz (n) (x : HHCycle M n) :
    hhMk M n x = hhZero M n ↔ ∃ z, hhVal M n x = b M n z := by
  have h : hhVal M n (hhCycleZero M n) = 0 := by cases n <;> rfl
  refine Iff.trans ⟨Quotient.exact, Quotient.sound⟩ ?_
  change (∃ z, hhVal M n x + -hhVal M n (hhCycleZero M n) = b M n z) ↔ _
  rw [h, neg_zero, add_zero]

lemma cz (n) (x : HCCycle M n) :
    hcMk M n x = hcZero M n ↔ ∃ z, hcVal M n x = ccDiff M n z := by
  have h : hcVal M n (hcCycleZero M n) = 0 := by cases n <;> rfl
  refine Iff.trans ⟨Quotient.exact, Quotient.sound⟩ ?_
  change (∃ z, hcVal M n x + -hcVal M n (hcCycleZero M n) = ccDiff M n z) ↔ _
  rw [h, neg_zero, add_zero]

abbrev C (n) := (ccAbGrp M n).G
abbrev D (n) := (M.deg n).G

def tailC (n) (x : HCCycle M (n+2)) : HCCycle M n := by
  cases n
  · exact x.val.2
  · exact ⟨x.val.2, congrArg Prod.snd x.property⟩

lemma tv (n) (x : HCCycle M (n+2)) : hcVal M n (tailC M n x) = x.val.2 := by
  cases n <;> rfl

lemma sm (n) (x : HCCycle M (n+2)) :
    sbiS M n (hcMk M _ x) = hcMk M n (tailC M n x) := by cases n <;> rfl

lemma headD (n) (x : C M (n+2)) : ccHead M (n+1) (ccDiff M (n+1) x) =
    b M (n+1) x.1 + B M n (ccHead M n x.2) := by cases n <;> rfl

lemma closed (n) (x : HCCycle M (n+2)) :
    b M (n+1) x.val.1 + B M n (ccHead M n x.val.2) = 0 := by
  rw [← headD, x.property]
  cases n <;> rfl

def liftC (n) (x : HCCycle M n) (u : D M (n+2))
    (h : b M (n+1) u + B M n (ccHead M n (hcVal M n x)) = 0) :
    HCCycle M (n+2) :=
  ⟨(u, hcVal M n x), by
    cases n
    · exact h
    · exact Prod.ext h x.property⟩

lemma sl (n) (x : HCCycle M n) (u) (h) :
    sbiS M n (hcMk M _ (liftC M n x u h)) = hcMk M n x := by cases n <;> rfl

lemma bd (n) (z : C M (n+1)) :
    b M (n+1) (B M (n+1) (ccHead M (n+1) z)) +
      B M n (ccHead M n (ccDiff M n z)) = 0 := by
  suffices B M n (ccHead M n (ccDiff M n z)) = B M n (b M n (ccHead M (n+1) z)) by
    rw [this]
    exact M.bB_anticomm _ _
  cases n with
  | zero => rfl
  | succ n =>
    rw [headD, map_add, show B M (n+1) (B M n (ccHead M n z.2)) = 0 from M.B_sq _ _, add_zero]
    rfl

lemma exS (n) (x : HC M (n+2)) :
    sbiS M n x = hcZero M n ↔ ∃ y, sbiI M (n+2) y = x := by
  constructor
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    change sbiS M n (hcMk M _ x) = _ → _
    rw [sm, cz, tv]
    rintro ⟨z,hz⟩
    have e := closed M n x
    rw [hz] at e
    let v := B M (n+1) (ccHead M (n+1) z)
    have hv : b M (n+1) (x.val.1 - v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact add_right_cancel (e.trans (bd M n z).symm)
    refine ⟨hhMk M _ ⟨_,hv⟩, Eq.symm (Quotient.sound ⟨(0,z), Prod.ext ?_ ?_⟩)⟩
    · change x.val.1 + -(x.val.1 - v) = b M (n+2) 0 + v
      rw [map_zero]
      abel
    · change x.val.2 + -(0 : C M n) = ccDiff M n z
      simpa using hz
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    cases n <;> rfl

lemma bz (n) (x : HCCycle M n) :
    sbiB M n (hcMk M n x) = hhZero M (n+1) ↔
    ∃ z, B M n (ccHead M n (hcVal M n x)) = b M (n+1) z := by
  unfold sbiB hcMk
  dsimp only [Quotient.lift_mk]
  exact hz M _ _

lemma exB (n) (x : HC M n) :
    sbiB M n x = hhZero M (n+1) ↔ ∃ y, sbiS M n y = x := by
  constructor
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    intro h
    obtain ⟨z,hz⟩ := (bz M n x).mp h
    exact ⟨_, sl M n x (-z) (by rw [map_neg, hz, neg_add_cancel])⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    change sbiB M n (sbiS M n (hcMk M _ y)) = _
    rw [sm, bz, tv]
    exact ⟨-y.val.1, by rw [map_neg]; exact eq_neg_of_add_eq_zero_right (closed M n y)⟩

lemma iz (n) (x : HHCycle M (n+1)) :
    sbiI M (n+1) (hhMk M _ x) = hcZero M (n+1) ↔
    ∃ (z : D M (n+2)) (y : HCCycle M n),
      x.val = b M (n+1) z + B M n (ccHead M n (hcVal M n y)) := by
  cases n with
  | zero =>
    change hcMk M 1 ⟨x.val,x.property⟩ = _ ↔ _
    erw [cz]
    exact ⟨fun ⟨⟨z,y⟩,h⟩ => ⟨z,y,h⟩, fun ⟨z,y,h⟩ => ⟨(z,y),h⟩⟩
  | succ n =>
    unfold sbiI hhMk
    dsimp only [Quotient.lift_mk]
    erw [cz]
    exact ⟨fun ⟨z,h⟩ => ⟨z.1,⟨z.2,(congrArg Prod.snd h).symm⟩,congrArg Prod.fst h⟩,
      fun ⟨z,y,h⟩ => ⟨(z,y.val),Prod.ext h y.property.symm⟩⟩

lemma exI (n) (x : HH M (n+1)) :
    sbiI M (n+1) x = hcZero M (n+1) ↔ ∃ y, sbiB M n y = x := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  change sbiI M (n+1) (hhMk M _ x) = _ ↔ _
  rw [iz]
  constructor
  · rintro ⟨z,y,h⟩
    refine ⟨hcMk M _ y, Eq.symm (Quotient.sound ⟨z,?_⟩)⟩
    change x.val + -B M n (ccHead M n (hcVal M n y)) = b M (n+1) z
    rw [h, add_neg_cancel_right]
  · rintro ⟨y,h⟩
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    obtain ⟨z,hz⟩ := Quotient.exact h.symm
    refine ⟨z,y,?_⟩
    change x.val + -B M n (ccHead M n (hcVal M n y)) = b M (n+1) z at hz
    rw [← hz, add_assoc, neg_add_cancel, add_zero]

lemma i0 : Function.Injective (sbiI M 0) ∧ Function.Surjective (sbiI M 0) := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    exact fun h => Quotient.sound (Quotient.exact h)
  · intro x
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    exact ⟨hhMk M 0 x,rfl⟩

lemma contract (H : MixedHomotopy M) (n) (x : HCCycle M (n+2)) :
    ∃ z, ccDiff M n z = x.val.2 ∧ ccHead M (n+1) z = H.h (n+1) x.val.1 := by
  let f (k) : D M (k+1) →+ D M k := AddMonoidHom.mk' (H.h k) (H.h_add k)
  have he : b M n (f (n+1) x.val.1) = f n (B M n (ccHead M n x.val.2)) := by
    have e : b M n (f (n+1) x.val.1) + f n (b M (n+1) x.val.1) = 0 := H.bh_hb _ _
    rw [eq_neg_of_add_eq_zero_left (closed M n x), map_neg, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e
  cases n with
  | zero =>
    exact ⟨_,he.trans (H.hB_zero _),rfl⟩
  | succ n =>
    cases n with
    | zero =>
      refine ⟨(f 2 x.val.1, f 0 x.val.2), ?_, rfl⟩
      change b M 1 (f 2 x.val.1) + B M 0 (f 0 x.val.2) = _
      rw [he, add_comm]
      exact H.Bh_hB _ _
    | succ k =>
      obtain ⟨z,hz,hh⟩ := contract H k (tailC M (k+2) x)
      refine ⟨(f (k+3) x.val.1,z),?_,rfl⟩
      apply Prod.ext
      · change b M (k+2) (f (k+3) x.val.1) + B M (k+1) (ccHead M (k+1) z) = _
        rw [he, hh]
        exact (add_comm _ _).trans (H.Bh_hB _ _)
      · exact hz

lemma vanish (H : Nonempty (MixedHomotopy M)) (n) (x : HC M (n+2)) :
    sbiS M n x = hcZero M n := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨z,h,_⟩ := contract M H.some n x
  change sbiS M n (hcMk M _ x) = _
  rw [sm,cz,tv]
  exact ⟨z,h.symm⟩

lemma sz (n) : sbiS M n (hcZero M (n+2)) = hcZero M n := by cases n <;> rfl

lemma tower (u : D M 0) (hu : B M 0 u = 0) (hn : hcMk M 0 u ≠ hcZero M 0) (m : ℕ) :
    (∃ x : HC M (2*m), x ≠ hcZero M _) ∧
    (∃ x, sbiS M (2*m) x ≠ hcZero M _) := by
  have aux (k : ℕ) : ∃ x : HCCycle M (2*k),
      B M _ (ccHead M _ (hcVal M _ x)) = 0 ∧ hcMk M _ x ≠ hcZero M _ := by
    induction k with
    | zero => exact ⟨u,hu,hn⟩
    | succ k ih =>
      rw [Nat.mul_succ]
      obtain ⟨x,h,g⟩ := ih
      have e := sl M (2*k) x 0 (by rw [map_zero,h,add_zero])
      refine ⟨liftC M _ x 0 (by rw [map_zero,h,add_zero]),map_zero _,fun t => g ?_⟩
      exact e.symm.trans ((congrArg (sbiS M _) t).trans (sz M _))
  obtain ⟨x,h,g⟩ := aux m
  exact ⟨⟨_,g⟩,⟨_, (sl M _ x 0 (by rw [map_zero,h,add_zero])).symm ▸ g⟩⟩

lemma aug (K : AbGrp) (i : MixedMorph (groundMixed K) M)
    (p : MixedMorph M (groundMixed K)) (r : ∀ n x, p.f n (i.f n x) = x)
    (h : ∃ k : K.G, k ≠ K.zero) (m : ℕ) :
    (∃ x : HC M (2*m), x ≠ hcZero M _) ∧
    (∃ x, sbiS M (2*m) x ≠ hcZero M _) := by
  obtain ⟨k,hk⟩ := h
  apply tower M (i.f 0 k)
  · exact (i.f_B 0 k).symm.trans (map_zero (AddMonoidHom.mk' (i.f 1) (i.f_add 1)))
  · intro e
    obtain ⟨z,hz⟩ := (cz M _ _).mp e
    exact hk ((r 0 k).symm.trans ((congrArg (p.f 0) hz).trans (p.f_b 0 z)))

def Formal := ∀ n x, M.b n x = (M.deg n).zero

lemma formal (h : Formal M) (u : D M 0) :
    (∃ x, sbiS M 0 x = hcMk M 0 u) ↔ M.B 0 u = (M.deg 1).zero := by
  erw [← exB,bz]
  exact ⟨fun ⟨z,e⟩ => e.trans (h _ _),fun e => ⟨0,e.trans (h _ _).symm⟩⟩

lemma noninj (h : Formal M) (u : D M 2) (hu : B M 2 u ≠ 0) :
    ¬Function.Injective (sbiS M 0) := by
  intro hi
  let x : HHCycle M 2 := ⟨u,h _ _⟩
  have t := (exS M 0 _).mpr ⟨hhMk M 2 x,rfl⟩
  obtain ⟨z,y,e⟩ := (iz M 1 x).mp (hi (t.trans (sz M 0).symm))
  change u = b M 2 z + B M 1 (ccHead M 1 (hcVal M 1 y)) at e
  rw [show b M 2 z = 0 from h _ _,zero_add] at e
  exact hu ((congrArg (B M 2) e).trans (M.B_sq _ _))

lemma low (h : Formal M) (u : D M 0) (hu : u ≠ 0) :
    hcMk M 0 u ≠ hcZero M 0 := by
  intro e
  obtain ⟨z,hz⟩ := (cz M _ _).mp e
  exact hu (hz.trans (h _ _))

lemma iso (h : Formal M) (H : MixedHomotopy M) (topB : ∀ x, B M 3 x = 0) :
    Function.Injective (sbiB M 2) ∧ Function.Surjective (sbiB M 2) := by
  have t (x : HCCycle M 2) : x.val.2 = (0 : D M 0) := by
    have e : B M 0 x.val.2 = 0 := by
      have g := closed M 0 x
      rw [show b M 1 x.val.1 = 0 from h _ _] at g
      exact (zero_add _).symm.trans g
    exact (H.hB_zero _).symm.trans ((congrArg (H.h 0) e).trans
      (map_zero (AddMonoidHom.mk' (H.h 0) (H.h_add 0))))
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    obtain ⟨z,hz⟩ := Quotient.exact e
    let u : D M 2 := x.val.1 + -y.val.1
    have eu : B M 2 u = 0 := by
      unfold u
      rw [map_add,map_neg]
      exact hz.trans (h _ _)
    have g : B M 1 (H.h 1 u) + H.h 2 (B M 2 u) = u := H.Bh_hB _ _
    rw [eu,show H.h 2 0 = 0 from map_zero (AddMonoidHom.mk' (H.h 2) (H.h_add 2)),add_zero] at g
    refine Quotient.sound ⟨(0,H.h 1 u),Prod.ext ?_ ?_⟩
    · change u = b M 2 0 + B M 1 (H.h 1 u)
      rw [map_zero,zero_add,g]
    · change (x.val.2 : D M 0) + -(y.val.2 : D M 0) = b M 0 _
      rw [t x,t y]
      exact ((M.deg 0).add_neg_cancel _).trans (h _ _).symm
  · intro x
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    apply (exI M 2 _).mp
    have e : B M 2 (H.h 2 x.val) + H.h 3 (B M 3 x.val) = x.val := H.Bh_hB _ _
    rw [topB,show H.h 3 0 = 0 from map_zero (AddMonoidHom.mk' (H.h 3) (H.h_add 3)),add_zero] at e
    apply (iz M 2 x).mpr
    exact ⟨0,liftC M 0 (0 : D M 0) (H.h 2 x.val) (by
      change b M 1 _ + B M 0 0 = 0
      rw [map_zero,add_zero]; exact h _ _), by rw [map_zero,zero_add]; exact e.symm⟩

lemma high (H : MixedHomotopy M) (n) (x : HC M n)
    (t : ∀ u : D M (n+1), u = 0) : x = hcZero M n := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  have g : sbiB M n (hcMk M n x) = hhZero M (n+1) :=
    (bz M n x).mpr ⟨0,(t _).trans (map_zero _).symm⟩
  obtain ⟨y,e⟩ := (exB M _ _).mp g
  exact e.symm.trans (vanish M ⟨H⟩ _ _)

open GGen
abbrev W := List GGen
abbrev F := W → ℚ
def E (f : F) : GFree → ℚ
  | [] => 0
  | (r,w)::a => r * f w + E f a

def d (f : F) (w : W) := E f (ginzDiffWord w)

lemma ea (f : F) (a c : GFree) : E f (a ++ c) = E f a + E f c := by
  induction a with
  | nil => simp [E]
  | cons p a ih => cases p; simp [E,ih,add_assoc]

lemma es (f : F) (r) (a : GFree) : E f (gScale r a) = r * E f a := by
  induction a with
  | nil => simp [gScale,E]
  | cons p a ih =>
    cases p
    simp [gScale] at ih ⊢
    rw [E,E,ih]; ring

lemma ed (f : F) (a : GFree) : E f (ginzDiff a) = E (d f) a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    cases p
    unfold ginzDiff at *
    rw [List.flatMap_cons,ea,es,ih,E]; rfl

lemma ep (f : F) (g : GGen) (a : GFree) :
    E f (gMul [(1,[g])] a) = E (fun w => f (g::w)) a := by
  simp [gMul]
  induction a with
  | nil => rfl
  | cons p a ih => cases p; simp [E,ih]

lemma dc (f : F) (g : GGen) (w : W) :
    d f (g::w) = E f (gMul (ginzDiffGen g) [(1,w)]) +
    (if genDeg g % 2 = 0 then 1 else -1) * d (fun v => f (g::v)) w := by
  unfold d
  rw [ginzDiffWord,gAdd,ea,es,ep]

lemma lin (f g : F) (r : ℚ) (a : GFree) :
    E (fun w => f w + r * g w) a = E f a + r * E g a := by
  induction a with
  | nil => simp [E]
  | cons p a ih => cases p; rw [E,E,E,ih]; ring

lemma ez (a : GFree) : E (fun _ => 0) a = 0 := by
  induction a with
  | nil => rfl
  | cons p a ih => cases p; simp [E,ih]

lemma eplus (f g : F) (a) : E (fun w => f w + g w) a = E f a + E g a := by
  simpa using lin f g 1 a

lemma eneg (f : F) (a) : E (fun w => -f w) a = -E f a := by
  simpa [ez] using lin (fun _ => 0) f (-1) a

set_option maxHeartbeats 1000000 in
lemma dd (w : W) (f : F) : d (d f) w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons g w ih =>
    rw [dc]
    have aux : d (fun v => d f (g::v)) w =
        d (fun v => E f (gMul (ginzDiffGen g) [(1,v)])) w := by
      simp only [dc f g]
      unfold d
      rw [lin]
      have h := ih (fun v => f (g::v))
      unfold d at h
      rw [h,mul_zero,add_zero]
    rw [aux]
    cases g <;> simp [ginzDiffGen,gMul,E,genDeg,dc]
    all_goals unfold d; simp only [ez,eplus,eneg] <;> ring

def delta (w : W) : F := fun v => if v = w then 1 else 0
lemma coeff (a : GFree) (w) : gCoeff a w = E (delta w) a := by
  induction a with
  | nil => rfl
  | cons p a ih => cases p; simp [gCoeff, E, ih, delta, mul_ite]

lemma square (a : GFree) : gEquiv (ginzDiff (ginzDiff a)) [] := by
  intro w
  rw [coeff,ed,ed,show d (d (delta w)) = fun _ => 0 from funext (fun v => dd v _),ez]
  rfl

abbrev T := ℕ × ℕ × ℕ
def idx (w : W) : T := (countGen gx w,countGen gy w,countGen gz w)
def normW (t : T) := List.replicate t.1 gx ++ List.replicate t.2.1 gy ++ List.replicate t.2.2 gz

lemma cnt (g) (w : W) : countGen g w = w.count g := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [countGen, ih,List.count_cons,Nat.add_comm]

lemma ni (t) : idx (normW t) = t := by
  simp [idx,normW,cnt,List.count_replicate]

lemma perm (w : W) (h : wordDeg w = 0) : w.Perm (normW (idx w)) := by
  have z (g) (hg : genDeg g ≠ 0) : w.count g = 0 := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp [wordDeg] at h
      have ne : a ≠ g := fun e => hg (e ▸ h.1)
      simp [List.count_cons,ne,ih h.2]
  apply List.perm_iff_count.mpr
  intro g
  cases g <;> simp [normW,idx,cnt,List.count_replicate] <;> apply z <;> decide

def indF (t : T) : F := fun w => if t = idx w then 1 else 0
lemma ae (a : GFree) (i j k) : (abelMap a).val i j k = E (indF (i,j,k)) a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    cases p
    simp [abelMap,pAdd,pMon,E,ih,indF,idx,mul_ite]

lemma expandE (f : F) (s : Finset W) (a : GFree) (h : ∀ p ∈ a, p.2 ∈ s) :
    E f a = ∑ w ∈ s, f w * gCoeff a w := by
  induction a with
  | nil => simp [E,gCoeff]
  | cons p a ih =>
    obtain ⟨r,v⟩ := p
    have hv : v ∈ s := h (r,v) (by simp)
    rw [E,ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    simp [gCoeff,mul_add,Finset.sum_add_distrib,mul_ite,hv,mul_comm]

lemma congrE {a c} (h : gEquiv a c) (f : F) : E f a = E f c := by
  let s := ((a ++ c).map Prod.snd).toFinset
  rw [expandE f s a (fun p hp => List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp [hp],rfl⟩)),
      expandE f s c (fun p hp => List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp [hp],rfl⟩))]
  simp only [show ∀ w, gCoeff a w = gCoeff c w from h]

lemma d0 (w : W) (h : wordDeg w = 0) (f : F) : d f w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons g w ih =>
    simp [wordDeg] at h
    rw [dc,ih h.2]
    cases g <;> simp_all [genDeg,ginzDiffGen,gMul,E]

lemma dinv (w : W) (h : wordDeg w = 1) (f : F)
    (hf : ∀ a b : GGen, ∀ v, f (a::b::v) = f (b::a::v))
    (hf' : ∀ u v, List.Perm u v → f u = f v) : d f w = 0 := by
  induction w generalizing f with
  | nil => contradiction
  | cons g w ih =>
    rw [wordDeg] at h
    rw [dc]
    have e : d (fun v => f (g::v)) w = 0 := by
      by_cases hw : wordDeg w = 0
      · exact d0 _ hw _
      exact ih (by omega) _ (fun a b v => hf' _ _ (.cons _ (.swap _ _ _)))
        (fun u v hp => hf' _ _ (.cons _ hp))
    rw [e,mul_zero,add_zero]
    cases g <;> simp [genDeg] at h <;> simp [ginzDiffGen,gMul,E]
    all_goals first | omega | rw [← sub_eq_add_neg,sub_eq_zero]; exact hf _ _ _

def Rel (u v : W) := ∃ a : GFree, gHomog 1 a ∧ ∀ f, E (d f) a = f u - f v

lemma swapR (g a b : GGen) (w : W) (hw : wordDeg w = 0)
    (hg : genDeg g = 1) (e : ginzDiffGen g = [(1,[a,b]),(-1,[b,a])]) :
    Rel (a::b::w) (b::a::w) ∧ Rel (b::a::w) (a::b::w) := by
  constructor
  · refine ⟨[(1,g::w)],by simp [gHomog,wordDeg,hg,hw],fun f => ?_⟩
    simp [E,dc,e,gMul,d0 w hw,sub_eq_add_neg]
  · refine ⟨[(-1,g::w)],by simp [gHomog,wordDeg,hg,hw],fun f => ?_⟩
    simp [E,dc,e,gMul,d0 w hw]; ring

lemma perDeg {u v : W} (hp : u.Perm v) : wordDeg u = wordDeg v := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [wordDeg,ih]
  | swap => simp [wordDeg,Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

lemma rel {u v : W} (hp : u.Perm v) (hu : wordDeg u = 0) : Rel u v := by
  have self (w) : Rel w w := ⟨[],by simp [gHomog],by simp [E]⟩
  induction hp with
  | nil => exact self _
  | cons g hp ih =>
    simp [wordDeg] at hu
    obtain ⟨a,ha,ea'⟩ := ih hu.2
    have hg : ginzDiffGen g = [] := by cases g <;> simp_all [genDeg,ginzDiffGen]
    refine ⟨a.map (fun p => (p.1,g::p.2)),?_,fun f => ?_⟩
    · intro p h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      simp [wordDeg,hu.1,ha q hq]
    · have e := ep (d f) g a
      simp [gMul,dc,hg,E,hu.1] at e
      exact e.trans (ea' _)
  | swap a b w =>
    simp [wordDeg] at hu
    have X := swapR gxs gy gz w hu.2.2 rfl rfl
    have Y := swapR gys gz gx w hu.2.2 rfl rfl
    have Z := swapR gzs gx gy w hu.2.2 rfl rfl
    cases a <;> cases b <;> simp [genDeg] at hu <;>
      first | exact self _ | exact X.1 | exact X.2 | exact Y.1 | exact Y.2 | exact Z.1 | exact Z.2
  | trans p q i j =>
    obtain ⟨a,h,e⟩ := i hu
    obtain ⟨c,k,t⟩ := j ((perDeg p).symm.trans hu)
    exact ⟨a ++ c,fun x hx => (List.mem_append.mp hx).elim (h x) (k x),
      fun f => by rw [ea,e,t]; ring⟩

lemma reduceW (a : GFree) (ha : gHomog 0 a) :
    ∃ c, gHomog 1 c ∧ ∀ f, E (d f) c = E f a - E (fun w => f (normW (idx w))) a := by
  induction a with
  | nil => exact ⟨[],by simp [gHomog],by simp [E]⟩
  | cons p a ih =>
    obtain ⟨r,w⟩ := p
    have hw : wordDeg w = 0 := ha (r,w) (by simp)
    obtain ⟨b,h,e⟩ := rel (perm w hw) hw
    obtain ⟨c,k,t⟩ := ih (fun q hq => ha q (by simp [hq]))
    refine ⟨gScale r b ++ c,?_,fun f => by rw [ea,es,e,t,E,E]; ring⟩
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact h p hp
    · exact k _ hq

lemma ker (a : GFree) (ha : gHomog 0 a) :
    abelMap a = pZero ↔ ∃ c, gHomog 1 c ∧ gEquiv a (ginzDiff c) := by
  constructor
  · intro h
    obtain ⟨c,k,t⟩ := reduceW a ha
    refine ⟨c,k,fun w => ?_⟩
    rw [coeff,coeff,ed,t]
    by_cases hw : normW (idx w) = w
    · have eq : (fun v => delta w (normW (idx v))) = indF (idx w) := by
        funext v
        have iff : normW (idx v) = w ↔ idx w = idx v :=
          ⟨fun e => by rw [← e,ni],fun e => by rw [← e,hw]⟩
        simp [delta,indF,iff]
      rw [eq]
      generalize idx w = s
      obtain ⟨i,j,k⟩ := s
      rw [← ae,h]
      exact (sub_zero _).symm
    · have eq : (fun v => delta w (normW (idx v))) = fun _ => 0 := by
        funext v
        exact if_neg (fun e => hw (by rw [← e,ni]))
      rw [eq,ez,sub_zero]
  · rintro ⟨c,hc,e⟩
    apply Subtype.ext
    funext i j k
    rw [ae,congrE e,ed]
    have eq (u v : W) (p : u.Perm v) : indF (i,j,k) u = indF (i,j,k) v := by
      simp only [indF,idx,cnt,p.count_eq]
    clear e
    induction c with
    | nil => rfl
    | cons p c ih =>
      obtain ⟨r,w⟩ := p
      rw [E,dinv w (hc (r,w) (by simp)) _ (fun _ _ _ => eq _ _ (.swap _ _ _)) eq,
        mul_zero,zero_add]
      exact ih (fun q hq => hc q (by simp [hq]))

lemma onto (P : Poly3) : ∃ a : GFree, gHomog 0 a ∧ abelMap a = P := by
  let f (t : T) := P.val t.1 t.2.1 t.2.2
  have aux (s : Finset T) : ∃ a : GFree, gHomog 0 a ∧
      ∀ t, E (indF t) a = if t ∈ s then f t else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],by simp [gHomog],by simp [E]⟩
    | @insert u s hu ih =>
      obtain ⟨a,h,e⟩ := ih
      have z (x) (hx : genDeg x = 0) (n) (w : W) :
          wordDeg (List.replicate n x ++ w) = wordDeg w := by
        induction n <;> simp_all only [List.replicate_succ,List.cons_append,wordDeg,hx,Nat.zero_add,
          List.replicate_zero,List.nil_append]
      have g : wordDeg (normW u) = 0 := by
        rw [normW,List.append_assoc,z gx rfl,z gy rfl,← List.append_nil (List.replicate _ gz),z gz rfl]
        rfl
      refine ⟨(f u,normW u)::a,?_,fun t => ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact g
        · exact h _ hp
      · rw [E,e]
        by_cases ht : t = u
        · subst t; simp [indF,ni,hu]
        · simp [indF,ni,ht]
  obtain ⟨N,hN⟩ := P.property
  let s := Finset.range (N+1)
  obtain ⟨a,h,e⟩ := aux (s ×ˢ s ×ˢ s)
  refine ⟨a,h,Subtype.ext ?_⟩
  funext i j k
  rw [ae,e]
  split
  · rfl
  · rename_i hn
    simp [s] at hn
    exact (hN i j k (by omega)).symm

abbrev V := Poly3 × Poly3 × Poly3

def intX (f : Poly3) : Poly3 :=
  ⟨fun a b c => match a with
    | 0 => 0
    | i+1 => f.val i b c / (i+1 : ℚ), by
    obtain ⟨N,h⟩ := f.property
    refine ⟨N+1,fun a b c e => ?_⟩
    cases a with
    | zero => rfl
    | succ i => simp [h i b c (by omega)]⟩

def prim (v : V) : Poly3 :=
  ⟨fun a b c => match a,b,c with
    | i+1,j,k => v.1.val i j k / (i+1 : ℚ)
    | 0,j+1,k => v.2.1.val 0 j k / (j+1 : ℚ)
    | 0,0,k+1 => v.2.2.val 0 0 k / (k+1 : ℚ)
    | 0,0,0 => 0, by
    obtain ⟨N,h⟩ := v.1.property
    obtain ⟨L,l⟩ := v.2.1.property
    obtain ⟨K,k⟩ := v.2.2.property
    refine ⟨N+L+K+1,fun a b c e => ?_⟩
    match a,b,c with
    | i+1,j,r => simp [h i j r (by omega)]
    | 0,j+1,r => simp [l 0 j r (by omega)]
    | 0,0,r+1 => simp [k 0 0 r (by omega)]
    | 0,0,0 => rfl⟩

def pot (v : V) : V :=
  (pZero,intX v.2.2,⟨fun a b c => match a,b with
    | i+1,j => -v.2.1.val i j c / (i+1 : ℚ)
    | 0,j+1 => v.1.val 0 j c / (j+1 : ℚ)
    | 0,0 => 0, by
    obtain ⟨N,h⟩ := v.1.property
    obtain ⟨L,l⟩ := v.2.1.property
    refine ⟨N+L+1,fun a b c e => ?_⟩
    match a,b with
    | i+1,j => simp [l i j c (by omega)]
    | 0,j+1 => simp [h 0 j c (by omega)]
    | 0,0 => rfl⟩)

def rh : ∀ n, D deRhamRedMixed (n+1) → D deRhamRedMixed n
  | 0, v => ⟨prim v,rfl⟩
  | 1, v => pot v
  | 2, f => (intX f,pZero,pZero)
  | 3, _ => pZero
  | _+4, _ => ()

set_option maxHeartbeats 1000000 in
lemma radd (n) (x y : D deRhamRedMixed (n+1)) : rh n (x+y) = rh n x + rh n y := by
    change rh n ((deRhamRedMixed.deg _).add x y) = (deRhamRedMixed.deg _).add _ _
    match n with
    | 0 =>
      apply Subtype.ext
      apply Subtype.ext
      funext a b c
      match a,b,c with
      | _+1,_,_ | 0,_+1,_ | 0,0,_+1 | 0,0,0 =>
        simp [rh,prim,deRhamRedMixed,poly3RedAbGrp,poly3TripleAbGrp,pAdd,add_div]
    | 1 =>
      apply Prod.ext
      · exact (poly3AbGrp.zero_add _).symm
      apply Prod.ext <;> apply Subtype.ext <;> funext a b c <;>
        cases a <;> cases b <;>
        simp [rh,pot,intX,deRhamRedMixed,poly3TripleAbGrp,pAdd,add_div,neg_add,add_comm]
    | 2 =>
      refine Prod.ext ?_ (Prod.ext (poly3AbGrp.zero_add _).symm (poly3AbGrp.zero_add _).symm)
      apply Subtype.ext
      funext a b c
      cases a <;> simp [rh,intX,deRhamRedMixed,poly3TripleAbGrp,poly3AbGrp,pAdd,add_div]
    | 3 => exact (poly3AbGrp.zero_add _).symm
    | _+4 => rfl

lemma anti (hm : Formal M) (f : ∀ n, D M (n+1) → D M n)
    (hf : ∀ n x y, f n (x+y) = f n x + f n y) (n) (x : D M (n+2)) :
    (M.deg n).add (M.b n (f (n+1) x)) (f n (M.b (n+1) x)) = (M.deg n).zero := by
  rw [hm,hm,(M.deg _).zero_add]
  exact map_zero (AddMonoidHom.mk' (f n) (hf n))

set_option maxHeartbeats 3000000 in
def rH : MixedHomotopy deRhamRedMixed where
  h := rh
  h_add := radd
  bh_hb := anti _ (fun _ _ => rfl) rh radd
  hB_zero x := by
    apply Subtype.ext
    apply Subtype.ext
    funext a b c
    match a,b,c with
    | _+1,_,_ | 0,_+1,_ | 0,0,_+1 | 0,0,0 =>
      simp [deRhamRedMixed,rh,prim,drD0,pDx,pDy,pDz,x.property] <;> field_simp
  Bh_hB n x := by
    match n with
    | 0 =>
      apply Prod.ext
      · apply Subtype.ext
        funext a b c
        simp [deRhamRedMixed,poly3TripleAbGrp,rh,prim,pot,drD0,pDx,pAdd,pZero]
        field_simp
      apply Prod.ext <;> apply Subtype.ext <;> funext a b c <;>
        cases a <;> cases b <;>
        simp [deRhamRedMixed,poly3TripleAbGrp,rh,prim,pot,intX,drD0,drD1,pDx,pDy,pDz,pAdd,pSub,pNeg] <;>
        field_simp <;> ring
    | 1 =>
      apply Prod.ext
      · apply Subtype.ext
        funext a b c
        cases a <;>
          simp [deRhamRedMixed,poly3TripleAbGrp,rh,pot,intX,drD1,drD2,pDx,pDy,pDz,pAdd,pSub,pNeg] <;>
          field_simp <;> ring
      apply Prod.ext <;> apply Subtype.ext <;> funext a b c <;>
        simp [deRhamRedMixed,poly3TripleAbGrp,rh,pot,intX,drD1,pDx,pDy,pDz,pAdd,pSub,pNeg,pZero] <;>
        field_simp <;> ring
    | 2 =>
      apply Subtype.ext
      funext a b c
      simp [deRhamRedMixed,poly3AbGrp,rh,intX,drD2,pDx,pDy,pDz,pAdd,pZero]
      field_simp
    | _+3 => rfl

def half (k : ℕ) (x : ℚ) := if (k+2)%2 = 0 then x / (((k+2)/2 : ℕ) : ℚ) else 0
def ah : ∀ n, D a1GinzRedMixed (n+1) → D a1GinzRedMixed n
  | 0, _ => ()
  | 1, _ => ()
  | k+2, x => half k x

lemma aadd (n) (x y : D a1GinzRedMixed (n+1)) : ah n (x+y) = ah n x + ah n y := by
  match n with
  | 0 | 1 => rfl
  | k+2 =>
    change ah (k+2) ((x : ℚ) + (y : ℚ)) = (ah (k+2) x : ℚ) + (ah (k+2) y : ℚ)
    by_cases h : (k+2)%2 = 0 <;> simp only [ah,half,h,↓reduceIte]
    · exact add_div (K := ℚ) x y _
    · exact (Rat.zero_add 0).symm

def aH : MixedHomotopy a1GinzRedMixed where
  h := ah
  h_add := aadd
  bh_hb := anti _ (fun _ _ => rfl) ah aadd
  hB_zero _ := rfl
  Bh_hB n x := by
    match n with
    | 0 => rfl
    | 1 => exact (show ∀ q : ℚ, 0 + 1 * q / 1 = q by simp) x
    | k+2 =>
      have nz (m : ℕ) : (((m+2)/2 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (show (m+2)/2 ≠ 0 by omega)
      by_cases h : (k+2)%2 = 0
      · have g : (k+2+1)%2 ≠ 0 := by omega
        simp only [a1GinzRedMixed,ah,half,ratAbGrp,h,g,↓reduceIte,zero_add,add_zero]
        exact mul_div_cancel₀ (show ℚ from x) (nz k)
      · have g : (k+2+1)%2 = 0 := by omega
        simp only [a1GinzRedMixed,ah,half,ratAbGrp,h,g,↓reduceIte,zero_add,add_zero]
        exact mul_div_cancel_left₀ (show ℚ from x) (nz (k+1))

def oneP := pMon 1 0 0 0
def varP := pMon 1 1 0 0

lemma cn : B deRhamMixed 0 oneP = 0 := by
  change drD0 oneP = (pZero,pZero,pZero)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Subtype.ext <;> funext a b c <;>
    simp [drD0,oneP,pMon,pDx,pDy,pDz,pZero]

lemma vx : deRhamMixed.B 0 varP ≠ (deRhamMixed.deg 1).zero := by
  intro h
  have e := congrArg (fun v : V => v.1.val 0 0 0) h
  change (pDx varP).val 0 0 0 = 0 at e
  norm_num [pDx,varP,pMon] at e

lemma divx : B deRhamMixed 2 (varP,pZero,pZero) ≠ 0 := by
  intro h
  have e := congrArg (fun v : Poly3 => v.val 0 0 0) h
  change (drD2 (varP,pZero,pZero)).val 0 0 0 = 0 at e
  norm_num [drD2,pAdd,pDx,pDy,pDz,pZero,varP,pMon] at e

end Aux
open Aux

theorem OMA.solution : type_of% @OMA.S_mo_100670.main := by
  have t := tower deRhamMixed oneP cn (low _ (fun _ _ => rfl) _ (by
    intro h
    have e := congrArg (fun v : Poly3 => v.val 0 0 0) h
    exact one_ne_zero (show (1 : ℚ) = 0 from e)))
  have a : Formal a1GinzMixed := fun _ _ => rfl
  refine ⟨fun M => ⟨i0 M,exS M,exB M,exI M⟩,vanish,aug,formal,⟨square,onto,ker⟩,
    ⟨?_,?_,iso _ (fun _ _ => rfl) rH (fun _ => rfl),vanish _ ⟨rH⟩,
      fun m => (t m).1,(t 0).2,noninj _ (fun _ _ => rfl) _ divx,?_⟩,
    ⟨?_,vanish _ ⟨aH⟩,?_,?_,?_⟩⟩
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    intro x
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    apply (hz _ _ x).mpr
    exact ⟨(),rfl⟩
  · intro n hn x
    apply high _ rH n x
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 3 k]
    intro u
    rfl
  · exact fun h => vx ((formal _ (fun _ _ => rfl) varP).mp (h _))
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 k]
    refine ⟨hhMk _ _ ⟨(1 : ℚ),rfl⟩,fun e => ?_⟩
    obtain ⟨z,hz'⟩ := (hz _ _ _).mp e
    exact one_ne_zero (show (1 : ℚ) = 0 from hz')
  · exact (tower _ (1 : ℚ) rfl (low _ a _ (show (1 : ℚ) ≠ 0 from one_ne_zero)) 0).2
  · intro x
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    exact (formal _ a x).mpr rfl
  · apply noninj _ a (1 : ℚ)
    change (((2/2 : ℕ) : ℚ) * 1) ≠ 0
    norm_num
