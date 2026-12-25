import OMAStatements.S_mo_369984
import Mathlib

open OMA.S_mo_369984

namespace OMA.P_mo_369984

theorem rh {α : Sort _} {φ : α → Sort _} {a a' : α} (h : a = a') (x : φ a) :
    HEq (@Eq.rec α a (fun y _ => φ y) x a' h) x := by
  subst h; rfl

theorem upd_self {d : Nat} (v : Fin d → Nat) (i : Fin d) (k : Nat) : updateDim v i k i = k := by
  simp [updateDim]

theorem upd_ne {d : Nat} (v : Fin d → Nat) {i j : Fin d} (h : j ≠ i) (k : Nat) :
    updateDim v i k j = v j := by
  simp [updateDim, h]

theorem upd_upd {d : Nat} (v : Fin d → Nat) (i : Fin d) (a b : Nat) :
    updateDim (updateDim v i a) i b = updateDim v i b := by
  funext k; by_cases h : k = i <;> simp [updateDim, h]

theorem upd_same {d : Nat} (v : Fin d → Nat) (i : Fin d) : updateDim v i (v i) = v := by
  funext k; by_cases h : k = i
  · subst h; simp [updateDim]
  · simp [updateDim, h]

theorem upd_comm {d : Nat} (v : Fin d → Nat) {i j : Fin d} (h : i ≠ j) (a b : Nat) :
    updateDim (updateDim v i a) j b = updateDim (updateDim v j b) i a := by
  funext k
  by_cases h1 : k = i
  · subst h1; simp [updateDim, h]
  · by_cases h2 : k = j
    · subst h2; simp [updateDim, h1]
    · simp [updateDim, h1, h2]

theorem sm_heq {m m' n n' : Nat} (hm : m = m') (hn : n = n') (f : SimplexMap m n)
    (f' : SimplexMap m' n')
    (h : ∀ (j : Fin (m + 1)) (j' : Fin (m' + 1)), j.val = j'.val →
      (f.toFun j).val = (f'.toFun j').val) : HEq f f' := by
  subst hm; subst hn
  obtain ⟨f1, h1⟩ := f
  obtain ⟨f2, h2⟩ := f'
  have : f1 = f2 := funext fun j => Fin.ext (h j j rfl)
  subst this; rfl

def cst {m n : Nat} (h : n = 2) (f : SimplexMap m 2) : SimplexMap m n := h ▸ f

theorem cst_heq {m n : Nat} (h : n = 2) (f : SimplexMap m 2) : HEq (cst h f) f := by
  subst h; rfl

def sp0 : SimplexMap 1 2 := spineMap 2 ⟨0, by omega⟩
def sp1 : SimplexMap 1 2 := spineMap 2 ⟨1, by omega⟩

/-- `[2] → [1]`: `0,1,2 ↦ 0,1,1`. -/
def s1map : SimplexMap 2 1 where
  toFun := fun j => if j.val = 0 then 0 else 1
  mono := fun a b h => by
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp [ha, hb] <;> omega

/-- `[2] → [1]`: `0,1,2 ↦ 0,0,1`. -/
def s0map : SimplexMap 2 1 where
  toFun := fun j => if j.val ≤ 1 then 0 else 1
  mono := fun a b h => by
    by_cases ha : a.val ≤ 1 <;> by_cases hb : b.val ≤ 1 <;> simp [ha, hb] <;> omega

def vert1 (c : Fin 2) : SimplexMap 0 1 where
  toFun := fun _ => c
  mono := fun _ _ _ => le_refl _

section P2
variable {p q : Nat} (X : MixedSegalSpace p q)

theorem hA {v v' : Fin (p + q) → Nat} (i : Fin (p + q)) {m m' : Nat} (f : SimplexMap m (v i))
    (f' : SimplexMap m' (v' i)) (x : X.mSet.obj v) (x' : X.mSet.obj v') (hv : v = v')
    (hm : m = m') (hf : HEq f f') (hx : HEq x x') :
    HEq (X.mSet.mapAt i f x) (X.mSet.mapAt i f' x') := by
  subst hv; subst hm; cases hf; cases hx; rfl

theorem hT {v v' : Fin (p + q) → Nat} (x : X.mSet.obj v) (x' : X.mSet.obj v') (hv : v = v')
    (hx : HEq x x') : HEq (X.mSet.tau x) (X.mSet.tau x') := by
  subst hv; cases hx; rfl

theorem hS {v v' : Fin (p + q) → Nat} (i : Fin (p + q)) (hv : v i = 2) (hv' : v' i = 2)
    (a b : X.mSet.obj (updateDim v i 1)) (a' b' : X.mSet.obj (updateDim v' i 1)) (e : v = v')
    (ha : HEq a a') (hb : HEq b b') :
    HEq (X.segal2Inv v i hv (a, b)) (X.segal2Inv v' i hv' (a', b')) := by
  subst e; cases ha; cases hb; rfl

theorem segR0 (v : Fin (p + q) → Nat) (i : Fin (p + q)) (hv : v i = 2)
    (a b : X.mSet.obj (updateDim v i 1)) (f : SimplexMap 1 (v i)) (hf : HEq f sp0) :
    X.mSet.mapAt i f (X.segal2Inv v i hv (a, b)) = a := by
  have h := X.segal2_right_inv v i hv (a, b)
  have hf' : f = cst hv sp0 := eq_of_heq (hf.trans (cst_heq hv sp0).symm)
  rw [hf']; exact congrArg Prod.fst h

theorem segR1 (v : Fin (p + q) → Nat) (i : Fin (p + q)) (hv : v i = 2)
    (a b : X.mSet.obj (updateDim v i 1)) (f : SimplexMap 1 (v i)) (hf : HEq f sp1) :
    X.mSet.mapAt i f (X.segal2Inv v i hv (a, b)) = b := by
  have h := X.segal2_right_inv v i hv (a, b)
  have hf' : f = cst hv sp1 := eq_of_heq (hf.trans (cst_heq hv sp1).symm)
  rw [hf']; exact congrArg Prod.snd h

theorem segInj (v : Fin (p + q) → Nat) (i : Fin (p + q)) (hv : v i = 2) (x y : X.mSet.obj v)
    (h0 : X.mSet.mapAt i (cst hv sp0) x = X.mSet.mapAt i (cst hv sp0) y)
    (h1 : X.mSet.mapAt i (cst hv sp1) x = X.mSet.mapAt i (cst hv sp1) y) : x = y := by
  have : mixedSegal2 X.mSet v i hv x = mixedSegal2 X.mSet v i hv y := Prod.ext h0 h1
  rw [← X.segal2_left_inv v i hv x, ← X.segal2_left_inv v i hv y, this]

theorem segInjH (v w : Fin (p + q) → Nat) (i : Fin (p + q)) (hv : v i = 2) (hw : w i = 2)
    (e : v = w) (x : X.mSet.obj v) (y : X.mSet.obj w)
    (h0 : ∀ (f : SimplexMap 1 (v i)) (g : SimplexMap 1 (w i)), HEq f sp0 → HEq g sp0 →
      HEq (X.mSet.mapAt i f x) (X.mSet.mapAt i g y))
    (h1 : ∀ (f : SimplexMap 1 (v i)) (g : SimplexMap 1 (w i)), HEq f sp1 → HEq g sp1 →
      HEq (X.mSet.mapAt i f x) (X.mSet.mapAt i g y)) : HEq x y := by
  subst e
  exact heq_of_eq (segInj X v i hv x y
    (eq_of_heq (h0 _ _ (cst_heq _ _) (cst_heq _ _)))
    (eq_of_heq (h1 _ _ (cst_heq _ _) (cst_heq _ _))))

theorem hcomp {v : Fin (p + q) → Nat} (i : Fin (p + q)) {k m : Nat}
    (f' : SimplexMap k (updateDim v i m i)) (f : SimplexMap k m) (hf : HEq f' f)
    (g : SimplexMap m (v i)) (x : X.mSet.obj v) :
    HEq (X.mSet.mapAt i f' (X.mSet.mapAt i g x)) (X.mSet.mapAt i (SimplexMap.comp g f) x) := by
  have hm := upd_self v i m
  have e : f' = hm.symm ▸ f := eq_of_heq (hf.trans (rh hm.symm f).symm)
  subst e
  have := X.mSet.mapAt_comp i f g x hm (upd_upd v i m k)
  exact (rh _ _).symm.trans (heq_of_eq this)

theorem hcomm {v : Fin (p + q) → Nat} (i j : Fin (p + q)) (hij : i ≠ j) {m₁ m₂ : Nat}
    (f : SimplexMap m₁ (v i)) (g : SimplexMap m₂ (v j)) (x : X.mSet.obj v)
    (g' : SimplexMap m₂ (updateDim v i m₁ j)) (hg : HEq g' g)
    (f' : SimplexMap m₁ (updateDim v j m₂ i)) (hf : HEq f' f) :
    HEq (X.mSet.mapAt j g' (X.mSet.mapAt i f x)) (X.mSet.mapAt i f' (X.mSet.mapAt j g x)) := by
  have hvi : updateDim v j m₂ i = v i := upd_ne v hij m₂
  have hvj : updateDim v i m₁ j = v j := upd_ne v (Ne.symm hij) m₁
  have e1 : g' = hvj.symm ▸ g := eq_of_heq (hg.trans (rh hvj.symm g).symm)
  have e2 : f' = hvi.symm ▸ f := eq_of_heq (hf.trans (rh hvi.symm f).symm)
  subst e1 e2
  have := X.mSet.mapAt_comm i j hij f g x (upd_comm v hij m₁ m₂) hvi hvj
  exact (rh _ _).symm.trans (heq_of_eq this)

theorem hid {v : Fin (p + q) → Nat} (i : Fin (p + q)) {m : Nat} (f : SimplexMap m (v i))
    (hm : m = v i) (hf : HEq f (SimplexMap.id (v i))) (x : X.mSet.obj v) :
    HEq (X.mSet.mapAt i f x) x := by
  subst hm
  have e : f = SimplexMap.id (v i) := eq_of_heq hf
  subst e
  have h := X.mSet.mapAt_id i x (upd_same v i)
  exact (rh _ _).symm.trans (heq_of_eq h)

/-- the all-ones multi-index -/
abbrev U (p q : Nat) : Fin (p + q) → Nat := allOnes (p + q)

theorem uu (i : Fin (p + q)) (k : Nat) : updateDim (updateDim (U p q) i k) i 1 = U p q := by
  rw [upd_upd]; exact upd_same (U p q) i

theorem mul_heq (i : Fin (p + q)) (a b : X.mSet.obj (U p q)) :
    HEq (mixedMul X i a b) (X.mSet.mapAt i (cst (upd_self (U p q) i 2) compFaceMap)
      (X.segal2Inv (updateDim (U p q) i 2) i (upd_self _ i 2)
        ((uu i 2).symm ▸ a, (uu i 2).symm ▸ b))) := by
  unfold mixedMul
  exact (rh _ _).trans (hA X i _ _ _ _ rfl rfl ((rh _ _).trans (cst_heq _ _).symm) HEq.rfl)

theorem unit_heq (i : Fin (p + q)) :
    HEq (mixedUnit X i) (X.mSet.mapAt i (m := 1) (v := updateDim (U p q) i 0)
      ((upd_self (U p q) i 0).symm ▸ degen0Map)
      (X.pt0At (updateDim (U p q) i 0) i (upd_self _ i 0))) := by
  unfold mixedUnit
  exact (rh _ _).trans (hA X i _ _ _ _ rfl rfl ((rh _ _).trans (rh _ _).symm) HEq.rfl)

/-- a constant `[1] → [1]` map applied at the all-ones index gives the unit -/
theorem const_unit (i : Fin (p + q)) (f : SimplexMap 1 (U p q i)) (c : Fin 2)
    (hc : ∀ j, f.toFun j = c) (x : X.mSet.obj (U p q)) :
    HEq (X.mSet.mapAt i f x) (mixedUnit X i) := by
  have e : f = SimplexMap.comp (vert1 c) degen0Map := by
    obtain ⟨f1, h1⟩ := f
    have : f1 = fun _ => c := funext hc
    subst this; rfl
  subst e
  refine (hcomp X i ((upd_self (U p q) i 0).symm ▸ degen0Map) degen0Map (rh _ _) (vert1 c) x).symm.trans ?_
  refine HEq.trans ?_ (unit_heq X i).symm
  rw [X.pt0At_uniq (updateDim (U p q) i 0) i (upd_self _ i 0) (X.mSet.mapAt i (vert1 c) x)]

theorem mul_one' (i : Fin (p + q)) (a : X.mSet.obj (U p q)) :
    mixedMul X i a (mixedUnit X i) = a := by
  apply eq_of_heq
  refine (mul_heq X i a _).trans ?_
  have hs : X.segal2Inv (updateDim (U p q) i 2) i (upd_self _ i 2)
        ((uu i 2).symm ▸ a, (uu i 2).symm ▸ mixedUnit X i) = X.mSet.mapAt i s1map a := by
    apply segInj X _ i (upd_self _ i 2)
    · rw [segR0 X _ i _ _ _ _ (cst_heq _ _)]
      apply eq_of_heq
      refine (rh _ _).trans ?_
      refine HEq.symm ((hcomp X i _ sp0 (cst_heq _ _) s1map a).trans ?_)
      apply hid X i _ rfl
      apply sm_heq rfl rfl
      intro j j' h
      simp only [SimplexMap.comp, SimplexMap.id, sp0, spineMap, s1map]
      fin_cases j <;> fin_cases j' <;> simp_all
    · rw [segR1 X _ i _ _ _ _ (cst_heq _ _)]
      apply eq_of_heq
      refine (rh _ _).trans ?_
      refine HEq.symm ((hcomp X i _ sp1 (cst_heq _ _) s1map a).trans ?_)
      apply const_unit X i _ 1
      intro j
      simp only [SimplexMap.comp, sp1, spineMap, s1map]
      fin_cases j <;> rfl
  rw [hs]
  refine (hcomp X i _ compFaceMap (cst_heq _ _) s1map a).trans ?_
  apply hid X i _ rfl
  apply sm_heq rfl rfl
  intro j j' h
  simp only [SimplexMap.comp, SimplexMap.id, compFaceMap, s1map]
  fin_cases j <;> fin_cases j' <;> simp_all

theorem one_mul' (i : Fin (p + q)) (a : X.mSet.obj (U p q)) :
    mixedMul X i (mixedUnit X i) a = a := by
  apply eq_of_heq
  refine (mul_heq X i _ a).trans ?_
  have hs : X.segal2Inv (updateDim (U p q) i 2) i (upd_self _ i 2)
        ((uu i 2).symm ▸ mixedUnit X i, (uu i 2).symm ▸ a) = X.mSet.mapAt i s0map a := by
    apply segInj X _ i (upd_self _ i 2)
    · rw [segR0 X _ i _ _ _ _ (cst_heq _ _)]
      apply eq_of_heq
      refine (rh _ _).trans ?_
      refine HEq.symm ((hcomp X i _ sp0 (cst_heq _ _) s0map a).trans ?_)
      apply const_unit X i _ 0
      intro j
      simp only [SimplexMap.comp, sp0, spineMap, s0map]
      fin_cases j <;> rfl
    · rw [segR1 X _ i _ _ _ _ (cst_heq _ _)]
      apply eq_of_heq
      refine (rh _ _).trans ?_
      refine HEq.symm ((hcomp X i _ sp1 (cst_heq _ _) s0map a).trans ?_)
      apply hid X i _ rfl
      apply sm_heq rfl rfl
      intro j j' h
      simp only [SimplexMap.comp, SimplexMap.id, sp1, spineMap, s0map]
      fin_cases j <;> fin_cases j' <;> simp_all
  rw [hs]
  refine (hcomp X i _ compFaceMap (cst_heq _ _) s0map a).trans ?_
  apply hid X i _ rfl
  apply sm_heq rfl rfl
  intro j j' h
  simp only [SimplexMap.comp, SimplexMap.id, compFaceMap, s0map]
  fin_cases j <;> fin_cases j' <;> simp_all


theorem interchange (i j : Fin (p + q)) (hij : i ≠ j) (a b c d : X.mSet.obj (U p q)) :
    mixedMul X i (mixedMul X j a b) (mixedMul X j c d) =
      mixedMul X j (mixedMul X i a c) (mixedMul X i b d) := by
  obtain ⟨V, hVdef⟩ : ∃ V, V = updateDim (updateDim (U p q) i 2) j 2 := ⟨_, rfl⟩
  have hVi : updateDim (U p q) i 2 i = 2 := upd_self _ _ _
  have hVj : V j = 2 := by rw [hVdef]; exact upd_self _ _ _
  have hVi2 : V i = 2 := by rw [hVdef, upd_ne _ hij]; exact upd_self _ _ _
  have eA : updateDim V j 1 = updateDim (U p q) i 2 := by
    rw [hVdef, upd_upd]; funext k
    by_cases h2 : k = j
    · subst h2; simp [updateDim, allOnes, Ne.symm hij]
    · simp [updateDim, h2]
  have eB : updateDim V i 1 = updateDim (U p q) j 2 := by
    rw [hVdef]; funext k
    by_cases h1 : k = i
    · subst h1; simp [updateDim, allOnes, hij]
    · by_cases h2 : k = j
      · subst h2; simp [updateDim, allOnes, h1]
      · simp [updateDim, allOnes, h1, h2]
  have hji : updateDim V j 1 i = 2 := by rw [eA]; exact hVi
  have hij2 : updateDim V i 1 j = 2 := by rw [eB]; exact upd_self _ _ _
  obtain ⟨x, hx⟩ : ∃ x, x = X.segal2Inv (updateDim (U p q) i 2) i hVi
      ((uu i 2).symm ▸ a, (uu i 2).symm ▸ c) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = X.segal2Inv (updateDim (U p q) i 2) i hVi
      ((uu i 2).symm ▸ b, (uu i 2).symm ▸ d) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = X.segal2Inv V j hVj (eA.symm ▸ x, eA.symm ▸ y) := ⟨_, rfl⟩
  -- j-components of w
  have w0 : ∀ f : SimplexMap 1 (V j), HEq f sp0 → HEq (X.mSet.mapAt j f w) x := by
    intro f hf; rw [hw, segR0 X _ j _ _ _ f hf]; exact rh _ _
  have w1 : ∀ f : SimplexMap 1 (V j), HEq f sp1 → HEq (X.mSet.mapAt j f w) y := by
    intro f hf; rw [hw, segR1 X _ j _ _ _ f hf]; exact rh _ _
  -- i-components of x, y
  have xi : ∀ (f : SimplexMap 1 (updateDim V j 1 i)), HEq f sp0 →
      HEq (X.mSet.mapAt i f (eA.symm ▸ x)) a := by
    intro f hf
    refine (hA X i f (cst hVi sp0) _ x eA rfl (hf.trans (cst_heq _ _).symm) (rh _ _)).trans ?_
    rw [hx, segR0 X _ i _ _ _ _ (cst_heq _ _)]; exact rh _ _
  have xi1 : ∀ (f : SimplexMap 1 (updateDim V j 1 i)), HEq f sp1 →
      HEq (X.mSet.mapAt i f (eA.symm ▸ x)) c := by
    intro f hf
    refine (hA X i f (cst hVi sp1) _ x eA rfl (hf.trans (cst_heq _ _).symm) (rh _ _)).trans ?_
    rw [hx, segR1 X _ i _ _ _ _ (cst_heq _ _)]; exact rh _ _
  have yi : ∀ (f : SimplexMap 1 (updateDim V j 1 i)), HEq f sp0 →
      HEq (X.mSet.mapAt i f (eA.symm ▸ y)) b := by
    intro f hf
    refine (hA X i f (cst hVi sp0) _ y eA rfl (hf.trans (cst_heq _ _).symm) (rh _ _)).trans ?_
    rw [hy, segR0 X _ i _ _ _ _ (cst_heq _ _)]; exact rh _ _
  have yi1 : ∀ (f : SimplexMap 1 (updateDim V j 1 i)), HEq f sp1 →
      HEq (X.mSet.mapAt i f (eA.symm ▸ y)) d := by
    intro f hf
    refine (hA X i f (cst hVi sp1) _ y eA rfl (hf.trans (cst_heq _ _).symm) (rh _ _)).trans ?_
    rw [hy, segR1 X _ i _ _ _ _ (cst_heq _ _)]; exact rh _ _
  have wj0 : X.mSet.mapAt j (cst hVj sp0) w = eA.symm ▸ x := by rw [hw]; exact segR0 X _ j _ _ _ _ (cst_heq _ _)
  have wj1 : X.mSet.mapAt j (cst hVj sp1) w = eA.symm ▸ y := by rw [hw]; exact segR1 X _ j _ _ _ _ (cst_heq _ _)
  -- K: double components
  have K : ∀ (sk : SimplexMap 1 2) (sl : SimplexMap 1 2) (e : X.mSet.obj (U p q)),
      (∀ f : SimplexMap 1 (updateDim V j 1 i), HEq f sk →
        HEq (X.mSet.mapAt i f (X.mSet.mapAt j (cst hVj sl) w)) e) →
      ∀ (fi : SimplexMap 1 (V i)) (gj : SimplexMap 1 (updateDim V i 1 j)), HEq fi sk → HEq gj sl →
        HEq (X.mSet.mapAt j gj (X.mSet.mapAt i fi w)) e := by
    intro sk sl e he fi gj hfi hgj
    refine (hcomm X i j hij fi (cst hVj sl) w gj (hgj.trans (cst_heq _ _).symm)
      (cst hji sk) ((cst_heq _ _).trans hfi.symm)).trans ?_
    exact he _ (cst_heq _ _)
  have K00 := K sp0 sp0 a (by intro f hf; rw [wj0]; exact xi f hf)
  have K10 := K sp1 sp0 c (by intro f hf; rw [wj0]; exact xi1 f hf)
  have K01 := K sp0 sp1 b (by intro f hf; rw [wj1]; exact yi f hf)
  have K11 := K sp1 sp1 d (by intro f hf; rw [wj1]; exact yi1 f hf)
  -- (P): i-faces of w give the j-products
  have hP : ∀ (sk : SimplexMap 1 2) (e1 e2 : X.mSet.obj (U p q)),
      (∀ (fi : SimplexMap 1 (V i)) (gj : SimplexMap 1 (updateDim V i 1 j)), HEq fi sk → HEq gj sp0 →
        HEq (X.mSet.mapAt j gj (X.mSet.mapAt i fi w)) e1) →
      (∀ (fi : SimplexMap 1 (V i)) (gj : SimplexMap 1 (updateDim V i 1 j)), HEq fi sk → HEq gj sp1 →
        HEq (X.mSet.mapAt j gj (X.mSet.mapAt i fi w)) e2) →
      ∀ g : SimplexMap 1 (updateDim V i 1 j), HEq g compFaceMap →
        HEq (X.mSet.mapAt j g (X.mSet.mapAt i (cst hVi2 sk) w)) (mixedMul X j e1 e2) := by
    intro sk e1 e2 h1 h2 g hg
    refine HEq.trans ?_ (mul_heq X j e1 e2).symm
    refine hA X j _ _ _ _ eB rfl (hg.trans (cst_heq _ _).symm) ?_
    apply segInjH X _ _ j hij2 (upd_self _ _ _) eB
    · intro f g' hf hg'
      refine (h1 _ f (cst_heq _ _) hf).trans ?_
      rw [segR0 X _ j _ _ _ g' hg']; exact (rh _ _).symm
    · intro f g' hf hg'
      refine (h2 _ f (cst_heq _ _) hf).trans ?_
      rw [segR1 X _ j _ _ _ g' hg']; exact (rh _ _).symm
  have P0 := hP sp0 a b K00 K01
  have P1 := hP sp1 c d K10 K11
  -- (Q): j-faces of w give the i-products
  have Q0 : ∀ g : SimplexMap 1 (updateDim V j 1 i), HEq g compFaceMap →
      HEq (X.mSet.mapAt i g (X.mSet.mapAt j (cst hVj sp0) w)) (mixedMul X i a c) := by
    intro g hg
    refine HEq.trans ?_ (mul_heq X i a c).symm
    rw [wj0]
    refine hA X i _ _ _ _ eA rfl (hg.trans (cst_heq _ _).symm) ((rh _ _).trans ?_)
    rw [hx]
  have Q1 : ∀ g : SimplexMap 1 (updateDim V j 1 i), HEq g compFaceMap →
      HEq (X.mSet.mapAt i g (X.mSet.mapAt j (cst hVj sp1) w)) (mixedMul X i b d) := by
    intro g hg
    refine HEq.trans ?_ (mul_heq X i b d).symm
    rw [wj1]
    refine hA X i _ _ _ _ eA rfl (hg.trans (cst_heq _ _).symm) ((rh _ _).trans ?_)
    rw [hy]
  -- LHS
  have L : HEq (mixedMul X i (mixedMul X j a b) (mixedMul X j c d))
      (X.mSet.mapAt i (cst hji compFaceMap) (X.mSet.mapAt j (cst hVj compFaceMap) w)) := by
    refine (mul_heq X i _ _).trans ?_
    refine hA X i _ _ _ _ eA.symm rfl ((cst_heq _ _).trans (cst_heq _ _).symm) ?_
    apply segInjH X _ _ i (upd_self _ _ _) hji eA.symm
    · intro f g hf hg
      rw [segR0 X _ i _ _ _ f hf]
      refine (rh _ _).trans ?_
      refine HEq.symm ((hcomm X j i (Ne.symm hij) (cst hVj compFaceMap) (cst hVi2 sp0) w g
        (hg.trans (cst_heq _ _).symm) (cst hij2 compFaceMap) ((cst_heq _ _).trans (cst_heq _ _).symm)).trans ?_)
      exact P0 _ (cst_heq _ _)
    · intro f g hf hg
      rw [segR1 X _ i _ _ _ f hf]
      refine (rh _ _).trans ?_
      refine HEq.symm ((hcomm X j i (Ne.symm hij) (cst hVj compFaceMap) (cst hVi2 sp1) w g
        (hg.trans (cst_heq _ _).symm) (cst hij2 compFaceMap) ((cst_heq _ _).trans (cst_heq _ _).symm)).trans ?_)
      exact P1 _ (cst_heq _ _)
  have R : HEq (mixedMul X j (mixedMul X i a c) (mixedMul X i b d))
      (X.mSet.mapAt j (cst hij2 compFaceMap) (X.mSet.mapAt i (cst hVi2 compFaceMap) w)) := by
    refine (mul_heq X j _ _).trans ?_
    refine hA X j _ _ _ _ eB.symm rfl ((cst_heq _ _).trans (cst_heq _ _).symm) ?_
    apply segInjH X _ _ j (upd_self _ _ _) hij2 eB.symm
    · intro f g hf hg
      rw [segR0 X _ j _ _ _ f hf]
      refine (rh _ _).trans ?_
      refine HEq.symm ((hcomm X i j hij (cst hVi2 compFaceMap) (cst hVj sp0) w g
        (hg.trans (cst_heq _ _).symm) (cst hji compFaceMap) ((cst_heq _ _).trans (cst_heq _ _).symm)).trans ?_)
      exact Q0 _ (cst_heq _ _)
    · intro f g hf hg
      rw [segR1 X _ j _ _ _ f hf]
      refine (rh _ _).trans ?_
      refine HEq.symm ((hcomm X i j hij (cst hVi2 compFaceMap) (cst hVj sp1) w g
        (hg.trans (cst_heq _ _).symm) (cst hji compFaceMap) ((cst_heq _ _).trans (cst_heq _ _).symm)).trans ?_)
      exact Q1 _ (cst_heq _ _)
  apply eq_of_heq
  refine L.trans (HEq.trans ?_ R.symm)
  exact (hcomm X i j hij (cst hVi2 compFaceMap) (cst hVj compFaceMap) w (cst hij2 compFaceMap)
    ((cst_heq _ _).trans (cst_heq _ _).symm) (cst hji compFaceMap)
    ((cst_heq _ _).trans (cst_heq _ _).symm)).symm


theorem cst_rev {m n : Nat} (h : n = 2) (f : SimplexMap m 2) : (cst h f).rev = cst h f.rev := by
  subst h; rfl

theorem cf_rev : compFaceMap.rev = compFaceMap := by
  apply eq_of_heq; apply sm_heq rfl rfl
  intro j j' h
  simp only [SimplexMap.rev, revFin, compFaceMap]
  fin_cases j <;> fin_cases j' <;> simp_all

theorem sp0_rev : sp0.rev = sp1 := by
  apply eq_of_heq; apply sm_heq rfl rfl
  intro j j' h
  simp only [SimplexMap.rev, revFin, sp0, sp1, spineMap]
  fin_cases j <;> fin_cases j' <;> simp_all

theorem sp1_rev : sp1.rev = sp0 := by
  apply eq_of_heq; apply sm_heq rfl rfl
  intro j j' h
  simp only [SimplexMap.rev, revFin, sp0, sp1, spineMap]
  fin_cases j <;> fin_cases j' <;> simp_all

theorem tau_cast (i : Fin (p + q)) (a : X.mSet.obj (U p q)) :
    X.mSet.tau ((uu i 2).symm ▸ a) = (uu i 2).symm ▸ X.mSet.tau a :=
  eq_of_heq ((hT X _ a (uu i 2) (rh _ _)).trans (rh _ _).symm)

theorem tau_triv (i : Fin (p + q)) (hi : i.val < p) (a b : X.mSet.obj (U p q)) :
    X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau a) (X.mSet.tau b) := by
  have hv2 : updateDim (U p q) i 2 i = 2 := upd_self _ _ _
  obtain ⟨s, hs⟩ : ∃ s, s = X.segal2Inv (updateDim (U p q) i 2) i hv2
      ((uu i 2).symm ▸ a, (uu i 2).symm ▸ b) := ⟨_, rfl⟩
  have h2 : X.mSet.tau s = X.segal2Inv (updateDim (U p q) i 2) i hv2
      ((uu i 2).symm ▸ X.mSet.tau a, (uu i 2).symm ▸ X.mSet.tau b) := by
    apply segInj X _ i hv2
    · rw [X.mSet.mapAt_tau_triv i hi, segR0 X _ i _ _ _ _ (cst_heq _ _), hs,
        segR0 X _ i _ _ _ _ (cst_heq _ _), tau_cast]
    · rw [X.mSet.mapAt_tau_triv i hi, segR1 X _ i _ _ _ _ (cst_heq _ _), hs,
        segR1 X _ i _ _ _ _ (cst_heq _ _), tau_cast]
  apply eq_of_heq
  refine (hT X _ _ (uu i 2).symm (mul_heq X i a b)).trans ?_
  refine HEq.trans ?_ (mul_heq X i _ _).symm
  rw [← hs, ← X.mSet.mapAt_tau_triv i hi, h2]

theorem tau_sign (i : Fin (p + q)) (hi : p ≤ i.val) (a b : X.mSet.obj (U p q)) :
    X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau b) (X.mSet.tau a) := by
  have hv2 : updateDim (U p q) i 2 i = 2 := upd_self _ _ _
  obtain ⟨s, hs⟩ : ∃ s, s = X.segal2Inv (updateDim (U p q) i 2) i hv2
      ((uu i 2).symm ▸ a, (uu i 2).symm ▸ b) := ⟨_, rfl⟩
  have h2 : X.mSet.tau s = X.segal2Inv (updateDim (U p q) i 2) i hv2
      ((uu i 2).symm ▸ X.mSet.tau b, (uu i 2).symm ▸ X.mSet.tau a) := by
    apply segInj X _ i hv2
    · rw [X.mSet.mapAt_tau_sign i hi, cst_rev, sp0_rev, segR0 X _ i _ _ _ _ (cst_heq _ _), hs,
        segR1 X _ i _ _ _ _ (cst_heq _ _), tau_cast]
    · rw [X.mSet.mapAt_tau_sign i hi, cst_rev, sp1_rev, segR1 X _ i _ _ _ _ (cst_heq _ _), hs,
        segR0 X _ i _ _ _ _ (cst_heq _ _), tau_cast]
  have h3 : X.mSet.tau (X.mSet.mapAt i (cst hv2 compFaceMap) s) =
      X.mSet.mapAt i (cst hv2 compFaceMap) (X.mSet.tau s) := by
    rw [X.mSet.mapAt_tau_sign i hi, cst_rev, cf_rev]
  apply eq_of_heq
  refine (hT X _ _ (uu i 2).symm (mul_heq X i a b)).trans ?_
  refine HEq.trans ?_ (mul_heq X i _ _).symm
  rw [← hs, h3, h2]

theorem unit_eq (i j : Fin (p + q)) (hij : i ≠ j) : mixedUnit X i = mixedUnit X j := by
  calc mixedUnit X i = mixedMul X i (mixedUnit X i) (mixedUnit X i) := (mul_one' X i _).symm
    _ = mixedMul X i (mixedMul X j (mixedUnit X i) (mixedUnit X j))
          (mixedMul X j (mixedUnit X j) (mixedUnit X i)) := by
        rw [mul_one' X j, one_mul' X j]
    _ = mixedMul X j (mixedMul X i (mixedUnit X i) (mixedUnit X j))
          (mixedMul X i (mixedUnit X j) (mixedUnit X i)) := interchange X i j hij _ _ _ _
    _ = mixedMul X j (mixedUnit X j) (mixedUnit X j) := by rw [one_mul' X i, mul_one' X i]
    _ = mixedUnit X j := mul_one' X j _

theorem mul_eq (i j : Fin (p + q)) (hij : i ≠ j) (a b : X.mSet.obj (U p q)) :
    mixedMul X i a b = mixedMul X j a b := by
  have hu := unit_eq X i j hij
  calc mixedMul X i a b = mixedMul X i (mixedMul X j a (mixedUnit X j))
        (mixedMul X j (mixedUnit X j) b) := by rw [mul_one' X j, one_mul' X j]
    _ = mixedMul X j (mixedMul X i a (mixedUnit X j)) (mixedMul X i (mixedUnit X j) b) :=
        interchange X i j hij _ _ _ _
    _ = mixedMul X j a b := by rw [← hu, mul_one' X i, one_mul' X i]

theorem mul_comm' (i j : Fin (p + q)) (hij : i ≠ j) (a b : X.mSet.obj (U p q)) :
    mixedMul X i a b = mixedMul X i b a := by
  have hu := unit_eq X i j hij
  calc mixedMul X i a b = mixedMul X i (mixedMul X j (mixedUnit X j) a)
        (mixedMul X j b (mixedUnit X j)) := by rw [mul_one' X j, one_mul' X j]
    _ = mixedMul X j (mixedMul X i (mixedUnit X j) b) (mixedMul X i a (mixedUnit X j)) :=
        interchange X i j hij _ _ _ _
    _ = mixedMul X j b a := by rw [← hu, mul_one' X i, one_mul' X i]
    _ = mixedMul X i b a := (mul_eq X i j hij b a).symm

theorem exists_ne (hd : 2 ≤ p + q) (i : Fin (p + q)) : ∃ j : Fin (p + q), i ≠ j := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [e] at h; simp at h⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [e] at h; simp at h⟩

theorem part2A (hd : 2 ≤ p + q) :
    (∀ i j : Fin (p + q), mixedUnit X i = mixedUnit X j) ∧
      (∀ (i j : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
        mixedMul X i a b = mixedMul X j a b) ∧
      (∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
        mixedMul X i a b = mixedMul X i b a) ∧
      (∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
        X.mSet.tau (mixedMul X i a b) = mixedMul X i (X.mSet.tau a) (X.mSet.tau b)) := by
  have hc : ∀ (i : Fin (p + q)) (a b : X.mSet.obj (allOnes (p + q))),
      mixedMul X i a b = mixedMul X i b a := by
    intro i a b
    obtain ⟨j, hj⟩ := exists_ne hd i
    exact mul_comm' X i j hj a b
  refine ⟨?_, ?_, hc, ?_⟩
  · intro i j
    by_cases h : i = j
    · rw [h]
    · exact unit_eq X i j h
  · intro i j a b
    by_cases h : i = j
    · rw [h]
    · exact mul_eq X i j h a b
  · intro i a b
    by_cases hi : i.val < p
    · exact tau_triv X i hi a b
    · rw [tau_sign X i (by omega) a b, hc]

end P2

theorem part2B10 : ∀ X : MixedSegalSpace 1 0, ∀ a b : X.mSet.obj (allOnes 1),
    X.mSet.tau (mixedMul X ⟨0, by omega⟩ a b) =
      mixedMul X ⟨0, by omega⟩ (X.mSet.tau a) (X.mSet.tau b) :=
  fun X a b => tau_triv X ⟨0, by omega⟩ (by simp) a b

theorem part2B01 : ∀ X : MixedSegalSpace 0 1, ∀ a b : X.mSet.obj (allOnes 1),
    X.mSet.tau (mixedMul X ⟨0, by omega⟩ a b) =
      mixedMul X ⟨0, by omega⟩ (X.mSet.tau b) (X.mSet.tau a) :=
  fun X a b => tau_sign X ⟨0, by omega⟩ (by simp) a b

end OMA.P_mo_369984
namespace OMA.P_mo_369984

theorem sm_ext {m n : Nat} (f g : SimplexMap m n)
    (h : ∀ j, (f.toFun j).val = (g.toFun j).val) : f = g :=
  eq_of_heq (sm_heq rfl rfl f g (fun j j' hj => by rw [show j = j' from Fin.ext hj]; exact h j'))

theorem rr {n : Nat} (i : Fin (n + 1)) : revFin (revFin i) = i := by
  apply Fin.ext; simp only [revFin]; omega

def edge (n : Nat) (a b : Fin (n + 1)) (h : a.val ≤ b.val) : SimplexMap 1 n where
  toFun := fun j => if j.val = 0 then a else b
  mono := fun i j hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] <;> omega

def tri (n : Nat) (a b c : Fin (n + 1)) (h1 : a.val ≤ b.val) (h2 : b.val ≤ c.val) :
    SimplexMap 2 n where
  toFun := fun j => if j.val = 0 then a else if j.val = 1 then b else c
  mono := fun i j hij => by
    split_ifs <;> omega

def vtx (n : Nat) (a : Fin (n + 1)) : SimplexMap 0 n where
  toFun := fun _ => a
  mono := fun _ _ _ => le_refl _

theorem spine_rev (n : Nat) (k : Fin n) :
    (spineMap n k).rev = spineMap n ⟨n - 1 - k.val, by omega⟩ := by
  apply sm_ext; intro j
  have := k.isLt
  fin_cases j <;> simp [SimplexMap.rev, revFin, spineMap] <;> omega

theorem spine_edge (n : Nat) (k : Fin n) :
    spineMap n k = edge n ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (by simp) := by
  apply sm_ext; intro j
  fin_cases j <;> simp [spineMap, edge]

theorem degen_rev : degen0Map.rev = degen0Map := by
  apply sm_ext; intro j; simp [SimplexMap.rev, revFin, degen0Map]

theorem segalMap_tau (Xs : RealSSet) (n : Nat) (x : Xs.obj n) (k : Fin n) :
    segalMap Xs n (Xs.tau x) k = Xs.tau (segalMap Xs n x ⟨n - 1 - k.val, by omega⟩) := by
  simp only [segalMap]; rw [Xs.map_tau, spine_rev]

section SR
variable (X : SegalRealSpace)

theorem seg_inj (n : Nat) (x y : X.sSet.obj n)
    (h : ∀ k, segalMap X.sSet n x k = segalMap X.sSet n y k) : x = y := by
  rw [← X.segal_left_inv n x, ← X.segal_left_inv n y]
  congr 1; funext k; exact h k

theorem mapmap {k m n : Nat} (f : SimplexMap k m) (g : SimplexMap m n) (x : X.sSet.obj n) :
    X.sSet.map f (X.sSet.map g x) = X.sSet.map (SimplexMap.comp g f) x :=
  (X.sSet.map_comp f g x).symm

theorem D (n : Nat) (a : Fin (n + 1)) (z : X.sSet.obj n) :
    X.sSet.map (edge n a a (le_refl _)) z = segalUnit X := by
  have e : edge n a a (le_refl _) = SimplexMap.comp (vtx n a) degen0Map := by
    apply sm_ext; intro j; simp [edge, vtx, SimplexMap.comp]
  rw [e, ← mapmap, X.pt0_uniq (X.sSet.map (vtx n a) z)]; rfl

theorem T (n : Nat) (a b c : Fin (n + 1)) (h1 : a.val ≤ b.val) (h2 : b.val ≤ c.val)
    (z : X.sSet.obj n) :
    X.sSet.map (edge n a c (le_trans h1 h2)) z =
      segalMul X (X.sSet.map (edge n a b h1) z) (X.sSet.map (edge n b c h2) z) := by
  have e : edge n a c (le_trans h1 h2) = SimplexMap.comp (tri n a b c h1 h2) compFaceMap := by
    apply sm_ext; intro j; fin_cases j <;> simp [edge, tri, SimplexMap.comp, compFaceMap]
  rw [e, ← mapmap]
  unfold segalMul; congr 1
  apply seg_inj; intro k
  rw [X.segal_right_inv]
  simp only [segalMap]
  rw [mapmap]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte]
    congr 1; apply sm_ext; intro j; fin_cases j <;> simp [edge, tri, SimplexMap.comp, spineMap]
  · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
    congr 1; apply sm_ext; intro j; fin_cases j <;> simp [edge, tri, SimplexMap.comp, spineMap]

theorem segalMap_edge (n : Nat) (x : X.sSet.obj n) (k : Fin n) :
    segalMap X.sSet n x k = X.sSet.map (edge n ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (by simp)) x := by
  simp only [segalMap]; rw [spine_edge]

theorem edge01 (a : X.sSet.obj 1) : X.sSet.map (edge 1 0 1 (by simp)) a = a := by
  have : edge 1 0 1 (by simp) = SimplexMap.id 1 := by
    apply sm_ext; intro j; fin_cases j <;> simp [edge, SimplexMap.id]
  rw [this, X.sSet.map_id]

theorem one_mul_X (a : X.sSet.obj 1) : segalMul X (segalUnit X) a = a := by
  have := T X 1 0 0 1 (le_refl _) (by simp) a
  rw [D, edge01] at this
  exact this.symm

theorem mul_one_X (a : X.sSet.obj 1) : segalMul X a (segalUnit X) = a := by
  have := T X 1 0 1 1 (by simp) (le_refl _) a
  rw [D, edge01] at this
  exact this.symm

theorem assoc_X (a b c : X.sSet.obj 1) :
    segalMul X (segalMul X a b) c = segalMul X a (segalMul X b c) := by
  obtain ⟨w, hw⟩ : ∃ w, w = X.segalInv 3 (fun k => if k.val = 0 then a else if k.val = 1 then b else c) :=
    ⟨_, rfl⟩
  have c0 : X.sSet.map (edge 3 0 1 (by simp)) w = a := by
    have := congrFun (X.segal_right_inv 3 (fun k => if k.val = 0 then a else if k.val = 1 then b else c)) 0
    rw [← hw, segalMap_edge] at this; simpa using this
  have c1 : X.sSet.map (edge 3 1 2 (by simp)) w = b := by
    have := congrFun (X.segal_right_inv 3 (fun k => if k.val = 0 then a else if k.val = 1 then b else c)) 1
    rw [← hw, segalMap_edge] at this; simpa using this
  have c2 : X.sSet.map (edge 3 2 3 (by simp)) w = c := by
    have := congrFun (X.segal_right_inv 3 (fun k => if k.val = 0 then a else if k.val = 1 then b else c)) 2
    rw [← hw, segalMap_edge] at this; simpa using this
  have t1 := T X 3 0 2 3 (by simp) (by simp) w
  have t2 := T X 3 0 1 3 (by simp) (by simp) w
  have t3 := T X 3 0 1 2 (by simp) (by simp) w
  have t4 := T X 3 1 2 3 (by simp) (by simp) w
  rw [c0, c1] at t3; rw [c1, c2] at t4; rw [c2, t3] at t1; rw [c0, t4] at t2
  rw [t1] at t2; exact t2

theorem tau_unit_X : X.sSet.tau (segalUnit X) = segalUnit X := by
  unfold segalUnit
  have := X.sSet.map_tau degen0Map X.pt0
  rw [degen_rev, X.pt0_uniq (X.sSet.tau X.pt0)] at this
  exact this.symm

theorem tau_mul_X (a b : X.sSet.obj 1) :
    X.sSet.tau (segalMul X a b) = segalMul X (X.sSet.tau b) (X.sSet.tau a) := by
  unfold segalMul
  have := X.sSet.map_tau compFaceMap (X.segalInv 2 (fun k => if k.val = 0 then a else b))
  rw [cf_rev] at this
  rw [← this]; congr 1
  apply seg_inj; intro k
  rw [segalMap_tau, X.segal_right_inv, X.segal_right_inv]
  fin_cases k <;> simp

theorem part1A :
      (∀ (n : Nat) (x : X.sSet.obj n),
        segalMap X.sSet n (X.sSet.tau x) = segalTargetTau X.sSet n (segalMap X.sSet n x)) ∧
      (∀ a b c, segalMul X (segalMul X a b) c = segalMul X a (segalMul X b c)) ∧
      (∀ a, segalMul X (segalUnit X) a = a) ∧
      (∀ a, segalMul X a (segalUnit X) = a) ∧
      (X.sSet.tau (segalUnit X) = segalUnit X) ∧
      (∀ a b, X.sSet.tau (segalMul X a b) = segalMul X (X.sSet.tau b) (X.sSet.tau a)) :=
  ⟨fun n x => funext fun k => segalMap_tau X.sSet n x k, assoc_X X, one_mul_X X, mul_one_X X,
    tau_unit_X X, tau_mul_X X⟩

end SR

/-- uniqueness of Segal real spaces with isomorphic extracted structure -/
theorem uniq (X Y : SegalRealSpace) (toG : X.sSet.obj 1 → Y.sSet.obj 1)
    (invG : Y.sSet.obj 1 → X.sSet.obj 1) (h1 : ∀ a, invG (toG a) = a) (h2 : ∀ b, toG (invG b) = b)
    (hu : toG (segalUnit X) = segalUnit Y)
    (hm : ∀ a b, toG (segalMul X a b) = segalMul Y (toG a) (toG b))
    (ht : ∀ a, toG (X.sSet.tau a) = Y.sSet.tau (toG a)) : Nonempty (RealSSetIso X.sSet Y.sSet) := by
  let toF : {n : Nat} → X.sSet.obj n → Y.sSet.obj n :=
    fun {n} x => Y.segalInv n (fun k => toG (segalMap X.sSet n x k))
  let invF : {n : Nat} → Y.sSet.obj n → X.sSet.obj n :=
    fun {n} y => X.segalInv n (fun k => invG (segalMap Y.sSet n y k))
  have sT : ∀ {n} (x : X.sSet.obj n) k, segalMap Y.sSet n (toF x) k = toG (segalMap X.sSet n x k) := by
    intro n x k; simp only [toF]; rw [Y.segal_right_inv]
  have key : ∀ {n} (x : X.sSet.obj n) (l : Nat) (a b : Fin (n + 1)) (hab : b.val = a.val + l),
      toG (X.sSet.map (edge n a b (by omega)) x) = Y.sSet.map (edge n a b (by omega)) (toF x) := by
    intro n x l
    induction l with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this
      rw [D, D, hu]
    | succ l ih =>
      intro a b hab
      have hc : a.val + l < n + 1 := by omega
      rw [T X n a ⟨a.val + l, hc⟩ b (by simp) (by simp; omega),
        T Y n a ⟨a.val + l, hc⟩ b (by simp) (by simp; omega), hm, ih a _ rfl]
      congr 1
      have hk : a.val + l < n := by omega
      have e1 : segalMap X.sSet n x ⟨a.val + l, hk⟩ = X.sSet.map (edge n ⟨a.val + l, hc⟩
          ⟨a.val + l + 1, by omega⟩ (by simp)) x := segalMap_edge X n x _
      have e2 : segalMap Y.sSet n (toF x) ⟨a.val + l, hk⟩ = Y.sSet.map (edge n ⟨a.val + l, hc⟩
          ⟨a.val + l + 1, by omega⟩ (by simp)) (toF x) := segalMap_edge Y n (toF x) _
      have hedge : ∀ h', edge n ⟨a.val + l, hc⟩ b h' = edge n ⟨a.val + l, hc⟩
          ⟨a.val + l + 1, by omega⟩ (by simp) :=
        fun h' => sm_ext _ _ (by intro j; fin_cases j <;> simp [edge] <;> omega)
      rw [hedge, ← e1, ← e2]
      exact (sT x _).symm
  refine ⟨⟨fun x => toF x, fun y => invF y, ?_, ?_, ?_, ?_⟩⟩
  · intro n x; simp only [toF, invF]
    conv_rhs => rw [← X.segal_left_inv n x]
    congr 1; funext k; rw [Y.segal_right_inv, h1]
  · intro n y; simp only [toF, invF]
    conv_rhs => rw [← Y.segal_left_inv n y]
    congr 1; funext k; rw [X.segal_right_inv, h2]
  · intro m n f x
    apply seg_inj Y; intro k
    rw [sT]
    simp only [segalMap]
    rw [mapmap, mapmap]
    have e : SimplexMap.comp f (spineMap m k) =
        edge n (f.toFun ⟨k.val, by omega⟩) (f.toFun ⟨k.val + 1, by omega⟩)
          (f.mono _ _ (by simp)) := by
      apply sm_ext; intro j; fin_cases j <;> simp [SimplexMap.comp, spineMap, edge]
    rw [e]
    exact key x _ _ _ (Nat.add_sub_of_le (f.mono _ _ (by simp))).symm
  · intro n x
    apply seg_inj Y; intro k
    rw [sT, segalMap_tau, segalMap_tau, sT, ht]

/-! The real nerve. -/

section Nerve
variable (M : AntiInvMonoid)

def segL (u : Nat → M.Carrier) (a : Nat) : Nat → M.Carrier
  | 0 => M.one
  | l + 1 => M.mul (segL u a l) (u (a + l))

theorem segL_add (u : Nat → M.Carrier) (a l1 l2 : Nat) :
    segL M u a (l1 + l2) = M.mul (segL M u a l1) (segL M u (a + l1) l2) := by
  induction l2 with
  | zero => simp [segL, M.mul_one]
  | succ l ih =>
    rw [← Nat.add_assoc, segL, ih, segL, M.mul_assoc, Nat.add_assoc]

def NObj (n : Nat) : Type := { w : Fin (n + 1) → Fin (n + 1) → M.Carrier //
  (∀ a b : Fin (n + 1), b.val < a.val → w a b = M.one) ∧ (∀ a, w a a = M.one) ∧
  (∀ a b c : Fin (n + 1), a.val ≤ b.val → b.val ≤ c.val → M.mul (w a b) (w b c) = w a c) }

def nmap {m n : Nat} (f : SimplexMap m n) (w : NObj M n) : NObj M m :=
  ⟨fun i j => w.1 (f.toFun i) (f.toFun j), by
    refine ⟨fun a b h => ?_, fun a => w.2.2.1 _, fun a b c h1 h2 => w.2.2.2 _ _ _ (f.mono _ _ h1) (f.mono _ _ h2)⟩
    rcases Nat.lt_or_eq_of_le (f.mono b a (le_of_lt h)) with h' | h'
    · exact w.2.1 _ _ h'
    · show w.1 (f.toFun a) (f.toFun b) = M.one
      rw [show f.toFun b = f.toFun a from Fin.ext h', w.2.2.1]⟩

def ntau {n : Nat} (w : NObj M n) : NObj M n :=
  ⟨fun a b => M.tau (w.1 (revFin b) (revFin a)), by
    refine ⟨fun a b h => ?_, fun a => ?_, fun a b c h1 h2 => ?_⟩
    · show M.tau (w.1 (revFin b) (revFin a)) = M.one
      rw [w.2.1 _ _ (by simp only [revFin]; omega), M.tau_one]
    · show M.tau (w.1 (revFin a) (revFin a)) = M.one
      rw [w.2.2.1, M.tau_one]
    · show M.mul (M.tau (w.1 (revFin b) (revFin a))) (M.tau (w.1 (revFin c) (revFin b))) =
        M.tau (w.1 (revFin c) (revFin a))
      rw [← M.tau_mul, w.2.2.2 _ _ _ (by simp only [revFin]; omega) (by simp only [revFin]; omega)]⟩

def nerveS : RealSSet where
  obj := NObj M
  map := fun f w => nmap M f w
  map_id := fun x => rfl
  map_comp := fun f g x => rfl
  tau := fun w => ntau M w
  tau_invol := fun x => by
    apply Subtype.ext; funext a b; simp only [ntau, rr, M.tau_invol]
  map_tau := fun f x => by
    apply Subtype.ext; funext a b; simp only [ntau, nmap, SimplexMap.rev, rr]

def uOf {n : Nat} (v : Fin n → NObj M 1) : Nat → M.Carrier :=
  fun i => if h : i < n then (v ⟨i, h⟩).1 0 1 else M.one

def nInv (n : Nat) (v : Fin n → NObj M 1) : NObj M n :=
  ⟨fun a b => if a.val ≤ b.val then segL M (uOf M v) a.val (b.val - a.val) else M.one, by
    refine ⟨fun a b h => by simp only [show ¬ a.val ≤ b.val by omega, ↓reduceIte],
      fun a => by simp [segL], fun a b c h1 h2 => ?_⟩
    simp only [h1, h2, le_trans h1 h2, ↓reduceIte]
    have e1 : c.val - a.val = (b.val - a.val) + (c.val - b.val) := by omega
    have e2 : a.val + (b.val - a.val) = b.val := by omega
    rw [e1, segL_add, e2]⟩

theorem nerve_left (n : Nat) (w : NObj M n) :
    nInv M n (segalMap (nerveS M) n w) = w := by
  apply Subtype.ext; funext a b
  simp only [nInv]
  split_ifs with h
  · have key : ∀ (l : Nat) (a c : Fin (n + 1)), c.val = a.val + l →
        segL M (uOf M (segalMap (nerveS M) n w)) a.val l = w.1 a c := by
      intro l
      induction l with
      | zero => intro a c hc; rw [show c = a from Fin.ext (by omega), w.2.2.1]; rfl
      | succ l ih =>
        intro a c hc
        have hb : a.val + l < n + 1 := by omega
        rw [segL, ih a ⟨a.val + l, hb⟩ rfl, ← w.2.2.2 a ⟨a.val + l, hb⟩ c (by simp) (by simp; omega)]
        congr 1
        simp only [uOf, show a.val + l < n by omega, ↓reduceDIte, segalMap, nerveS, nmap, spineMap,
          Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
        obtain ⟨cv, hcv⟩ := c
        simp only at hc
        subst hc
        rfl
    exact key _ a b (by omega)
  · exact (w.2.1 a b (by omega)).symm

theorem nerve_right (n : Nat) (v : Fin n → NObj M 1) :
    segalMap (nerveS M) n (nInv M n v) = v := by
  funext k; apply Subtype.ext; funext a b
  have hk := k.isLt
  simp only [segalMap, nerveS, nmap, nInv, spineMap]
  fin_cases a <;> fin_cases b
  · simp [segL, (v k).2.2.1]
  · simp [segL, uOf, M.one_mul]
  · simp [(v k).2.1 1 0 (by simp)]
  · simp [segL, (v k).2.2.1]

def nerve : SegalRealSpace where
  sSet := nerveS M
  pt0 := ⟨fun _ _ => M.one, ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => M.one_mul _⟩⟩
  pt0_uniq := fun x => by
    apply Subtype.ext; funext a b
    rw [show a = 0 from Fin.ext (by have := a.isLt; simp),
      show b = 0 from Fin.ext (by have := b.isLt; simp)]
    exact x.2.2.1 0
  segalInv := nInv M
  segal_left_inv := nerve_left M
  segal_right_inv := nerve_right M

def toF (a : M.Carrier) : (nerve M).sSet.obj 1 :=
  ⟨fun x y => if x.val = 0 ∧ y.val = 1 then a else M.one, by
    refine ⟨fun x y h => ?_, fun x => ?_, fun x y z h1 h2 => ?_⟩
    · simp only [show ¬ (x.val = 0 ∧ y.val = 1) by omega, ↓reduceIte]
    · simp only [show ¬ (x.val = 0 ∧ x.val = 1) by omega, ↓reduceIte]
    · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [M.one_mul, M.mul_one]⟩

def invF (w : (nerve M).sSet.obj 1) : M.Carrier := w.1 0 1

theorem nerve_props :
    (∀ a, invF M (toF M a) = a) ∧ (∀ b, toF M (invF M b) = b) ∧
      toF M M.one = segalUnit (nerve M) ∧
      (∀ a b, toF M (M.mul a b) = segalMul (nerve M) (toF M a) (toF M b)) ∧
      (∀ a, toF M (M.tau a) = (nerve M).sSet.tau (toF M a)) := by
  refine ⟨fun a => by simp [invF, toF], fun b => ?_, ?_, fun a b => ?_, fun a => ?_⟩
  · apply Subtype.ext; funext x y
    fin_cases x <;> fin_cases y
    · simp [toF, invF, b.2.2.1 0]
    · simp [toF, invF]
    · simp [toF, invF, b.2.1 1 0 (by simp)]
    · simp [toF, invF, b.2.2.1 1]
  · apply Subtype.ext; funext x y
    simp only [toF, segalUnit, nerve, nerveS, nmap]
    split_ifs <;> rfl
  · apply Subtype.ext; funext x y
    simp only [toF, segalMul, nerve, nerveS, nmap, nInv, compFaceMap]
    fin_cases x <;> fin_cases y <;> simp [segL, uOf, toF, M.one_mul]
  · apply Subtype.ext; funext x y
    simp only [toF, nerve, nerveS, ntau, revFin]
    fin_cases x <;> fin_cases y <;> simp [M.tau_one]

end Nerve

end OMA.P_mo_369984
namespace OMA.P_mo_369984

section P3
variable {G : FinGroup}

theorem pm_ext {S T : FinPointedGSet G} (f g : PointedGMap S T) (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  obtain ⟨f1, a1, b1⟩ := f
  obtain ⟨f2, a2, b2⟩ := g
  have : f1 = f2 := funext h
  subst this; rfl

def trivS (G : FinGroup) (n : Nat) : FinPointedGSet G where
  card := n
  act := fun _ x => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

theorem triv_act {m n : Nat} (φ : Option (Fin m) → Option (Fin n)) (x : Fin m) :
    φ (some x) = Option.map (fun y => y) (φ (some x)) := by
  cases φ (some x) <;> rfl

def tmap {S T : FinPointedGSet G} (hS : ∀ g x, S.act g x = x) (hT : ∀ g x, T.act g x = x)
    (φ : Option (Fin S.card) → Option (Fin T.card)) (h : φ none = none) : PointedGMap S T where
  toFun := φ
  map_none := h
  map_act := fun g x => by
    rw [hS]
    have : T.act g = fun y => y := funext (hT g)
    rw [this]; exact triv_act φ x

def projF (n : Nat) (k : Fin n) : Option (Fin n) → Option (Fin 1)
  | none => none
  | some y => if y = k then some 0 else none

def proj (S : FinPointedGSet G) (hS : ∀ g x, S.act g x = x) (k : Fin S.card) :
    PointedGMap S (unitPointedGSet G) :=
  tmap hS (fun _ _ => rfl) (projF S.card k) rfl

variable (F : SpecialGammaGSpace G)

theorem segP (S : FinPointedGSet G) (hS : ∀ g x, S.act g x = x) (x : (F.obj S).Carrier)
    (k : Fin S.card) : F.segal S x k = F.map (proj S hS k) x :=
  F.segal_char _ k (proj S hS k) (fun y => rfl) x

theorem gInj (T : FinPointedGSet G) (x y : (F.obj T).Carrier)
    (h : ∀ k, F.segal T x k = F.segal T y k) : x = y := by
  rw [← F.segal_left_inv T x, ← F.segal_left_inv T y]
  congr 1; funext k; exact h k

theorem obj0_eq (x : (F.obj (zeroPointedGSet G)).Carrier) :
    x = F.segalInv (zeroPointedGSet G) Fin.elim0 := by
  apply gInj F; intro k; exact Fin.elim0 k

def k0 : Fin (twoPointedGSet G).card := ⟨0, by show 0 < 2; omega⟩
def k1 : Fin (twoPointedGSet G).card := ⟨1, by show 1 < 2; omega⟩
def j0 : Fin (trivS G 3).card := ⟨0, by show 0 < 3; omega⟩
def j1 : Fin (trivS G 3).card := ⟨1, by show 1 < 3; omega⟩
def j2 : Fin (trivS G 3).card := ⟨2, by show 2 < 3; omega⟩

def s2 (a b : (F.obj (unitPointedGSet G)).Carrier) : (F.obj (twoPointedGSet G)).Carrier :=
  F.segalInv (twoPointedGSet G) (fun k => if k.val = 0 then a else b)

theorem segMapT {S T : FinPointedGSet G} (hT : ∀ g x, T.act g x = x) (f : PointedGMap S T)
    (x : (F.obj S).Carrier) (k : Fin T.card) :
    F.segal T (F.map f x) k = F.map (PointedGMap.comp (proj T hT k) f) x := by
  rw [segP F T hT, F.map_comp]

theorem s2_char (a b : (F.obj (unitPointedGSet G)).Carrier) (x : (F.obj (twoPointedGSet G)).Carrier)
    (h0 : F.segal (twoPointedGSet G) x k0 = a)
    (h1 : F.segal (twoPointedGSet G) x k1 = b) :
    s2 F a b = x := by
  apply gInj F; intro k
  unfold s2; rw [F.segal_right_inv]
  obtain ⟨kv, hk⟩ := k
  rcases kv with _ | _ | kv
  · exact h0.symm
  · exact h1.symm
  · exact absurd hk (by simp [twoPointedGSet])

theorem hT2 : ∀ g x, (twoPointedGSet G).act g x = x := fun _ _ => rfl
theorem hT3 : ∀ g x, (trivS G 3).act g x = x := fun _ _ => rfl

def swapM : PointedGMap (twoPointedGSet G) (twoPointedGSet G) :=
  tmap (fun _ _ => rfl) (fun _ _ => rfl)
    (fun o => match o with | none => none | some y => some (if y.val = 0 then (1 : Fin 2) else (0 : Fin 2))) rfl

def P2 (k : Fin (twoPointedGSet G).card) : PointedGMap (twoPointedGSet G) (unitPointedGSet G) :=
  proj (twoPointedGSet G) hT2 k

def P3 (k : Fin (trivS G 3).card) : PointedGMap (trivS G 3) (unitPointedGSet G) :=
  proj (trivS G 3) hT3 k

theorem add_comm_F (a b : (F.obj (unitPointedGSet G)).Carrier) : gammaAdd F a b = gammaAdd F b a := by
  have hs : F.map (swapM (G := G)) (s2 F a b) = s2 F b a := by
    symm; apply s2_char
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k0) (swapM (G := G)) = proj (twoPointedGSet G) hT2 k1 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), ← segP]
      unfold s2; rw [F.segal_right_inv]; simp [k0, k1]
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k1) (swapM (G := G)) = proj (twoPointedGSet G) hT2 k0 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), ← segP]
      unfold s2; rw [F.segal_right_inv]; simp [k0, k1]
  unfold gammaAdd
  change F.map (fold2Map G) (s2 F a b) = F.map (fold2Map G) (s2 F b a)
  rw [← hs, ← F.map_comp]
  congr 1
  apply pm_ext; intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)

def incl1 : PointedGMap (unitPointedGSet G) (twoPointedGSet G) :=
  tmap (fun _ _ => rfl) (fun _ _ => rfl) (fun o => match o with | none => none | some _ => some (0 : Fin 2)) rfl

def term1 : PointedGMap (unitPointedGSet G) (zeroPointedGSet G) where
  toFun := fun _ => none
  map_none := rfl
  map_act := fun _ _ => rfl

theorem add_zero_F (a : (F.obj (unitPointedGSet G)).Carrier) : gammaAdd F a (gammaZero F) = a := by
  have hs : s2 F a (gammaZero F) = F.map (incl1 (G := G)) a := by
    apply s2_char
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k0) (incl1 (G := G)) = PointedGMap.id _ from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), F.map_id]
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k1) (incl1 (G := G)) =
          PointedGMap.comp (zeroToOneMap G) (term1 (G := G)) from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), F.map_comp,
        obj0_eq F (F.map term1 a)]
      rfl
  unfold gammaAdd
  change F.map (fold2Map G) (s2 F a (gammaZero F)) = a
  rw [hs, ← F.map_comp]
  rw [show PointedGMap.comp (fold2Map G) (incl1 (G := G)) = PointedGMap.id _ from
    pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), F.map_id]

def tm3 (φ : Option (Fin 3) → Option (Fin 2)) (h : φ none = none) :
    PointedGMap (trivS G 3) (twoPointedGSet G) := tmap (fun _ _ => rfl) (fun _ _ => rfl) φ h

theorem add_assoc_F (a b c : (F.obj (unitPointedGSet G)).Carrier) :
    gammaAdd F (gammaAdd F a b) c = gammaAdd F a (gammaAdd F b c) := by
  obtain ⟨w, hw⟩ : ∃ w, w = F.segalInv (trivS G 3)
      (fun k => if k.val = 0 then a else if k.val = 1 then b else c) := ⟨_, rfl⟩
  have sw : ∀ k : Fin (trivS G 3).card, F.segal (trivS G 3) w k = if k.val = 0 then a else if k.val = 1 then b else c := by
    intro k; rw [hw, F.segal_right_inv]
  let g01 := tm3 (G := G) (fun o => match o with
    | none => none | some y => if y.val = 0 then some (0 : Fin 2) else if y.val = 1 then some (1 : Fin 2) else none) rfl
  let g12 := tm3 (G := G) (fun o => match o with
    | none => none | some y => if y.val = 0 then none else if y.val = 1 then some (0 : Fin 2) else some (1 : Fin 2)) rfl
  let f12 := tm3 (G := G) (fun o => match o with
    | none => none | some y => if y.val = 2 then some (1 : Fin 2) else some (0 : Fin 2)) rfl
  let f01 := tm3 (G := G) (fun o => match o with
    | none => none | some y => if y.val = 0 then some (0 : Fin 2) else some (1 : Fin 2)) rfl
  have hg01 : F.map g01 w = s2 F a b := by
    symm; apply s2_char
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k0) g01 = proj (trivS G 3) hT3 j0 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), ← segP, sw]; rfl
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k1) g01 = proj (trivS G 3) hT3 j1 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), ← segP, sw]; rfl
  have hg12 : F.map g12 w = s2 F b c := by
    symm; apply s2_char
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k0) g12 = proj (trivS G 3) hT3 j1 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), ← segP, sw]; rfl
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k1) g12 = proj (trivS G 3) hT3 j2 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), ← segP, sw]; rfl
  have hf12 : F.map f12 w = s2 F (gammaAdd F a b) c := by
    symm; apply s2_char
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k0) f12 = PointedGMap.comp (fold2Map G) g01 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), F.map_comp, hg01]; rfl
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k1) f12 = proj (trivS G 3) hT3 j2 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), ← segP, sw]; rfl
  have hf01 : F.map f01 w = s2 F a (gammaAdd F b c) := by
    symm; apply s2_char
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k0) f01 = proj (trivS G 3) hT3 j0 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), ← segP, sw]; rfl
    · rw [segMapT F hT2, show PointedGMap.comp (proj (twoPointedGSet G) hT2 k1) f01 = PointedGMap.comp (fold2Map G) g12 from
        pm_ext _ _ (by intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)), F.map_comp, hg12]; rfl
  unfold gammaAdd
  change F.map (fold2Map G) (s2 F (gammaAdd F a b) c) = F.map (fold2Map G) (s2 F a (gammaAdd F b c))
  rw [← hf12, ← hf01, ← F.map_comp, ← F.map_comp]
  congr 1
  apply pm_ext; intro o; rcases o with _ | ⟨_ | _ | _ | _, hy⟩ <;> first | rfl | (exfalso; simp [twoPointedGSet, trivS, unitPointedGSet] at hy <;> omega)

theorem act_zero_F (g : G.Carrier) : (F.obj (unitPointedGSet G)).act g (gammaZero F) = gammaZero F := by
  unfold gammaZero
  rw [← F.map_act, obj0_eq F ((F.obj (zeroPointedGSet G)).act g _)]

theorem act_add_F (g : G.Carrier) (a b : (F.obj (unitPointedGSet G)).Carrier) :
    (F.obj (unitPointedGSet G)).act g (gammaAdd F a b) =
      gammaAdd F ((F.obj (unitPointedGSet G)).act g a) ((F.obj (unitPointedGSet G)).act g b) := by
  unfold gammaAdd
  rw [← F.map_act]
  congr 1
  apply gInj F; intro k
  rw [F.segal_act, F.segal_right_inv, F.segal_right_inv]
  change (F.obj (unitPointedGSet G)).act g (if k.val = 0 then a else b) = _
  split_ifs <;> rfl

theorem part3A :
    (∀ a b c, gammaAdd F (gammaAdd F a b) c = gammaAdd F a (gammaAdd F b c)) ∧
      (∀ a, gammaAdd F (gammaZero F) a = a) ∧
      (∀ a, gammaAdd F a (gammaZero F) = a) ∧
      (∀ a b, gammaAdd F a b = gammaAdd F b a) ∧
      (∀ g, (F.obj (unitPointedGSet G)).act g (gammaZero F) = gammaZero F) ∧
      (∀ g a b, (F.obj (unitPointedGSet G)).act g (gammaAdd F a b) =
        gammaAdd F ((F.obj (unitPointedGSet G)).act g a) ((F.obj (unitPointedGSet G)).act g b)) :=
  ⟨add_assoc_F F, fun a => by rw [add_comm_F, add_zero_F], add_zero_F F, add_comm_F F,
    act_zero_F F, act_add_F F⟩

end P3

end OMA.P_mo_369984
namespace OMA.P_mo_369984

section P3B
variable {G : FinGroup}

theorem inv_eq_of (a b : G.Carrier) (h : G.mul a b = G.one) : b = G.inv a := by
  calc b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.mul_left_inv]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc _ _ _
    _ = G.inv a := by rw [h, G.mul_one]

theorem inv_one' : G.inv G.one = G.one := (inv_eq_of G.one G.one (G.one_mul _)).symm

theorem inv_mul' (g h : G.Carrier) : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
  symm; apply inv_eq_of
  rw [G.mul_assoc, ← G.mul_assoc h, G.mul_right_inv, G.one_mul, G.mul_right_inv]

instance acm (M : CommGMonoid G) : AddCommMonoid M.Carrier where
  add := M.add
  zero := M.zero
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  nsmul := fun n x => Nat.recOn n M.zero (fun _ y => M.add y x)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

variable (M : CommGMonoid G)

def gobj (T : FinPointedGSet G) : GSet G where
  Carrier := Fin T.card → M.Carrier
  act := fun g x k => M.act g (x (T.act (G.inv g) k))
  act_one := fun x => by
    funext k; simp only [inv_one', T.act_one, M.act_one]
  act_mul := fun g h x => by
    funext k; simp only [inv_mul', T.act_mul, M.act_mul]

def gmapF {S T : FinPointedGSet G} (f : PointedGMap S T) (x : Fin S.card → M.Carrier) :
    Fin T.card → M.Carrier :=
  fun t => ∑ s, if f.toFun (some s) = some t then x s else 0

def actHom (g : G.Carrier) : M.Carrier →+ M.Carrier :=
  { toFun := M.act g, map_zero' := M.act_zero g, map_add' := M.act_add g }

theorem gmap_id {S : FinPointedGSet G} (x : Fin S.card → M.Carrier) :
    gmapF M (PointedGMap.id S) x = x := by
  funext t
  simp [gmapF, PointedGMap.id]

theorem gmap_comp {R S T : FinPointedGSet G} (f : PointedGMap S T) (e : PointedGMap R S)
    (x : Fin R.card → M.Carrier) :
    gmapF M (PointedGMap.comp f e) x = gmapF M f (gmapF M e x) := by
  funext t
  simp only [gmapF, PointedGMap.comp]
  have h1 : ∀ s, (if f.toFun (some s) = some t then
      (∑ r, if e.toFun (some r) = some s then x r else 0) else 0) =
      ∑ r, if e.toFun (some r) = some s then (if f.toFun (some s) = some t then x r else 0) else 0 := by
    intro s; split_ifs with h <;> simp
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rcases Option.eq_none_or_eq_some (e.toFun (some r)) with hc | ⟨s0, hc⟩
  · simp only [hc, f.map_none]; simp
  · simp only [hc]; simp

theorem gmap_act {S T : FinPointedGSet G} (f : PointedGMap S T) (g : G.Carrier)
    (x : Fin S.card → M.Carrier) :
    gmapF M f ((gobj M S).act g x) = (gobj M T).act g (gmapF M f x) := by
  funext t
  simp only [gmapF, gobj]
  have hsum := map_sum (actHom M g) (fun s => if f.toFun (some s) = some (T.act (G.inv g) t)
    then x s else 0) Finset.univ
  change _ = (actHom M g) _
  rw [hsum]
  have hinvS : ∀ s, S.act g (S.act (G.inv g) s) = s := by
    intro s; rw [← S.act_mul, G.mul_right_inv, S.act_one]
  have hinvS' : ∀ s, S.act (G.inv g) (S.act g s) = s := by
    intro s; rw [← S.act_mul, G.mul_left_inv, S.act_one]
  have hinvT : ∀ s, T.act g (T.act (G.inv g) s) = s := by
    intro s; rw [← T.act_mul, G.mul_right_inv, T.act_one]
  let eS : Fin S.card ≃ Fin S.card :=
    { toFun := S.act (G.inv g), invFun := S.act g, left_inv := hinvS, right_inv := hinvS' }
  apply Fintype.sum_equiv eS
  intro s
  simp only [eS, Equiv.coe_fn_mk, f.map_act]
  have key : (Option.map (T.act (G.inv g)) (f.toFun (some s)) = some (T.act (G.inv g) t)) ↔
      f.toFun (some s) = some t := by
    constructor
    · intro h
      cases hc : f.toFun (some s) with
      | none => rw [hc] at h; simp at h
      | some u =>
        rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h
        have := congrArg (T.act g) h
        rw [hinvT, hinvT] at this; rw [this]
    · intro h; rw [h]; rfl
  by_cases hc : f.toFun (some s) = some t
  · rw [if_pos hc, if_pos (key.mpr hc)]; rfl
  · rw [if_neg hc, if_neg (fun h => hc (key.mp h))]; exact (M.act_zero g).symm

theorem sum2 (f : Fin (twoPointedGSet G).card → M.Carrier) : ∑ s, f s = M.add (f k0) (f k1) :=
  Fin.sum_univ_two f

def gF : SpecialGammaGSpace G where
  obj := gobj M
  map := fun f x => gmapF M f x
  map_id := fun x => gmap_id M x
  map_comp := fun f e x => gmap_comp M f e x
  map_act := fun f g x => gmap_act M f g x
  segal := fun T x k => fun _ => x k
  segalInv := fun T v k => v k ⟨0, Nat.zero_lt_one⟩
  segal_left_inv := fun T x => rfl
  segal_right_inv := fun T v => by
    funext k j
    rw [show j = ⟨0, Nat.zero_lt_one⟩ from Fin.ext (by have h := j.isLt; change j.val < 1 at h; show j.val = 0; omega)]
  segal_act := fun T g x k => rfl
  segal_char := fun T k p hp x => by
    funext j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (by have h := j.isLt; change j.val < 1 at h; show j.val = 0; omega)
    subst hj
    show x k = ∑ s, if p.toFun (some s) = some ⟨0, Nat.zero_lt_one⟩ then x s else 0
    rw [Finset.sum_eq_single k]
    · rw [hp k, if_pos (rfl : k = k)]; exact (if_pos rfl).symm
    · intro b _ hb
      rw [hp b, if_neg hb]; exact if_neg (fun h => nomatch h)
    · intro h; exact absurd (Finset.mem_univ k) h

theorem part3B : ∃ F : SpecialGammaGSpace G,
    ∃ (toF : M.Carrier → (F.obj (unitPointedGSet G)).Carrier)
      (invF : (F.obj (unitPointedGSet G)).Carrier → M.Carrier),
      (∀ a, invF (toF a) = a) ∧
      (∀ b, toF (invF b) = b) ∧
      toF M.zero = gammaZero F ∧
      (∀ a b, toF (M.add a b) = gammaAdd F (toF a) (toF b)) ∧
      (∀ g a, toF (M.act g a) = (F.obj (unitPointedGSet G)).act g (toF a)) := by
  refine ⟨gF M, fun a _ => a, fun y => y ⟨0, Nat.zero_lt_one⟩, fun a => rfl, fun b => ?_, ?_,
    fun a b => ?_, fun g a => rfl⟩
  · funext j
    rw [show j = ⟨0, Nat.zero_lt_one⟩ from
      Fin.ext (by have h := j.isLt; change j.val < 1 at h; show j.val = 0; omega)]
  · funext j
    simp only [gammaZero, gF, gmapF]
    exact (Finset.sum_eq_zero (fun i _ => Fin.elim0 i)).symm
  · funext j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (by have h := j.isLt; change j.val < 1 at h; show j.val = 0; omega)
    subst hj
    show M.add a b = gmapF M (fold2Map G) _ _
    unfold gmapF
    rw [sum2]
    rfl

end P3B

end OMA.P_mo_369984
namespace OMA.P_mo_369984

section P1C
variable (M : AntiInvGroup)

instance grp : Group M.Carrier where
  mul := M.mul
  one := M.one
  inv := M.inv
  mul_assoc := M.mul_assoc
  one_mul := M.one_mul
  mul_one := M.mul_one
  inv_mul_cancel := M.mul_left_inv

theorem fixOf (x : (nerve M.toAntiInvMonoid).sSet.obj 1)
    (hx : (nerve M.toAntiInvMonoid).sSet.tau x = x) :
    M.tau (invF M.toAntiInvMonoid x) = invF M.toAntiInvMonoid x := by
  obtain ⟨p1, p2, _, _, pt⟩ := nerve_props M.toAntiInvMonoid
  have := pt (invF _ x)
  rw [p2, hx] at this
  rw [← p1 (M.tau _), this]

theorem ef0 : edgewiseFace0 = spineMap 3 1 := by
  apply sm_ext; intro j; fin_cases j <;> simp [edgewiseFace0, spineMap]

theorem ef1 : edgewiseFace1 = edge 3 0 3 (by simp) := by
  apply sm_ext; intro j; fin_cases j <;> simp [edgewiseFace1, edge]

def vv (a : M.Carrier) (g : symElems M.toAntiInvMonoid) (k : Fin 3) :
    (nerve M.toAntiInvMonoid).sSet.obj 1 :=
  if k.val = 0 then toF M.toAntiInvMonoid a else if k.val = 1 then toF M.toAntiInvMonoid g.1
  else toF M.toAntiInvMonoid (M.tau a)

theorem part1C :
    ∃ X : SegalRealSpace,
        (∃ (e0 : symElems M.toAntiInvMonoid → realFix0 X.sSet)
           (e0Inv : realFix0 X.sSet → symElems M.toAntiInvMonoid),
          (∀ g, e0Inv (e0 g) = g) ∧ (∀ x, e0 (e0Inv x) = x) ∧
          ∃ (e1 : M.Carrier × symElems M.toAntiInvMonoid → realFix1 X.sSet)
            (e1Inv : realFix1 X.sSet → M.Carrier × symElems M.toAntiInvMonoid),
            (∀ p, e1Inv (e1 p) = p) ∧ (∀ y, e1 (e1Inv y) = y) ∧
            (∀ (a : M.Carrier) (g : symElems M.toAntiInvMonoid),
              X.sSet.map edgewiseFace0 (e1 (a, g)).val = (e0 g).val ∧
              X.sSet.map edgewiseFace1 (e1 (a, g)).val =
                (e0 (twistedConj M.toAntiInvMonoid a g)).val)) ∧
        (∃ (toSym : Quot (sigmaLoopRel M) → symElems M.toAntiInvMonoid)
           (ofSym : symElems M.toAntiInvMonoid → Quot (sigmaLoopRel M)),
          (∀ q, ofSym (toSym q) = q) ∧ (∀ g, toSym (ofSym g) = g)) := by
  obtain ⟨p1, p2, pu, pm, pt⟩ := nerve_props M.toAntiInvMonoid
  have vfix : ∀ a g, (nerve M.toAntiInvMonoid).sSet.tau ((nerve M.toAntiInvMonoid).segalInv 3 (vv M a g)) = (nerve M.toAntiInvMonoid).segalInv 3 (vv M a g) := by
    intro a g
    apply seg_inj (nerve M.toAntiInvMonoid) 3; intro k
    rw [segalMap_tau, (nerve M.toAntiInvMonoid).segal_right_inv]
    fin_cases k
    · show (nerve M.toAntiInvMonoid).sSet.tau (toF M.toAntiInvMonoid (M.tau a)) = toF M.toAntiInvMonoid a
      rw [← pt, M.tau_invol]
    · show (nerve M.toAntiInvMonoid).sSet.tau (toF M.toAntiInvMonoid g.1) = toF M.toAntiInvMonoid g.1
      rw [← pt, g.2]
    · show (nerve M.toAntiInvMonoid).sSet.tau (toF M.toAntiInvMonoid a) = toF M.toAntiInvMonoid (M.tau a)
      rw [← pt]
  have yfix : ∀ y : realFix1 (nerve M.toAntiInvMonoid).sSet, (nerve M.toAntiInvMonoid).sSet.tau (segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 1) = segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 1 := by
    intro y
    have := segalMap_tau (nerve M.toAntiInvMonoid).sSet 3 y.1 1
    rw [y.2] at this; exact this.symm
  have y2 : ∀ y : realFix1 (nerve M.toAntiInvMonoid).sSet, segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 2 = (nerve M.toAntiInvMonoid).sSet.tau (segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 0) := by
    intro y
    have := segalMap_tau (nerve M.toAntiInvMonoid).sSet 3 y.1 2
    rw [y.2] at this; exact this
  refine ⟨(nerve M.toAntiInvMonoid), ⟨fun g => ⟨toF M.toAntiInvMonoid g.1, by rw [← pt, g.2]⟩, fun x => ⟨invF M.toAntiInvMonoid x.1, fixOf M x.1 x.2⟩,
    fun g => Subtype.ext (p1 _), fun x => Subtype.ext (p2 _),
    fun p => ⟨(nerve M.toAntiInvMonoid).segalInv 3 (vv M p.1 p.2), vfix p.1 p.2⟩,
    fun y => (invF M.toAntiInvMonoid (segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 0), ⟨invF M.toAntiInvMonoid (segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 1), fixOf M _ (yfix y)⟩),
    fun p => ?_, fun y => ?_, fun a g => ⟨?_, ?_⟩⟩, ?_⟩
  · obtain ⟨a, g⟩ := p
    have h0 := congrFun ((nerve M.toAntiInvMonoid).segal_right_inv 3 (vv M a g)) 0
    have h1 := congrFun ((nerve M.toAntiInvMonoid).segal_right_inv 3 (vv M a g)) 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show invF M.toAntiInvMonoid (segalMap (nerve M.toAntiInvMonoid).sSet 3 ((nerve M.toAntiInvMonoid).segalInv 3 (vv M a g)) 0) = a
      rw [h0]; exact p1 a
    · show invF M.toAntiInvMonoid (segalMap (nerve M.toAntiInvMonoid).sSet 3 ((nerve M.toAntiInvMonoid).segalInv 3 (vv M a g)) 1) = g.1
      rw [h1]; exact p1 g.1
  · apply Subtype.ext
    apply seg_inj (nerve M.toAntiInvMonoid) 3; intro k
    rw [(nerve M.toAntiInvMonoid).segal_right_inv]
    fin_cases k
    · show toF M.toAntiInvMonoid (invF M.toAntiInvMonoid (segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 0)) =
        segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 0
      exact p2 _
    · show toF M.toAntiInvMonoid (invF M.toAntiInvMonoid (segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 1)) =
        segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 1
      exact p2 _
    · show toF M.toAntiInvMonoid (M.tau (invF M.toAntiInvMonoid (segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 0))) = segalMap (nerve M.toAntiInvMonoid).sSet 3 y.1 2
      rw [pt, p2, y2]
  · show (nerve M.toAntiInvMonoid).sSet.map edgewiseFace0 ((nerve M.toAntiInvMonoid).segalInv 3 (vv M a g)) = toF M.toAntiInvMonoid g.1
    rw [ef0]
    exact congrFun ((nerve M.toAntiInvMonoid).segal_right_inv 3 (vv M a g)) 1
  · show (nerve M.toAntiInvMonoid).sSet.map edgewiseFace1 ((nerve M.toAntiInvMonoid).segalInv 3 (vv M a g)) =
      toF M.toAntiInvMonoid (M.mul (M.mul a g.1) (M.tau a))
    rw [ef1, T (nerve M.toAntiInvMonoid) 3 0 2 3 (by simp) (by simp), T (nerve M.toAntiInvMonoid) 3 0 1 2 (by simp) (by simp), pm, pm]
    have e : ∀ (k : Fin 3) (a' b' : Fin (3 + 1)) (h : a'.val ≤ b'.val), a'.val = k.val →
        b'.val = k.val + 1 → (nerve M.toAntiInvMonoid).sSet.map (edge 3 a' b' h)
          ((nerve M.toAntiInvMonoid).segalInv 3 (vv M a g)) = vv M a g k := by
      intro k a' b' h ha hb
      rw [show edge 3 a' b' h = spineMap 3 k from
        sm_ext _ _ (by intro j; fin_cases j <;> simp [edge, spineMap, ha, hb])]
      exact congrFun ((nerve M.toAntiInvMonoid).segal_right_inv 3 _) k
    rw [e 0 0 1 _ rfl rfl, e 1 1 2 _ rfl rfl, e 2 2 3 _ rfl rfl]
    rfl
  · -- the homotopy-fiber quotient
    have tm : ∀ x y : M.Carrier, M.tau (x * y) = M.tau y * M.tau x := M.tau_mul
    have t1 : M.tau (1 : M.Carrier) = 1 := M.tau_one
    let f : symElems M.toAntiInvMonoid × M.Carrier → symElems M.toAntiInvMonoid :=
      fun p => twistedConj M.toAntiInvMonoid (M.inv p.2) p.1
    have hf : ∀ p q, sigmaLoopRel M p q → f p = f q := by
      rintro ⟨g, m⟩ ⟨g', m'⟩ ⟨a, h1, h2⟩
      have h1' := congrArg Subtype.val h1
      apply Subtype.ext
      change m⁻¹ * g.1 * M.tau m⁻¹ = m'⁻¹ * g'.1 * M.tau m'⁻¹
      change a * g.1 * M.tau a = g'.1 at h1'
      change a * m = m' at h2
      rw [← h1', ← h2, mul_inv_rev, tm]
      have ht : M.tau a * M.tau a⁻¹ = 1 := by rw [← tm, inv_mul_cancel, t1]
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc (M.tau a), ht, one_mul]
    refine ⟨Quot.lift f hf, fun g => Quot.mk _ (g, M.one), ?_, ?_⟩
    · intro q
      induction q using Quot.ind with
      | mk p =>
        obtain ⟨g, m⟩ := p
        apply Quot.sound
        refine ⟨m, Subtype.ext ?_, ?_⟩
        · change m * (m⁻¹ * g.1 * M.tau m⁻¹) * M.tau m = g.1
          have ht : M.tau m⁻¹ * M.tau m = 1 := by rw [← tm, mul_inv_cancel, t1]
          simp only [mul_assoc, mul_inv_cancel_left]
          rw [ht, mul_one]
        · exact M.mul_one m
    · intro g
      apply Subtype.ext
      change (1 : M.Carrier)⁻¹ * g.1 * M.tau (1 : M.Carrier)⁻¹ = g.1
      rw [inv_one, one_mul, t1, mul_one]

end P1C

def S3 : AntiInvGroup where
  Carrier := Equiv.Perm (Fin 3)
  mul := (· * ·)
  one := 1
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  tau := fun a => a⁻¹
  tau_invol := inv_inv
  tau_one := inv_one
  tau_mul := mul_inv_rev
  inv := fun a => a⁻¹
  mul_left_inv := inv_mul_cancel
  mul_right_inv := mul_inv_cancel

theorem part2B3 : ∃ M : AntiInvGroup,
        (∃ a b : M.Carrier, M.tau (M.mul a b) ≠ M.mul (M.tau a) (M.tau b)) ∧
        (∃ X : SegalRealSpace,
          ∃ (toF : M.Carrier → X.sSet.obj 1) (invF : X.sSet.obj 1 → M.Carrier),
            (∀ a, invF (toF a) = a) ∧ (∀ b, toF (invF b) = b) ∧
            toF M.one = segalUnit X ∧
            (∀ a b, toF (M.mul a b) = segalMul X (toF a) (toF b)) ∧
            (∀ a, toF (M.tau a) = X.sSet.tau (toF a))) :=
  ⟨S3, ⟨(Equiv.swap 0 1 : Equiv.Perm (Fin 3)), (Equiv.swap 1 2 : Equiv.Perm (Fin 3)), by
    show ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)))⁻¹ ≠ (Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ * (Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹
    decide⟩,
    nerve S3.toAntiInvMonoid, toF _, invF _, nerve_props _⟩

end OMA.P_mo_369984

theorem OMA.solution : type_of% @OMA.S_mo_369984.main :=
  ⟨fun X => OMA.P_mo_369984.part1A X,
   fun M => ⟨OMA.P_mo_369984.nerve M, ⟨OMA.P_mo_369984.toF M, OMA.P_mo_369984.invF M,
      OMA.P_mo_369984.nerve_props M⟩,
     fun Y ⟨toG, invG, h1, h2, h3, h4, h5⟩ => OMA.P_mo_369984.uniq _ Y toG invG h1 h2 h3 h4 h5⟩,
   fun M => OMA.P_mo_369984.part1C M,
   fun _ _ hd X => OMA.P_mo_369984.part2A X hd,
   ⟨OMA.P_mo_369984.part2B10, OMA.P_mo_369984.part2B01, OMA.P_mo_369984.part2B3⟩,
   fun _ => ⟨fun F => OMA.P_mo_369984.part3A F, fun M => OMA.P_mo_369984.part3B M⟩⟩
