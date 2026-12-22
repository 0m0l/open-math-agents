import OMAStatements.S_mo_366463
import Mathlib

-- Problem: mo-366463
-- Upstream: https://mathoverflow.net/questions/366463
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_366463
open OMA.S_mo_366463

local instance (A : AbGroup) : AddCommGroup A.Carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel x := (A.add_comm _ _).trans (A.add_neg x)
  nsmul := @nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩)

def hom {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  ⟨⟨f.toFun, f.map_zero⟩, f.map_add⟩

def freeHom {n : ℕ} {B : AbGroup} (f : AbHom (freeAbGroup n) B) :
    (Fin n → ℤ) →+ B.Carrier :=
  ⟨⟨f.toFun, f.map_zero⟩, f.map_add⟩

lemma step {A B C D E F : AbGroup} (H : CellAttachHexagon A B C D E F)
    (b : IsTrivial B) (f : IsTrivial F)
    {n : ℕ} (u : AbHom (freeAbGroup n) A) (hu : IsGroupIso u)
    (v : AbHom (freeAbGroup 1) E) (hv : IsGroupIso v) :
    IsTrivial D ∧ ∃ w : AbHom (freeAbGroup (n+1)) C, IsGroupIso w := by
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := H.exact_K1Y.2 y (b _)
    rw [f x, H.q1.map_zero]
  let j := hom H.j0
  let q := hom H.q0
  let U := freeHom u
  let V := freeHom v
  have js : Function.Surjective j := fun x => H.exact_K0X.2 x (f _)
  have qi : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).2
    intro x hx
    obtain ⟨z, rfl⟩ := H.exact_K0S.2 x hx
    rw [b z, H.δ1.map_zero]
    rfl
  obtain ⟨s, hs⟩ := Module.projective_lifting_property j.toIntLinearMap U.toIntLinearMap js
  have split (x) : j (s x) = U x := DFunLike.congr_fun hs x
  have jq (x) : j (q x) = 0 := H.exact_K0Y.1 x
  let W : (Fin (n+1) → ℤ) →+ C.Carrier :=
    { toFun := fun x => q (V (fun _ => x 0)) + s (fun i => x i.succ)
      map_zero' := by
        change q (V 0) + s 0 = 0
        simp
      map_add' := by
        intro x y
        change q (V ((fun _ => x 0) + (fun _ => y 0))) +
          s ((fun i => x i.succ) + (fun i => y i.succ)) = _
        rw [map_add, map_add, map_add]
        abel }
  have jw (x) : j (W x) = U (fun i => x i.succ) := by
    change j (q _ + s _) = _
    rw [map_add, jq, zero_add, split]
  refine ⟨⟨W, W.map_zero, W.map_add⟩, ?_, ?_⟩
  · intro x y h
    change W x = W y at h
    have t : (fun i : Fin n => x i.succ) = fun i => y i.succ :=
      hu.1 _ _ ((jw x).symm.trans ((congrArg j h).trans (jw y)))
    change q (V (fun _ => x 0)) + s (fun i => x i.succ) =
      q (V (fun _ => y 0)) + s (fun i => y i.succ) at h
    rw [t] at h
    have e := hv.1 _ _ (qi (add_right_cancel h))
    funext i
    exact Fin.cases (congrFun e 0) (fun k => congrFun t k) i
  · intro y
    obtain ⟨x, hx⟩ := hu.2 (j y)
    change (Fin n → ℤ) at x
    have h : j (y - s x) = 0 := by rw [map_sub, split, show U x = j y from hx, sub_self]
    obtain ⟨z, hz⟩ := H.exact_K0Y.2 _ h
    obtain ⟨a, ha⟩ := hv.2 z
    change (Fin 1 → ℤ) at a
    refine ⟨Fin.cons (α := fun _ => ℤ) (a 0) x, ?_⟩
    change q (V (fun _ => Fin.cons (α := fun _ => ℤ) (a 0) x 0)) +
      s (fun i => Fin.cons (α := fun _ => ℤ) (a 0) x i.succ) = y
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [show (fun _ : Fin 1 => a 0) = a by funext i; fin_cases i; rfl,
      show V a = z from ha, show q z = y - s x from hz, sub_add_cancel]

lemma evenCells (K : ComplexKTheory) (dims : List Nat) (X : K.Space)
    (he : ∀ d ∈ dims, ∃ k : Nat, d = 2 * k)
    (h : HasCellFiltration K dims X) :
    IsTrivial (K.K1 X) ∧
    ∃ φ : AbHom (freeAbGroup (dims.length + 1)) (K.K0 X), IsGroupIso φ := by
  induction h with
  | base => exact ⟨K.K1_pt, K.K0_pt⟩
  | @attach ds X Y d _ att ih =>
    obtain ⟨k, rfl⟩ := he d (by simp)
    obtain ⟨b, u, hu⟩ := ih (fun i hi => he i (List.mem_cons_of_mem _ hi))
    obtain ⟨H⟩ := K.attach_hexagon att
    obtain ⟨g, hg⟩ := K.bott1 k
    obtain ⟨v, hv⟩ := K.K0_pt
    obtain ⟨w, hw⟩ := K.bott0 k
    refine step H b ?_ u hu
      ⟨fun x => w.toFun (v.toFun x), by rw [v.map_zero, w.map_zero],
        fun x y => by rw [v.map_add, w.map_add]⟩ ?_
    · intro x
      obtain ⟨y, rfl⟩ := hg.2 x
      rw [K.K1_pt y, g.map_zero]
    · refine ⟨fun x y e => hv.1 x y (hw.1 _ _ e), fun z => ?_⟩
      obtain ⟨y, rfl⟩ := hw.2 z
      obtain ⟨x, rfl⟩ := hv.2 y
      exact ⟨x, rfl⟩

def perms (n : ℕ) : Perm n ≃ Equiv.Perm (Fin n) where
  toFun p := ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩
  invFun p := ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance (n : ℕ) : Fintype (Perm n) := Fintype.ofEquiv _ (perms n).symm

lemma count (n : ℕ) : Fintype.card (Perm n) = fact n := by
  rw [Fintype.card_congr (perms n), Fintype.card_perm, Fintype.card_fin]
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, fact, ih]

lemma size {n : ℕ} {ws : List (Perm n)} (h : IsBruhatCellList n ws) :
    ws.length = fact n := by
  classical
  have e : ws.toFinset = Finset.univ := by ext w; simp [h.2.2 w]
  rw [← List.toFinset_card_of_nodup h.2.1, e, Finset.card_univ, count]

lemma enum (n : ℕ) : ∃ ws : List (Perm n), IsBruhatCellList n ws ∧
    (n = 2 → ws.map bruhatCellRealDim = [0, 2]) := by
  classical
  by_cases hn : n = 2
  · subst n
    let p := (perms 2).symm (Equiv.swap 0 1)
    let ws := [permId 2, p]
    have ne : permId 2 ≠ p := by
      intro h
      have e := congrArg (fun w : Perm 2 => w.toFun 0) h
      change (0 : Fin 2) = Equiv.swap 0 1 0 at e
      simp at e
    have nd : ws.Nodup := by simp [ws, ne]
    have all : ws.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [List.toFinset_card_of_nodup nd, Finset.card_univ, count]
      exact le_rfl
    refine ⟨ws, ⟨rfl, nd, fun w => List.mem_toFinset.mp ?_⟩, fun _ => ?_⟩
    · rw [all]; exact Finset.mem_univ _
    · rfl
  · refine ⟨permId n :: (Finset.univ.erase (permId n)).toList,
      ⟨rfl, ?_, ?_⟩, fun e => (hn e).elim⟩
    · simp [Finset.nodup_toList]
    · intro w
      by_cases hw : w = permId n <;> simp [hw]

def ident (A : AbGroup) : AbHom A A := ⟨id, rfl, fun _ _ => rfl⟩
def nullMap (A B : AbGroup) : AbHom A B :=
  ⟨fun _ => B.zero, rfl, fun _ _ => (B.zero_add _).symm⟩

lemma identIso (A : AbGroup) : ∃ f : AbHom A A, IsGroupIso f :=
  ⟨ident A, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩

lemma beforeId (A B : AbGroup) : IsExactAt (nullMap A B) (ident B) :=
  ⟨fun _ => rfl, fun _ h => ⟨A.zero, h.symm⟩⟩

lemma afterId (A B : AbGroup) : IsExactAt (ident A) (nullMap A B) :=
  ⟨fun _ => rfl, fun x _ => ⟨x, rfl⟩⟩

lemma emptyGroup : IsTrivial (freeAbGroup 0) :=
  fun _ => funext fun i => Fin.elim0 i

lemma middle (A B : AbGroup) :
    IsExactAt (nullMap A (freeAbGroup 0)) (nullMap (freeAbGroup 0) B) :=
  ⟨fun _ => rfl, fun x _ => ⟨A.zero, (emptyGroup x).symm⟩⟩

def model : ComplexKTheory where
  Space := Bool
  pt := false
  K0 _ := freeAbGroup 1
  K1 x := freeAbGroup (if x then 1 else 0)
  K0_sphere d := freeAbGroup (if d = 1 then 0 else 1)
  K1_sphere d := freeAbGroup (if d = 1 then 1 else 0)
  K0_pt := identIso _
  K1_pt := emptyGroup
  bott0 k := by
    rw [if_neg (show 2 * k ≠ 1 by omega)]
    exact identIso _
  bott1 k := by
    rw [if_neg (show 2 * k ≠ 1 by omega)]
    exact identIso _
  AttachCell x y d := x = false ∧ y = true ∧ d = 1
  attach_hexagon := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨⟨nullMap _ _, ident _, nullMap _ _, ident _, nullMap _ _, nullMap _ _,
      beforeId _ _, afterId _ _, beforeId _ _, afterId _ _, middle _ _, middle _ _⟩⟩

end OMA.Aux_mo_366463

open OMA.S_mo_366463 OMA.Aux_mo_366463

theorem OMA.solution : type_of% @OMA.S_mo_366463.main := by
  refine ⟨evenCells, ?_, ?_, ?_⟩
  · intro n _
    obtain ⟨ws, h, h2⟩ := enum n
    exact ⟨ws, h, size h, fun w _ => ⟨bruhatLength w, rfl⟩, h2⟩
  · rintro K n X _ ⟨ws, hw, hf⟩
    have e : (ws.tail.map bruhatCellRealDim).length + 1 = fact n := by
      rw [← size hw, List.length_map]
      cases ws with
      | nil => exact absurd hw.1 (by simp)
      | cons => rfl
    rw [← e]
    apply evenCells K _ X _ hf
    intro d hd
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hd
    exact ⟨bruhatLength w, rfl⟩
  · refine ⟨model, true, .attach .base ⟨rfl, rfl, rfl⟩, ?_⟩
    change ¬ IsTrivial (freeAbGroup 1)
    intro h
    have e : (1 : ℤ) = 0 := congrFun (h (fun _ => 1)) 0
    exact one_ne_zero e
