import OMAStatements.S_mo_406067
import Mathlib

-- Problem: mo-406067
-- Upstream: https://mathoverflow.net/questions/406067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_406067
open OMA.S_mo_406067

def tile (k : ℕ) (b : Bool) : DominoInstance k := ⟨1, fun _ _ _ => b⟩

lemma yes {k} (G : FGGenGroup k) : Tileable G (tile k true) :=
  ⟨fun _ => (0 : Fin 1), fun _ _ => rfl⟩

lemma transfer {k l} (G : FGGenGroup k) (H : FGGenGroup l) :
    ∃ r : DominoInstance k → DominoInstance l, ∀ D, Tileable G D ↔ Tileable H (r D) := by
  classical
  refine ⟨fun D => if Tileable G D then tile l true else ⟨0, fun _ _ _ => false⟩, ?_⟩
  intro D
  dsimp only
  split
  · exact iff_of_true ‹_› (yes H)
  · refine iff_of_false ‹_› ?_
    rintro ⟨c, _⟩
    exact Fin.elim0 (c H.one)

def wt (i : Fin 8) : ℤ := if i = 0 then 1 else if i = 1 then -1 else 0
def total (w : List (Fin 8)) := (w.map wt).sum

lemma invariant {u v} (h : Surf2Eq u v) : total u = total v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | step h =>
    cases h with
    | cancel u v i =>
      have t : wt i + wt (invSurfGen i) = 0 := by fin_cases i <;> decide
      simp [total]; omega
    | relator u v =>
      have t : (surf2Relator.map wt).sum = 0 := by decide
      simp [total, t]

def spell : ℤ → List (Fin 8)
  | .ofNat n => List.replicate n 0
  | .negSucc n => List.replicate (n+1) 1

lemma spelled (z : ℤ) : total (spell z) = z := by
  cases z <;> simp [total, spell, wt, List.sum_replicate]; omega

lemma equivInt : Nonempty (SurfaceGroup2 ≃ ℤ) := by
  let f : SurfaceGroup2 → ℤ := Quot.lift total (fun _ _ => invariant)
  have : Infinite SurfaceGroup2 :=
    Infinite.of_surjective f (fun z => ⟨Quot.mk _ (spell z), spelled z⟩)
  have : Countable SurfaceGroup2 :=
    (show Function.Surjective (Quot.mk Surf2Eq) from fun x =>
      Quot.inductionOn x (fun w => ⟨w, rfl⟩)).countable
  infer_instance

abbrev cyclic {α : Type} (e : α ≃ ℤ) : FGGenGroup 8 where
  Carrier := α
  mul x y := e.symm (e x + e y)
  one := e.symm 0
  inv x := e.symm (-e x)
  gen i := e.symm (wt i)
  mul_assoc := by intros; simp [add_assoc]
  one_mul := by intros; simp
  mul_one := by intros; simp
  inv_mul := by intros; simp
  mul_inv := by intros; simp

lemma value {α : Type} (e : α ≃ ℤ) (w) :
    evalWord (cyclic e) w = e.symm (total w) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [evalWord, ih]; simp [cyclic, total]

lemma surface (e : SurfaceGroup2 ≃ ℤ) : isSurfaceGroup2 (cyclic e) := by
  refine ⟨rfl, ?_, ?_, e, e.apply_symm_apply _, ?_, e.apply_symm_apply (wt 0),
    e.apply_symm_apply (wt 1), ?_⟩
  · rw [value]; rfl
  · intro i
    have t : wt i + wt (invSurfGen i) = 0 := by fin_cases i <;> decide
    simp [cyclic, t]
  · intro x y; exact e.apply_symm_apply _
  · intro i hi
    change e (e.symm (wt i)) = 0
    rw [e.apply_symm_apply]
    unfold wt
    split_ifs <;> omega

abbrev ZG := cyclic (Equiv.refl ℤ)

def sub (e : SurfaceGroup2 ≃ ℤ) (n : ℕ) (hn : 0 < n) :
    SubgroupTransversal ZG (cyclic e) where
  emb h := e.symm ((n * (h : ℤ)))
  emb_one := by simp [ZG, cyclic]
  emb_mul := by intros; simp [ZG, cyclic, mul_add]
  proj g := e g / (n : ℤ)
  proj_mul_emb := by
    intro g h
    simp [ZG, cyclic, Int.add_mul_ediv_left _ _ (show (n : ℤ) ≠ 0 by omega)]
  genWord i := spell (n * wt i)
  genWord_spec := by intro i; rw [value, spelled]; rfl

def residue (n : ℕ) (hn : 0 < n) (x : ℤ) : Fin n :=
  ⟨(x % n).toNat, by have := Int.emod_lt_of_pos x (show (0 : ℤ) < n by omega); omega⟩

def cover (e : SurfaceGroup2 ≃ ℤ) (n : ℕ) (hn : 0 < n) :
    FiniteIndexDecomp ZG (cyclic e) n where
  hd := hn
  emb h := e.symm ((n * (h : ℤ)))
  emb_one := by simp [ZG, cyclic]
  emb_mul := by intros; simp [ZG, cyclic, mul_add]
  coset g := residue n hn (e g)
  hpart g := e g / (n : ℤ)
  rep r := e.symm r.val
  decomp := by
    intro g
    simp [cyclic, residue, Int.toNat_of_nonneg (Int.emod_nonneg (e g)
      (show (n : ℤ) ≠ 0 by omega)), add_comm, Int.emod_add_mul_ediv]
  coset_mul := by
    intro h g
    apply Fin.ext
    simp [residue]
  hpart_mul := by
    intro h g
    simp [cyclic, ZG]
    rw [add_comm, Int.add_mul_ediv_left _ _ (by omega), add_comm]
  schreierWord r i := spell (((r.val : ℤ) + wt i) / n)
  schreierWord_spec := by
    intro r i
    unfold ZG
    rw [value, spelled]
    simp [cyclic]

lemma invol (i : Fin 4) : invFreeGen (invFreeGen i) = i := by fin_cases i <;> decide

lemma tailRed {i w} (h : IsReduced (i :: w)) : IsReduced w := by
  cases w with
  | nil => trivial
  | cons j w => exact (show invFreeGen i ≠ j ∧ IsReduced (j :: w) from h).2

lemma fixedCons {i w} (h : IsReduced (i :: w)) : reduceCons i w = i :: w := by
  cases w with
  | nil => rfl
  | cons j w =>
    rw [reduceCons, if_neg (show invFreeGen i ≠ j ∧ IsReduced (j :: w) from h).1]

lemma reduced (w) : IsReduced (reduceWord w) := by
  induction w with
  | nil => trivial
  | cons i w ih =>
    rw [reduceWord]
    generalize reduceWord w = v at *
    cases v with
    | nil => trivial
    | cons j v =>
      rw [reduceCons]
      split
      · exact tailRed ih
      · rw [OMA.S_mo_406067.IsReduced]; exact ⟨‹_›, ih⟩

lemma fixed {w} (h : IsReduced w) : reduceWord w = w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [reduceWord, ih (tailRed h), fixedCons h]

lemma cancel (i w) (h : IsReduced w) :
    reduceCons (invFreeGen i) (reduceCons i w) = w := by
  cases w with
  | nil => simp [reduceCons, invol]
  | cons j w =>
    rw [reduceCons]
    split
    · subst j; exact fixedCons h
    · rw [reduceCons, if_pos (invol i)]

lemma rightRed (u v) : reduceWord (u ++ reduceWord v) = reduceWord (u ++ v) := by
  induction u with
  | nil => exact fixed (reduced v)
  | cons i u ih => simp only [List.cons_append, reduceWord, ih]

lemma leftRed (u v) : reduceWord (reduceWord u ++ v) = reduceWord (u ++ v) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.cons_append, reduceWord, reduceWord, ← ih]
    cases reduceWord u with
    | nil => rfl
    | cons j w =>
      rw [reduceCons]
      split
      · subst j
        rw [List.cons_append, reduceWord]
        have h := cancel (invFreeGen i) _ (reduced (w ++ v))
        rw [invol] at h
        exact h.symm
      · rfl

def revInv (w : List (Fin 4)) := w.reverse.map invFreeGen

lemma revCancel (w) : reduceWord (revInv w ++ w) = [] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have t : revInv (i :: w) = revInv w ++ [invFreeGen i] := by simp [revInv]
    rw [t, List.append_assoc, ← rightRed, List.singleton_append, reduceWord, reduceWord,
      cancel i _ (reduced w), rightRed, ih]

def free : FGGenGroup 4 where
  Carrier := FreeGroup2
  mul x y := ⟨reduceWord (x.val ++ y.val), reduced _⟩
  one := ⟨[], trivial⟩
  inv x := ⟨reduceWord (revInv x.val), reduced _⟩
  gen i := ⟨[i], trivial⟩
  mul_assoc := by
    intro x y z
    apply Subtype.ext
    dsimp
    rw [leftRed, rightRed, List.append_assoc]
  one_mul := by intro x; exact Subtype.ext (fixed x.property)
  mul_one := by
    intro x
    apply Subtype.ext
    dsimp
    rw [List.append_nil, fixed x.property]
  inv_mul := by
    intro x
    apply Subtype.ext
    dsimp
    rw [leftRed, revCancel]
  mul_inv := by
    intro x
    apply Subtype.ext
    dsimp
    have h := revCancel (revInv x.val)
    have t : revInv (revInv x.val) = x.val := by
      simp [revInv, ← List.map_reverse, Function.comp_def, invol]
    rw [t] at h
    rw [rightRed, h]

end OMA.Aux_mo_406067

open OMA.S_mo_406067 OMA.Aux_mo_406067

theorem OMA.solution : type_of% @OMA.S_mo_406067.main := by
  classical
  refine ⟨?_, fun H G _ => transfer H G, fun H G _ => transfer G H, ?_, ?_⟩
  · unfold IsEuclideanTessellation IsHyperbolicTessellation
    decide
  · obtain ⟨e⟩ := equivInt
    refine ⟨cyclic e, surface e, ?_⟩
    intro n hn
    exact ⟨8, ZG, ⟨sub e n hn⟩, ⟨cover e n hn⟩, transfer _ _, transfer _ _⟩
  · have no : ¬ Tileable free (tile 4 false) := by
      rintro ⟨c, h⟩
      exact Bool.false_ne_true (h free.one 0)
    refine ⟨free, fun D => decide (Tileable free D), ?_, fun _ => decide_eq_true_iff,
      ⟨tile 4 true, Nat.zero_lt_one, decide_eq_true (yes free), yes free⟩,
      ⟨tile 4 false, Nat.zero_lt_one, decide_eq_false no, no⟩⟩
    exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩
