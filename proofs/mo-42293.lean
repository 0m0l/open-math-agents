import OMAStatements.S_mo_42293
import Mathlib

namespace OMA_H_S
open OMA.S_mo_42293

def edges (s : Fin 6 → Bool) : List (Fin 12 × Fin 12) :=
  (List.finRange 6).flatMap fun i =>
    let p := if s i then (borrCross i).bSmooth else (borrCross i).aSmooth
    [p.1, p.2]

def get (l : List (Fin 12)) (x : Fin 12) : Fin 12 := l.getD x.val x

def upd (l : List (Fin 12)) (e : Fin 12 × Fin 12) : List (Fin 12) :=
  let m := min (get l e.1) (get l e.2)
  (l.set e.1.val m).set e.2.val m

def rep (s : Fin 6 → Bool) : List (Fin 12) :=
  (edges s ++ edges s ++ edges s ++ edges s).foldl upd (List.finRange 12)

def N (s : Fin 6 → Bool) : ℕ := (Finset.univ.image (get (rep s))).card

lemma adj_of (s : Fin 6 → Bool) (e) (he : e ∈ edges s) : smoothAdj s e.1 e.2 ∧ smoothAdj s e.2 e.1 := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨i, hi⟩ := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  constructor <;> refine ⟨i, ?_⟩ <;> rcases hi with rfl | rfl <;> simp

lemma get_set (l : List (Fin 12)) (i : ℕ) (m x : Fin 12) :
    get (l.set i m) x = get l x ∨ (i = x.val ∧ get (l.set i m) x = m) := by
  unfold get
  by_cases h : i = x.val
  · subst h
    by_cases h2 : x.val < l.length
    · right; simp [List.getD_eq_getElem?_getD, h2]
    · left; rw [List.set_eq_of_length_le (by omega)]
  · left; simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

lemma reach (s : Fin 6 → Bool) (L : List (Fin 12 × Fin 12)) (hL : ∀ e ∈ L, e ∈ edges s) (l : List (Fin 12))
    (h : ∀ x, Relation.ReflTransGen (smoothAdj s) x (get l x)) :
    ∀ x, Relation.ReflTransGen (smoothAdj s) x (get (L.foldl upd l) x) := by
  induction L generalizing l with
  | nil => exact h
  | cons e L ih =>
    apply ih (fun e he => hL e (List.mem_cons_of_mem _ he))
    intro x
    have he := adj_of s e (hL e List.mem_cons_self)
    have hm : ∀ y : Fin 12, (y = e.1 ∨ y = e.2) →
        Relation.ReflTransGen (smoothAdj s) y (min (get l e.1) (get l e.2)) := by
      intro y hy
      rcases min_choice (get l e.1) (get l e.2) with c | c <;> rw [c] <;> rcases hy with rfl | rfl
      · exact h _
      · exact Relation.ReflTransGen.head he.2 (h _)
      · exact Relation.ReflTransGen.head he.1 (h _)
      · exact h _
    unfold upd
    simp only []
    rcases get_set (l.set e.1.val (min (get l e.1) (get l e.2))) e.2.val (min (get l e.1) (get l e.2)) x with c | ⟨c1, c⟩
    · rw [c]
      rcases get_set l e.1.val (min (get l e.1) (get l e.2)) x with d | ⟨d1, d⟩
      · rw [d]; exact h x
      · rw [d]; exact hm x (Or.inl (Fin.ext d1.symm))
    · rw [c]; exact hm x (Or.inr (Fin.ext c1.symm))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma closed : ∀ s : Fin 6 → Bool, ∀ e ∈ edges s, get (rep s) e.1 = get (rep s) e.2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma loopsGen (s : Fin 6 → Bool) (f : Fin 12 → Fin 12) (hr : ∀ x, Relation.ReflTransGen (smoothAdj s) x (f x))
    (closed : ∀ e ∈ edges s, f e.1 = f e.2) : stateLoops s = (Finset.univ.image f).card := by
  have hsym : Symmetric (smoothAdj s) := by
    rintro a b ⟨i, hi⟩; exact ⟨i, by tauto⟩
  have back : ∀ x y, Relation.ReflTransGen (smoothAdj s) x y → Relation.ReflTransGen (smoothAdj s) y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsym hbc) ih
  have hc : ∀ x y, Relation.ReflTransGen (smoothAdj s) x y → f x = f y := by
    intro x y h
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨i, hi⟩ := hbc
      have m1 : (if s i then (borrCross i).bSmooth else (borrCross i).aSmooth).1 ∈ edges s := by
        simp only [edges, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨i, by simp⟩
      have m2 : (if s i then (borrCross i).bSmooth else (borrCross i).aSmooth).2 ∈ edges s := by
        simp only [edges, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨i, by simp⟩
      have c1 := closed _ m1
      have c2 := closed _ m2
      simp only [] at hi
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact c1
      · exact c1.symm
      · exact c2
      · exact c2.symm
  unfold stateLoops
  simp only []
  letI : DecidableRel (Relation.ReflTransGen (smoothAdj s)) := Classical.decRel _
  refine Finset.card_bij (fun q _ => Quotient.liftOn q (f) (fun a b h => hc a b h)) ?_ ?_ ?_
  · intro q _
    induction q using Quotient.inductionOn with
    | h a => exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  · intro p _ q _
    induction p using Quotient.inductionOn with
    | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
        intro h
        change f a = f b at h
        apply Quotient.sound
        change Relation.ReflTransGen (smoothAdj s) a b
        exact (hr a).trans (h ▸ back _ _ (hr b))
  · intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨Quotient.mk _ a, Finset.mem_univ _, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma loops (s : Fin 6 → Bool) : stateLoops s = N s := by
  refine loopsGen s (get (rep s)) ?_ (closed s)
  apply reach s
  · intro e he
    simpa only [rep, List.mem_append, or_self] using he
  · intro x
    have : get (List.finRange 12) x = x := by
      revert x; decide
    rw [this]

def key (s : Fin 6 → Bool) : ℤ × ℕ :=
  (((Finset.univ.filter (fun i : Fin 6 => s i = false)).card : ℤ) - (6 - ((Finset.univ.filter (fun i : Fin 6 => s i = false)).card : ℤ)), N s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma table : (Finset.univ : Finset (Fin 6 → Bool)).val.map key = Multiset.replicate 1 ((-6 : ℤ), (4 : ℕ)) + Multiset.replicate 6 ((-4 : ℤ), (3 : ℕ)) + Multiset.replicate 15 ((-2 : ℤ), (2 : ℕ)) + Multiset.replicate 16 ((0 : ℤ), (1 : ℕ)) + Multiset.replicate 4 ((0 : ℤ), (3 : ℕ)) + Multiset.replicate 15 ((2 : ℤ), (2 : ℕ)) + Multiset.replicate 6 ((4 : ℤ), (3 : ℕ)) + Multiset.replicate 1 ((6 : ℤ), (4 : ℕ)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma bracket : borrRawBracket = borrJones := by
  let g : ℤ × ℕ → LaurentPolynomial ℤ := fun k =>
    LaurentPolynomial.T k.1 * (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) ^ (k.2 - 1)
  have : borrRawBracket = (((Finset.univ : Finset (Fin 6 → Bool)).val.map key).map g).sum := by
    rw [Multiset.map_map]
    unfold borrRawBracket
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [g, key, Function.comp, loops]
  rw [this, table]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, g]
  unfold borrJones
  simp only [Nat.reduceSub, pow_succ, pow_zero, one_mul, mul_one, mul_add, add_mul, mul_neg, neg_mul, neg_add_rev, neg_neg, sub_eq_add_neg, ← mul_assoc, ← LaurentPolynomial.T_add, Int.reduceAdd, Int.reduceNeg, LaurentPolynomial.T_zero, smul_add, smul_neg, show (3 : LaurentPolynomial ℤ) = ((3 : ℕ) : LaurentPolynomial ℤ) from rfl, show (2 : LaurentPolynomial ℤ) = ((2 : ℕ) : LaurentPolynomial ℤ) from rfl, show (4 : LaurentPolynomial ℤ) = (4 : ℕ) • 1 from by simp, ← nsmul_eq_mul]
  abel

lemma nodiv : ¬ ∃ q : LaurentPolynomial ℤ, borrJones = (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) * q := by
  rintro ⟨q, hq⟩
  let u : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 17)) u) hq
  unfold borrJones at h
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, LaurentPolynomial.eval₂_T] at h
  have d : -((u ^ (2:ℤ) : (ZMod 17)ˣ) : ZMod 17) - ((u ^ (-2:ℤ) : (ZMod 17)ˣ) : ZMod 17) = 0 := by decide
  rw [d, zero_mul] at h
  revert h
  decide

end OMA_H_S

open OMA.S_mo_42293 in
theorem OMA.solution : type_of% @OMA.S_mo_42293.main := by
  refine ⟨by decide, by decide, by decide, ?_, OMA_H_S.bracket, ?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    simp only [map_mul, map_inv]
    rw [mul_comm (Abelianization.of _) (Abelianization.of (FreeGroup.of 1))]
    group
  · rintro ⟨q, hq⟩
    apply OMA_H_S.nodiv
    refine ⟨(-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) * q, ?_⟩
    rw [hq]; unfold unlink3Jones; ring
  · rw [OMA_H_S.bracket]; exact OMA_H_S.nodiv
