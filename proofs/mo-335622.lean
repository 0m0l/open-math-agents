import OMAStatements.S_mo_335622
import Mathlib

open Finset

namespace W20q

open OMA.S_mo_335622

theorem p1 {n : ℕ} (a r : Fin n → Fin n → ℕ) (J : Finset (Fin n)) (d : Fin n → ℤ)
    (hd : ∀ i : Fin n, i ∉ J → d i = 0) :
    titsForm (restrictArrows a J) (restrictArrows r J) d = titsForm a r d := by
  have key : ∀ b : Fin n → Fin n → ℕ,
      ∑ i : Fin n, ∑ j : Fin n, ((restrictArrows b J i j : ℕ) : ℤ) * d i * d j
        = ∑ i : Fin n, ∑ j : Fin n, ((b i j : ℕ) : ℤ) * d i * d j := by
    intro b
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold restrictArrows
    by_cases hi : i ∈ J
    · by_cases hj : j ∈ J
      · simp [hi, hj]
      · simp [hi, hj, hd j hj]
    · simp [hi, hd i hi]
  unfold titsForm
  rw [key a, key r]

theorem sum2 {n : ℕ} (i j : Fin n) (hij : i ≠ j) (f : Fin n → Fin n → ℤ) :
    ∑ l : Fin n, ∑ m : Fin n, f l m * ((if l = i ∨ l = j then 1 else 0 : ℕ) : ℤ)
        * ((if m = i ∨ m = j then 1 else 0 : ℕ) : ℤ)
      = f i i + f i j + f j i + f j j := by
  rw [Fintype.sum_eq_add i j hij]
  · rw [Fintype.sum_eq_add i j hij, Fintype.sum_eq_add i j hij]
    · simp [hij, hij.symm]
      ring
    · intro m hm
      simp [hm.1, hm.2]
    · intro m hm
      simp [hm.1, hm.2]
  · intro l hl
    apply Finset.sum_eq_zero
    intro m _
    simp [hl.1, hl.2]

theorem sum1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∑ l : Fin n, ((if l = i ∨ l = j then 1 else 0 : ℕ) : ℤ) ^ 2 = 2 := by
  rw [Fintype.sum_eq_add i j hij]
  · simp [hij, hij.symm]
  · intro l hl
    simp [hl.1, hl.2]

theorem p2 {n : ℕ} (a r : Fin n → Fin n → ℕ) (i j : Fin n) :
    i ≠ j → a i i = 0 → a j j = 0 → a j i = 0 → 2 ≤ a i j → r i i = 0 → r j j = 0 →
      r i j = 0 → r j i = 0 → ¬ IsWeaklyPositive a r := by
  intro hij haii hajj haji haij hrii hrjj hrij hrji hW
  have hpos := hW (fun l => if l = i ∨ l = j then 1 else 0) ⟨i, by simp⟩
  unfold titsForm at hpos
  rw [sum1 i j hij, sum2 i j hij (fun l m => ((a l m : ℕ) : ℤ)),
    sum2 i j hij (fun l m => ((r l m : ℕ) : ℤ))] at hpos
  simp only [haii, hajj, haji, hrii, hrjj, hrij, hrji, Nat.cast_zero] at hpos
  have : (2 : ℤ) ≤ (a i j : ℤ) := by exact_mod_cast haij
  linarith

theorem p3a (k : Type) [Field k] (c01 c02 c41 c42 c13 c23 : k) :
    IsEx5Deriv k c01 c02 c41 c42 c13 c23 → IsEx5Inner k c01 c02 c41 c42 c13 c23 := by
  rintro ⟨h1, h2⟩
  refine ⟨-c01, 0, c02 - c01, c13, -c41, by ring, by ring, by ring, ?_, by ring, ?_⟩
  · linear_combination h1 - h2
  · linear_combination -h1

theorem ex5_from3 (x y : Fin 5) (h : Reachable ex5Arrows x y) : x = 3 → y = 3 := by
  have h3 : ∀ c : Fin 5, ex5Arrows 3 c = 0 := by
    intro c
    fin_cases c <;> simp [ex5Arrows]
  unfold Reachable at h
  induction h with
  | refl => exact id
  | tail _ hbc ih =>
    intro hx
    have hb := ih hx
    subst hb
    unfold HasEdge at hbc
    rw [h3] at hbc
    exact absurd hbc (lt_irrefl 0)

theorem p3conv : IsConvex ex5Arrows ({0, 1, 2, 4} : Finset (Fin 5)) := by
  intro i hi k hk j hij hjk
  by_contra hj
  have hj3 : j = 3 := by
    fin_cases j <;> simp_all
  have hk3 := ex5_from3 j k hjk hj3
  subst hk3
  simp at hk

theorem p3sub (k : Type) [Field k] : ¬ IsEx5SubInner k (1 : k) 0 0 0 := by
  rintro ⟨z0, z1, z2, z4, h1, h2, h3, h4⟩
  have : (1 : k) = 0 := by linear_combination h1 - h2 - h3 + h4
  exact one_ne_zero this

theorem ex5Q (x : Fin 5 → ℤ) : titsForm ex5Arrows ex5Rels x =
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2
      - (x 0 * x 1 + x 0 * x 2 + x 4 * x 1 + x 4 * x 2 + x 1 * x 3 + x 2 * x 3)
      + (x 0 * x 3 + x 4 * x 3) := by
  simp [titsForm, Fin.sum_univ_five, ex5Arrows, ex5Rels]
  ring

theorem p3nwp : ¬ IsWeaklyPositive ex5Arrows ex5Rels := by
  intro hW
  have h := hW (fun l => if l = 3 then 0 else 1) ⟨0, by simp⟩
  rw [ex5Q] at h
  simp at h

theorem sq4Q (x : Fin 4 → ℤ) : titsForm sq4Arrows sq4Rels x =
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
      - x 0 * x 1 - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 + x 0 * x 3 := by
  simp [titsForm, Fin.sum_univ_four, sq4Arrows, sq4Rels]
  ring

theorem p4tri : IsTriangular sq4Arrows := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sq4Arrows]

theorem p4inner (k : Type) [Field k] (c01 c02 c13 c23 : k) :
    IsSq4Deriv k c01 c02 c13 c23 → IsSq4Inner k c01 c02 c13 c23 := by
  intro h
  unfold IsSq4Deriv at h
  refine ⟨0, c01, c02, c01 + c13, by ring, by ring, by ring, ?_⟩
  linear_combination -h

theorem p4wp : IsWeaklyPositive sq4Arrows sq4Rels := by
  rintro d ⟨i, hi⟩
  rw [sq4Q]
  have h0 : (0 : ℤ) ≤ (d 0 : ℤ) := Nat.cast_nonneg _
  have h1 : (0 : ℤ) ≤ (d 1 : ℤ) := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ (d 2 : ℤ) := Nat.cast_nonneg _
  have h3 : (0 : ℤ) ≤ (d 3 : ℤ) := Nat.cast_nonneg _
  have hi' : (0 : ℤ) < (d i : ℤ) := by exact_mod_cast hi
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hi'
    nlinarith [sq_nonneg ((d 0 : ℤ) - d 1 - d 2 + d 3), sq_nonneg ((d 1 : ℤ) - d 2),
      sq_nonneg (d 3 : ℤ), mul_pos hi' hi']
  · simp only [Fin.mk_one, Fin.isValue] at hi'
    nlinarith [sq_nonneg ((d 0 : ℤ) + d 3 - d 1), sq_nonneg ((d 0 : ℤ) - d 2),
      sq_nonneg ((d 2 : ℤ) - d 3), mul_pos hi' hi']
  · simp only [Fin.reduceFinMk, Fin.isValue] at hi'
    nlinarith [sq_nonneg ((d 0 : ℤ) + d 3 - d 2), sq_nonneg ((d 0 : ℤ) - d 1),
      sq_nonneg ((d 1 : ℤ) - d 3), mul_pos hi' hi']
  · simp only [Fin.reduceFinMk, Fin.isValue] at hi'
    nlinarith [sq_nonneg ((d 0 : ℤ) - d 1 - d 2 + d 3), sq_nonneg ((d 1 : ℤ) - d 2),
      sq_nonneg (d 0 : ℤ), mul_pos hi' hi']

theorem p4roots : ∀ d : Fin 4 → ℕ, IsPositiveRoot sq4Arrows sq4Rels d →
    d 0 ≤ 1 ∧ d 1 ≤ 1 ∧ d 2 ≤ 1 ∧ d 3 ≤ 1 := by
  rintro d ⟨_, hq⟩
  rw [sq4Q] at hq
  have h0 : (0 : ℤ) ≤ (d 0 : ℤ) := Nat.cast_nonneg _
  have h1 : (0 : ℤ) ≤ (d 1 : ℤ) := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ (d 2 : ℤ) := Nat.cast_nonneg _
  have h3 : (0 : ℤ) ≤ (d 3 : ℤ) := Nat.cast_nonneg _
  have e0 : (d 0 : ℤ) ≤ 1 := by
    nlinarith [sq_nonneg ((d 0 : ℤ) - d 1 - d 2 + d 3), sq_nonneg ((d 1 : ℤ) - d 2),
      sq_nonneg (d 3 : ℤ)]
  have e1 : (d 1 : ℤ) ≤ 1 := by
    nlinarith [sq_nonneg ((d 0 : ℤ) + d 3 - d 1), sq_nonneg ((d 0 : ℤ) - d 2),
      sq_nonneg ((d 2 : ℤ) - d 3)]
  have e2 : (d 2 : ℤ) ≤ 1 := by
    nlinarith [sq_nonneg ((d 0 : ℤ) + d 3 - d 2), sq_nonneg ((d 0 : ℤ) - d 1),
      sq_nonneg ((d 1 : ℤ) - d 3)]
  have e3 : (d 3 : ℤ) ≤ 1 := by
    nlinarith [sq_nonneg ((d 0 : ℤ) - d 1 - d 2 + d 3), sq_nonneg ((d 1 : ℤ) - d 2),
      sq_nonneg (d 0 : ℤ)]
  exact ⟨by exact_mod_cast e0, by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3⟩

def treeZ {k : Type} [Field k] {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (c : Fin (n + 1) → k) (i : Fin (n + 1)) : k :=
  if h : i = 0 then 0 else c i + treeZ p hp c (p i)
termination_by i.val
decreasing_by exact hp i h

theorem treeZ_eq {k : Type} [Field k] {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (c : Fin (n + 1) → k) (i : Fin (n + 1))
    (h : i ≠ 0) : treeZ p hp c i = c i + treeZ p hp c (p i) := by
  conv_lhs => rw [treeZ]
  rw [dif_neg h]

theorem p5 (k : Type) [Field k] {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (c : Fin (n + 1) → k) :
    IsTreeInner k p c := by
  refine ⟨treeZ p hp c, fun i hi => ?_⟩
  rw [treeZ_eq p hp c i hi]
  ring

end W20q

theorem OMA.solution : type_of% @OMA.S_mo_335622.main :=
  ⟨fun a r J d hd => W20q.p1 a r J d hd, fun a r i j => W20q.p2 a r i j, W20q.p3a,
    ⟨W20q.p3conv, W20q.p3sub, W20q.p3nwp⟩,
    ⟨W20q.p4tri, W20q.p4inner, W20q.p4wp, W20q.p4roots⟩,
    fun k _ {_} p hp c => W20q.p5 k p hp c⟩
