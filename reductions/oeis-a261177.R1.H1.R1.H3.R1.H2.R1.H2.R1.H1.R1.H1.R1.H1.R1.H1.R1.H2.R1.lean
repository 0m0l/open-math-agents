import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1: pins g 20 = (0, 5) and splits g 27 != (0, 2) vs g 27 = (0, 2). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

private def X (s : Fin 49) : ℤ := 2 * ((s.val / 7 : ℕ) : ℤ) - 6
private def Y (s : Fin 49) : ℤ := 2 * ((s.val % 7 : ℕ) : ℤ) - 6
private def R (s : Fin 49) : ℤ := (X s) ^ 2 + (Y s) ^ 2
private def xIdx (s : Fin 49) : Fin 7 := ⟨s.val / 7, by omega⟩
private def yIdx (s : Fin 49) : Fin 7 := ⟨s.val % 7, by omega⟩

private lemma xIdx_coord (s : Fin 49) : 2 * ((xIdx s).val : ℤ) - 6 = X s := rfl
private lemma yIdx_coord (s : Fin 49) : 2 * ((yIdx s).val : ℤ) - 6 = Y s := rfl

private def f7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) (xi : Fin 7) : ℤ := match xi.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6

private def f49 (r0 r1 r2 r3 r4 r5 r6 : Fin 7 → ℤ) (s : Fin 49) : ℤ :=
  match s.val / 7 with
  | 0 => r0 (yIdx s) | 1 => r1 (yIdx s) | 2 => r2 (yIdx s) | 3 => r3 (yIdx s)
  | 4 => r4 (yIdx s) | 5 => r5 (yIdx s) | _ => r6 (yIdx s)

private def W (i : Fin 49) : ℤ := match i.val with
  | 0 => 49 | 1 => 73 | 2 => 81 | 3 => 97 | 4 => 85 | 5 => 121 | 6 => 91 | 7 => 121 | 8 => 111 | 9 => 125 | 10 => 89 | 11 => 161 | 12 => 85 | 13 => 133 | 14 => 141 | 15 => 145 | 16 => 81 | 17 => 163 | 18 => 85 | 19 => 165 | 20 => 147 | 21 => 133 | 22 => 93 | 23 => 201 | 24 => 85 | 25 => 109 | 26 => 111 | 27 => 157 | 28 => 49 | 29 => 197 | 30 => 49 | 31 => 145 | 32 => 121 | 33 => 105 | 34 => 127 | 35 => 203 | 36 => 49 | 37 => 109 | 38 => 117 | 39 => 189 | 40 => 49 | 41 => 205 | 42 => 49 | 43 => 157 | 44 => 171 | 45 => 117 | 46 => 49 | 47 => 225
  | _ => 91

private def phiFast (d : ℕ) : ℤ := match d with
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4
  | 9 => 6 | 10 => 4 | 11 => 10 | 12 => 4 | 13 => 12 | 14 => 6 | 15 => 8 | 16 => 8
  | 17 => 16 | 18 => 6 | 19 => 18 | 20 => 8 | 21 => 12 | 22 => 10 | 23 => 22 | 24 => 8
  | _ => 0

private lemma phiFast_eq : ∀ d ∈ Icc 1 24, phiFast d = (d.totient : ℤ) := by decide +kernel

private def Sx (q : Equiv.Perm (Fin 49)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), X (q i)

private def Sy (q : Equiv.Perm (Fin 49)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), Y (q i)

private def obj (q : Equiv.Perm (Fin 49)) : ℤ :=
  (∑ i : Fin 49, W i * R (q i)) - ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)

private lemma W_eq (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) = W i := by
  revert i; decide +kernel

set_option maxRecDepth 4000 in
private lemma sum_fin49 (f : Fin 49 → ℤ) : (∑ i : Fin 49, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 := by
  have hu : (univ : Finset (Fin 49)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48} := by decide
  rw [hu]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_Icc24_phi (q : Equiv.Perm (Fin 49)) :
    (∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)) = 1 * (Sx q 1 ^ 2 + Sy q 1 ^ 2) + 1 * (Sx q 2 ^ 2 + Sy q 2 ^ 2) + 2 * (Sx q 3 ^ 2 + Sy q 3 ^ 2) + 2 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) + 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) := by
  have hu : Icc 1 24 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} := by decide
  rw [hu]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_perm_eq (q : Equiv.Perm (Fin 49)) (V : Fin 49 → ℤ) :
    (∑ i : Fin 49, V (q i)) = ∑ s : Fin 49, V s :=
  Equiv.sum_comp q V

private lemma obj_eq_grid (g : Fin 49 → Fin 7 × Fin 7) (q : Equiv.Perm (Fin 49))
    (hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val) :
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
        (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) = obj q := by
  have hx : ∀ i : Fin 49, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) = X (q i) := by
    intro i; unfold X; have h1 := hq i; have h2 := (g i).2.isLt
    have hdiv : (q i).val / 7 = (g i).1.val := by omega
    rw [hdiv]; ring
  have hy : ∀ i : Fin 49, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) = Y (q i) := by
    intro i; unfold Y; have h1 := hq i; have h2 := (g i).2.isLt
    have hmod : (q i).val % 7 = (g i).2.val := by omega
    rw [hmod]; ring
  have h1 : ∀ d ∈ Icc 1 24,
      (d.totient : ℤ) * (((univ.filter (fun i : Fin 49 => d ∣ i.val + 1)).card : ℤ) *
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1),
          ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 + (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2) =
      (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) * R (q i)) -
      phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    intro d hd
    simp only [hx, hy]
    rw [phiFast_eq d hd]
    unfold Sx Sy R
    have hsum : (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) *
        (X (q i) ^ 2 + Y (q i) ^ 2)) =
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) *
        (∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), (X (q i) ^ 2 + Y (q i) ^ 2)) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [hsum]; ring
  change (∑ d ∈ Icc 1 24, _) = obj q
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  unfold obj
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, W_eq i]

private def stepVal (M : Fin 7 → ℤ) (xi : Fin 7) (pen : ℤ → ℤ) (s : ℤ) : ℤ :=
  M xi - pen s

private def chainVal (x : Fin 49 → Fin 7) : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) → ℤ → ℤ
  | [], _ => 0
  | (i, M, fd, pen) :: rest, s =>
    let s' := s + fd + (2 * ((x i).val : ℤ) - 6)
    stepVal M (x i) pen s' + chainVal x rest s'

private def max7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  max a0 (max a1 (max a2 (max a3 (max a4 (max a5 a6)))))

private lemma le_max7 (x a0 a1 a2 a3 a4 a5 a6 : ℤ) (xi : Fin 7)
    (h : x ≤ match xi.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6) :
    x ≤ max7 a0 a1 a2 a3 a4 a5 a6 := by
  unfold max7
  fin_cases xi <;> simp at h <;> omega

private def getL (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

private def stepCell (M : Fin 7 → ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (s' : ℤ) (off : ℤ) : ℤ :=
  let v (xi : Fin 7) := M xi - pen (s' + (2 * (xi.val : ℤ) - 6)) + getL nxt ((s' + (2 * (xi.val : ℤ) - 6) - off) / 2).toNat
  max7 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)

private def stepList (M : Fin 7 → ℤ) (fd : ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (off lo : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => stepCell M pen nxt (lo + fd) off :: stepList M fd pen nxt off (lo + 2) n

private lemma getL_stepList (M : Fin 7 → ℤ) (fd : ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (off lo : ℤ) :
    ∀ n k, k < n → getL (stepList M fd pen nxt off lo n) k = stepCell M pen nxt (lo + 2 * (k : ℤ) + fd) off
  | 0, _, hk => by omega
  | n + 1, 0, _ => by simp [stepList, getL]
  | n + 1, k + 1, hk => by
    simp only [stepList, getL, List.getD_cons_succ]
    have ih := getL_stepList M fd pen nxt off (lo + 2) n k (by omega)
    unfold getL at ih; rw [ih]; congr 1; push_cast; ring

private def dpList : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) → ℤ → ℕ → List ℤ
  | [], _, cnt => List.replicate cnt 0
  | (_, M, fd, pen) :: rest, lo, cnt =>
    let off' := lo + fd - 6
    let nxt := dpList rest off' (cnt + 6)
    stepList M fd pen nxt off' lo cnt

private lemma dpList_bound (x : Fin 49 → Fin 7) :
    ∀ (steps : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ))) (lo : ℤ) (cnt : ℕ) (k : ℕ),
      k < cnt → chainVal x steps (lo + 2 * (k : ℤ)) ≤ getL (dpList steps lo cnt) k
  | [], lo, cnt, k, hk => by
    simp [chainVal, dpList, getL, List.getD_eq_getElem?_getD, hk]
  | (i, M, fd, pen) :: rest, lo, cnt, k, hk => by
    unfold dpList chainVal stepVal
    rw [getL_stepList M fd pen _ (lo + fd - 6) lo cnt k hk]
    set s' := lo + 2 * (k : ℤ) + fd + (2 * ((x i).val : ℤ) - 6)
    have hk' : k + (x i).val < cnt + 6 := by have := (x i).isLt; omega
    have hs' : lo + fd - 6 + 2 * ((k + (x i).val : ℕ) : ℤ) = s' := by push_cast; ring
    have ih := dpList_bound x rest (lo + fd - 6) (cnt + 6) (k + (x i).val) hk'
    rw [hs'] at ih
    have hidx : ((lo + 2 * (k : ℤ) + fd + (2 * ((x i).val : ℤ) - 6) - (lo + fd - 6)) / 2).toNat = k + (x i).val := by omega
    unfold stepCell
    refine le_max7 _ _ _ _ _ _ _ _ (x i) ?_
    have hstep : M (x i) - pen s' + chainVal x rest s' ≤
        M (x i) - pen s' + getL (dpList rest (lo + fd - 6) (cnt + 6)) (k + (x i).val) := by linarith
    have hxi : ∀ (c : Fin 7), x i = c →
        M (x i) - pen s' + chainVal x rest s' ≤
        M c - pen (lo + 2 * (k : ℤ) + fd + (2 * (c.val : ℤ) - 6)) +
          getL (dpList rest (lo + fd - 6) (cnt + 6))
            ((lo + 2 * (k : ℤ) + fd + (2 * (c.val : ℤ) - 6) - (lo + fd - 6)) / 2).toNat := by
      intro c hc; rw [← hc, hidx]; exact hstep
    have hcases : x i = 0 ∨ x i = 1 ∨ x i = 2 ∨ x i = 3 ∨ x i = 4 ∨ x i = 5 ∨ x i = 6 := by
      generalize x i = v; fin_cases v <;> simp
    rcases hcases with h | h | h | h | h | h | h <;> (have hr := hxi _ h; rw [h] at hr ⊢; exact hr)

private lemma chainVal_zero_le_dpList (x : Fin 49 → Fin 7)
    (steps : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ))) (B : ℤ)
    (hok : getL (dpList steps 0 1) 0 ≤ B) :
    chainVal x steps 0 ≤ B := by
  have h := dpList_bound x steps 0 1 0 (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at h
  exact le_trans h hok

private lemma labels_3 : univ.filter (fun j : Fin 49 => 3 ∣ j.val + 1) = {2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47} := by decide +kernel
private lemma Sx_3 (q : Equiv.Perm (Fin 49)) : Sx q 3 = X (q 2) + X (q 5) + X (q 8) + X (q 11) + X (q 14) + X (q 17) + X (q 20) + X (q 23) + X (q 26) + X (q 29) + X (q 32) + X (q 35) + X (q 38) + X (q 41) + X (q 44) + X (q 47) := by
  unfold Sx; rw [labels_3]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_3 (q : Equiv.Perm (Fin 49)) : Sy q 3 = Y (q 2) + Y (q 5) + Y (q 8) + Y (q 11) + Y (q 14) + Y (q 17) + Y (q 20) + Y (q 23) + Y (q 26) + Y (q 29) + Y (q 32) + Y (q 35) + Y (q 38) + Y (q 41) + Y (q 44) + Y (q 47) := by
  unfold Sy; rw [labels_3]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_4 : univ.filter (fun j : Fin 49 => 4 ∣ j.val + 1) = {3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47} := by decide +kernel
private lemma Sx_4 (q : Equiv.Perm (Fin 49)) : Sx q 4 = X (q 3) + X (q 7) + X (q 11) + X (q 15) + X (q 19) + X (q 23) + X (q 27) + X (q 31) + X (q 35) + X (q 39) + X (q 43) + X (q 47) := by
  unfold Sx; rw [labels_4]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_4 (q : Equiv.Perm (Fin 49)) : Sy q 4 = Y (q 3) + Y (q 7) + Y (q 11) + Y (q 15) + Y (q 19) + Y (q 23) + Y (q 27) + Y (q 31) + Y (q 35) + Y (q 39) + Y (q 43) + Y (q 47) := by
  unfold Sy; rw [labels_4]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_5 : univ.filter (fun j : Fin 49 => 5 ∣ j.val + 1) = {4, 9, 14, 19, 24, 29, 34, 39, 44} := by decide +kernel
private lemma Sx_5 (q : Equiv.Perm (Fin 49)) : Sx q 5 = X (q 4) + X (q 9) + X (q 14) + X (q 19) + X (q 24) + X (q 29) + X (q 34) + X (q 39) + X (q 44) := by
  unfold Sx; rw [labels_5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_5 (q : Equiv.Perm (Fin 49)) : Sy q 5 = Y (q 4) + Y (q 9) + Y (q 14) + Y (q 19) + Y (q 24) + Y (q 29) + Y (q 34) + Y (q 39) + Y (q 44) := by
  unfold Sy; rw [labels_5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_6 : univ.filter (fun j : Fin 49 => 6 ∣ j.val + 1) = {5, 11, 17, 23, 29, 35, 41, 47} := by decide +kernel
private lemma Sx_6 (q : Equiv.Perm (Fin 49)) : Sx q 6 = X (q 5) + X (q 11) + X (q 17) + X (q 23) + X (q 29) + X (q 35) + X (q 41) + X (q 47) := by
  unfold Sx; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_6 (q : Equiv.Perm (Fin 49)) : Sy q 6 = Y (q 5) + Y (q 11) + Y (q 17) + Y (q 23) + Y (q 29) + Y (q 35) + Y (q 41) + Y (q 47) := by
  unfold Sy; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_7 : univ.filter (fun j : Fin 49 => 7 ∣ j.val + 1) = {6, 13, 20, 27, 34, 41, 48} := by decide +kernel
private lemma Sx_7 (q : Equiv.Perm (Fin 49)) : Sx q 7 = X (q 6) + X (q 13) + X (q 20) + X (q 27) + X (q 34) + X (q 41) + X (q 48) := by
  unfold Sx; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_7 (q : Equiv.Perm (Fin 49)) : Sy q 7 = Y (q 6) + Y (q 13) + Y (q 20) + Y (q 27) + Y (q 34) + Y (q 41) + Y (q 48) := by
  unfold Sy; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_8 : univ.filter (fun j : Fin 49 => 8 ∣ j.val + 1) = {7, 15, 23, 31, 39, 47} := by decide +kernel
private lemma Sx_8 (q : Equiv.Perm (Fin 49)) : Sx q 8 = X (q 7) + X (q 15) + X (q 23) + X (q 31) + X (q 39) + X (q 47) := by
  unfold Sx; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_8 (q : Equiv.Perm (Fin 49)) : Sy q 8 = Y (q 7) + Y (q 15) + Y (q 23) + Y (q 31) + Y (q 39) + Y (q 47) := by
  unfold Sy; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_9 : univ.filter (fun j : Fin 49 => 9 ∣ j.val + 1) = {8, 17, 26, 35, 44} := by decide +kernel
private lemma Sx_9 (q : Equiv.Perm (Fin 49)) : Sx q 9 = X (q 8) + X (q 17) + X (q 26) + X (q 35) + X (q 44) := by
  unfold Sx; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_9 (q : Equiv.Perm (Fin 49)) : Sy q 9 = Y (q 8) + Y (q 17) + Y (q 26) + Y (q 35) + Y (q 44) := by
  unfold Sy; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_10 : univ.filter (fun j : Fin 49 => 10 ∣ j.val + 1) = {9, 19, 29, 39} := by decide +kernel
private lemma Sx_10 (q : Equiv.Perm (Fin 49)) : Sx q 10 = X (q 9) + X (q 19) + X (q 29) + X (q 39) := by
  unfold Sx; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_10 (q : Equiv.Perm (Fin 49)) : Sy q 10 = Y (q 9) + Y (q 19) + Y (q 29) + Y (q 39) := by
  unfold Sy; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_11 : univ.filter (fun j : Fin 49 => 11 ∣ j.val + 1) = {10, 21, 32, 43} := by decide +kernel
private lemma Sx_11 (q : Equiv.Perm (Fin 49)) : Sx q 11 = X (q 10) + X (q 21) + X (q 32) + X (q 43) := by
  unfold Sx; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_11 (q : Equiv.Perm (Fin 49)) : Sy q 11 = Y (q 10) + Y (q 21) + Y (q 32) + Y (q 43) := by
  unfold Sy; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_12 : univ.filter (fun j : Fin 49 => 12 ∣ j.val + 1) = {11, 23, 35, 47} := by decide +kernel
private lemma Sx_12 (q : Equiv.Perm (Fin 49)) : Sx q 12 = X (q 11) + X (q 23) + X (q 35) + X (q 47) := by
  unfold Sx; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_12 (q : Equiv.Perm (Fin 49)) : Sy q 12 = Y (q 11) + Y (q 23) + Y (q 35) + Y (q 47) := by
  unfold Sy; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_13 : univ.filter (fun j : Fin 49 => 13 ∣ j.val + 1) = {12, 25, 38} := by decide +kernel
private lemma Sx_13 (q : Equiv.Perm (Fin 49)) : Sx q 13 = X (q 12) + X (q 25) + X (q 38) := by
  unfold Sx; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_13 (q : Equiv.Perm (Fin 49)) : Sy q 13 = Y (q 12) + Y (q 25) + Y (q 38) := by
  unfold Sy; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_14 : univ.filter (fun j : Fin 49 => 14 ∣ j.val + 1) = {13, 27, 41} := by decide +kernel
private lemma Sx_14 (q : Equiv.Perm (Fin 49)) : Sx q 14 = X (q 13) + X (q 27) + X (q 41) := by
  unfold Sx; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_14 (q : Equiv.Perm (Fin 49)) : Sy q 14 = Y (q 13) + Y (q 27) + Y (q 41) := by
  unfold Sy; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_15 : univ.filter (fun j : Fin 49 => 15 ∣ j.val + 1) = {14, 29, 44} := by decide +kernel
private lemma Sx_15 (q : Equiv.Perm (Fin 49)) : Sx q 15 = X (q 14) + X (q 29) + X (q 44) := by
  unfold Sx; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_15 (q : Equiv.Perm (Fin 49)) : Sy q 15 = Y (q 14) + Y (q 29) + Y (q 44) := by
  unfold Sy; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_16 : univ.filter (fun j : Fin 49 => 16 ∣ j.val + 1) = {15, 31, 47} := by decide +kernel
private lemma Sx_16 (q : Equiv.Perm (Fin 49)) : Sx q 16 = X (q 15) + X (q 31) + X (q 47) := by
  unfold Sx; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_16 (q : Equiv.Perm (Fin 49)) : Sy q 16 = Y (q 15) + Y (q 31) + Y (q 47) := by
  unfold Sy; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_17 : univ.filter (fun j : Fin 49 => 17 ∣ j.val + 1) = {16, 33} := by decide +kernel
private lemma Sx_17 (q : Equiv.Perm (Fin 49)) : Sx q 17 = X (q 16) + X (q 33) := by
  unfold Sx; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_17 (q : Equiv.Perm (Fin 49)) : Sy q 17 = Y (q 16) + Y (q 33) := by
  unfold Sy; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_18 : univ.filter (fun j : Fin 49 => 18 ∣ j.val + 1) = {17, 35} := by decide +kernel
private lemma Sx_18 (q : Equiv.Perm (Fin 49)) : Sx q 18 = X (q 17) + X (q 35) := by
  unfold Sx; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_18 (q : Equiv.Perm (Fin 49)) : Sy q 18 = Y (q 17) + Y (q 35) := by
  unfold Sy; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_19 : univ.filter (fun j : Fin 49 => 19 ∣ j.val + 1) = {18, 37} := by decide +kernel
private lemma Sx_19 (q : Equiv.Perm (Fin 49)) : Sx q 19 = X (q 18) + X (q 37) := by
  unfold Sx; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_19 (q : Equiv.Perm (Fin 49)) : Sy q 19 = Y (q 18) + Y (q 37) := by
  unfold Sy; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_20 : univ.filter (fun j : Fin 49 => 20 ∣ j.val + 1) = {19, 39} := by decide +kernel
private lemma Sx_20 (q : Equiv.Perm (Fin 49)) : Sx q 20 = X (q 19) + X (q 39) := by
  unfold Sx; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_20 (q : Equiv.Perm (Fin 49)) : Sy q 20 = Y (q 19) + Y (q 39) := by
  unfold Sy; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_21 : univ.filter (fun j : Fin 49 => 21 ∣ j.val + 1) = {20, 41} := by decide +kernel
private lemma Sx_21 (q : Equiv.Perm (Fin 49)) : Sx q 21 = X (q 20) + X (q 41) := by
  unfold Sx; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_21 (q : Equiv.Perm (Fin 49)) : Sy q 21 = Y (q 20) + Y (q 41) := by
  unfold Sy; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_22 : univ.filter (fun j : Fin 49 => 22 ∣ j.val + 1) = {21, 43} := by decide +kernel
private lemma Sx_22 (q : Equiv.Perm (Fin 49)) : Sx q 22 = X (q 21) + X (q 43) := by
  unfold Sx; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_22 (q : Equiv.Perm (Fin 49)) : Sy q 22 = Y (q 21) + Y (q 43) := by
  unfold Sy; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_23 : univ.filter (fun j : Fin 49 => 23 ∣ j.val + 1) = {22, 45} := by decide +kernel
private lemma Sx_23 (q : Equiv.Perm (Fin 49)) : Sx q 23 = X (q 22) + X (q 45) := by
  unfold Sx; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_23 (q : Equiv.Perm (Fin 49)) : Sy q 23 = Y (q 22) + Y (q 45) := by
  unfold Sy; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_24 : univ.filter (fun j : Fin 49 => 24 ∣ j.val + 1) = {23, 47} := by decide +kernel
private lemma Sx_24 (q : Equiv.Perm (Fin 49)) : Sx q 24 = X (q 23) + X (q 47) := by
  unfold Sx; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_24 (q : Equiv.Perm (Fin 49)) : Sy q 24 = Y (q 23) + Y (q 47) := by
  unfold Sy; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Xf_0 : X 0 = -6 := by decide
private lemma Yf_0 : Y 0 = -6 := by decide
private lemma Xf_1 : X 1 = -6 := by decide
private lemma Yf_1 : Y 1 = -4 := by decide
private lemma Xf_2 : X 2 = -6 := by decide
private lemma Yf_2 : Y 2 = -2 := by decide
private lemma Xf_3 : X 3 = -6 := by decide
private lemma Yf_3 : Y 3 = 0 := by decide
private lemma Xf_4 : X 4 = -6 := by decide
private lemma Yf_4 : Y 4 = 2 := by decide
private lemma Xf_5 : X 5 = -6 := by decide
private lemma Yf_5 : Y 5 = 4 := by decide
private lemma Xf_6 : X 6 = -6 := by decide
private lemma Yf_6 : Y 6 = 6 := by decide
private lemma Xf_7 : X 7 = -4 := by decide
private lemma Yf_7 : Y 7 = -6 := by decide
private lemma Xf_8 : X 8 = -4 := by decide
private lemma Yf_8 : Y 8 = -4 := by decide
private lemma Xf_9 : X 9 = -4 := by decide
private lemma Yf_9 : Y 9 = -2 := by decide
private lemma Xf_10 : X 10 = -4 := by decide
private lemma Yf_10 : Y 10 = 0 := by decide
private lemma Xf_11 : X 11 = -4 := by decide
private lemma Yf_11 : Y 11 = 2 := by decide
private lemma Xf_12 : X 12 = -4 := by decide
private lemma Yf_12 : Y 12 = 4 := by decide
private lemma Xf_13 : X 13 = -4 := by decide
private lemma Yf_13 : Y 13 = 6 := by decide
private lemma Xf_14 : X 14 = -2 := by decide
private lemma Yf_14 : Y 14 = -6 := by decide
private lemma Xf_15 : X 15 = -2 := by decide
private lemma Yf_15 : Y 15 = -4 := by decide
private lemma Xf_16 : X 16 = -2 := by decide
private lemma Yf_16 : Y 16 = -2 := by decide
private lemma Xf_17 : X 17 = -2 := by decide
private lemma Yf_17 : Y 17 = 0 := by decide
private lemma Xf_18 : X 18 = -2 := by decide
private lemma Yf_18 : Y 18 = 2 := by decide
private lemma Xf_19 : X 19 = -2 := by decide
private lemma Yf_19 : Y 19 = 4 := by decide
private lemma Xf_20 : X 20 = -2 := by decide
private lemma Yf_20 : Y 20 = 6 := by decide
private lemma Xf_21 : X 21 = 0 := by decide
private lemma Yf_21 : Y 21 = -6 := by decide
private lemma Xf_22 : X 22 = 0 := by decide
private lemma Yf_22 : Y 22 = -4 := by decide
private lemma Xf_23 : X 23 = 0 := by decide
private lemma Yf_23 : Y 23 = -2 := by decide
private lemma Xf_24 : X 24 = 0 := by decide
private lemma Yf_24 : Y 24 = 0 := by decide
private lemma Xf_25 : X 25 = 0 := by decide
private lemma Yf_25 : Y 25 = 2 := by decide
private lemma Xf_26 : X 26 = 0 := by decide
private lemma Yf_26 : Y 26 = 4 := by decide
private lemma Xf_27 : X 27 = 0 := by decide
private lemma Yf_27 : Y 27 = 6 := by decide
private lemma Xf_28 : X 28 = 2 := by decide
private lemma Yf_28 : Y 28 = -6 := by decide
private lemma Xf_29 : X 29 = 2 := by decide
private lemma Yf_29 : Y 29 = -4 := by decide
private lemma Xf_30 : X 30 = 2 := by decide
private lemma Yf_30 : Y 30 = -2 := by decide
private lemma Xf_31 : X 31 = 2 := by decide
private lemma Yf_31 : Y 31 = 0 := by decide
private lemma Xf_32 : X 32 = 2 := by decide
private lemma Yf_32 : Y 32 = 2 := by decide
private lemma Xf_33 : X 33 = 2 := by decide
private lemma Yf_33 : Y 33 = 4 := by decide
private lemma Xf_34 : X 34 = 2 := by decide
private lemma Yf_34 : Y 34 = 6 := by decide
private lemma Xf_35 : X 35 = 4 := by decide
private lemma Yf_35 : Y 35 = -6 := by decide
private lemma Xf_36 : X 36 = 4 := by decide
private lemma Yf_36 : Y 36 = -4 := by decide
private lemma Xf_37 : X 37 = 4 := by decide
private lemma Yf_37 : Y 37 = -2 := by decide
private lemma Xf_38 : X 38 = 4 := by decide
private lemma Yf_38 : Y 38 = 0 := by decide
private lemma Xf_39 : X 39 = 4 := by decide
private lemma Yf_39 : Y 39 = 2 := by decide
private lemma Xf_40 : X 40 = 4 := by decide
private lemma Yf_40 : Y 40 = 4 := by decide
private lemma Xf_41 : X 41 = 4 := by decide
private lemma Yf_41 : Y 41 = 6 := by decide
private lemma Xf_42 : X 42 = 6 := by decide
private lemma Yf_42 : Y 42 = -6 := by decide
private lemma Xf_43 : X 43 = 6 := by decide
private lemma Yf_43 : Y 43 = -4 := by decide
private lemma Xf_44 : X 44 = 6 := by decide
private lemma Yf_44 : Y 44 = -2 := by decide
private lemma Xf_45 : X 45 = 6 := by decide
private lemma Yf_45 : Y 45 = 0 := by decide
private lemma Xf_46 : X 46 = 6 := by decide
private lemma Yf_46 : Y 46 = 2 := by decide
private lemma Xf_47 : X 47 = 6 := by decide
private lemma Yf_47 : Y 47 = 4 := by decide
private lemma Xf_48 : X 48 = 6 := by decide
private lemma Yf_48 : Y 48 = 6 := by decide

namespace L0
private def U : Fin 49 → ℤ := f49 (f7 (-2726) (-2342) 0 0 (-2151) 0 0) (f7 1 1 1 (-2064) 16744 (-2621) 718) (f7 0 1 (-2112) 16952 (-2029) 17160 1) (f7 505 (-1799) 28944 (-1812) (-1105) 1 2) (f7 (-2726) 20488 (-2726) 1 (-298) (-1501) 23) (f7 29232 (-2726) (-1265) 1 19656 (-2726) 29520) (f7 (-2726) 1950 17784 (-732) (-2726) 32400 (-1895))
private def V : Fin 49 → ℤ := f49 (f7 0 0 9885 8917 9938 13217 0) (f7 0 8044 5503 4771 5472 8015 0) (f7 9980 5535 3510 3118 3510 5481 9988) (f7 9004 4826 3118 2726 3118 4808 8997) (f7 10048 5573 3510 3118 3510 5520 10027) (f7 0 8112 5582 4839 5551 8061 13404) (f7 0 0 10135 9095 10167 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 144 64 16 0 0) (f7 0 272 160 80 32 16 0) (f7 464 320 208 128 80 64 80) (f7 544 400 288 208 160 144 160) (f7 656 512 400 320 272 256 272) (f7 0 656 544 464 416 400 416) (f7 0 0 720 640 592 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 239 115 184 (-693) 0) (f7 0 164 102 (-174) 102 75 0) (f7 164 82 20 (-1158) 20 47 55) (f7 82 0 (-1109) (-35) (-7) 20 82) (f7 55 (-27) (-55) (-27) 0 27 55) (f7 0 (-55) (-82) (-55) (-27) 0 (-82)) (f7 0 0 (-109) (-82) (-55) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-890) (-972) (-999) (-972) 0) (f7 0 (-945) (-1027) (-1303) (-1082) (-1054) 0) (f7 (-999) (-1082) (-1109) (-1136) (-1681) (-1082) (-1054)) (f7 (-1082) (-1164) (-1191) (-1164) (-1136) (-1109) (-1082)) (f7 (-1109) (-1191) (-1218) (-1191) (-1164) (-1136) (-1109)) (f7 0 (-1218) (-1246) (-1218) (-1156) (-1129) (-1191)) (f7 0 0 (-1218) (-1211) (-1238) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 782 942 1166 1454 0) (f7 0 398 494 654 878 1166 0) (f7 142 174 270 430 654 942 1294) (f7 (-18) 14 110 270 494 782 1134) (f7 (-114) (-82) 14 174 398 686 1038) (f7 0 (-114) (-18) 142 366 654 1006) (f7 0 0 14 174 398 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 47 0 47 0 0) (f7 0 142 (-873) (-1156) (-124) (-77) 0) (f7 427 (-522) (-2053) (-2677) (-267) (-219) (-77)) (f7 445 113 (-124) (-3323) (-2724) (-1235) (-124)) (f7 399 160 (-77) (-2637) (-2039) (-219) (-77)) (f7 0 274 65 (-77) (-746) (-77) 65) (f7 0 0 136 160 113 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 124 77 124 267 0) (f7 0 219 77 30 77 95 0) (f7 504 (-1503) 124 47 0 (-47) 0) (f7 647 380 142 0 (-47) (-95) (-47)) (f7 760 (-1195) 190 47 0 (-1647) 0) (f7 0 (-213) (-1664) (-2213) 142 95 142) (f7 0 0 570 427 (-32) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 603 125 548 497 0) (f7 0 402 251 201 (-1149) (-141) 0) (f7 57 151 0 (-3418) 0 96 146) (f7 (-65) 0 (-151) (-201) (-151) 0 96) (f7 29 (-50) (-201) (-251) (-201) (-50) 146) (f7 0 0 (-1225) (-201) (-151) 0 296) (f7 0 0 0 (-50) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 1588 1466 1888 1838 0) (f7 0 1742 1591 159 1591 1587 0) (f7 1742 73 1340 (-2078) 1340 1436 1486) (f7 1591 1340 (-2086) 1140 1190 1340 1436) (f7 1541 74 1140 1089 1140 1290 1486) (f7 0 1063 115 1140 1190 1340 1637) (f7 0 0 1340 1290 1340 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-22) (-119) (-247) (-119) 0) (f7 0 (-747) (-150) (-23) (-119) (-247) 0) (f7 (-310) (-182) (-54) 105 0 (-128) (-1395)) (f7 (-182) (-92) (-357) (-613) (-357) (-39) (-1052)) (f7 (-310) (-220) (-101) 27 (-70) (-167) (-1434)) (f7 0 (-348) (-229) (-101) (-198) (-295) (-2868)) (f7 0 0 (-1542) (-1151) (-1574) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 17 229 (-37) 476 0) (f7 0 295 198 101 229 348 0) (f7 295 167 (-329) (-777) 101 220 310) (f7 167 39 (-777) (-1225) (-777) 92 182) (f7 256 128 (-329) (-777) (-329) 182 310) (f7 0 247 119 23 150 278 (-983)) (f7 0 0 247 119 (-265) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-1055) (-74) (-187) (-43) 0) (f7 0 (-218) (-74) (-22) (-43) (-187) 0) (f7 (-1151) (-105) 0 (-409) 92 (-52) 35) (f7 (-144) 0 (-409) (-697) (-409) 35 (-848)) (f7 0 (-144) (-9) 135 (-9) (-90) (-234)) (f7 0 (-643) (-153) (-52) (-122) (-234) (-90)) (f7 0 0 (-297) (-946) (-1337) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 266 196 297 441 0) (f7 0 234 122 9 153 288 0) (f7 234 90 9 (-135) (-501) 144 0) (f7 109 (-35) 52 9 144 0 144) (f7 (-35) 52 (-92) 52 0 105 0) (f7 0 187 43 22 74 218 0) (f7 0 0 187 74 218 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 384 0 0) (f7 0 0 0 0 0 192 0) (f7 0 0 0 0 0 0 384) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 200 144 89 144 0) (f7 0 139 (-544) 200 (-563) 89 0) (f7 139 144 (-1953) (-2643) (-2003) (-801) (-19)) (f7 144 200 144 200 (-2609) 12 36) (f7 110 (-753) 110 (-2604) 12 (-800) (-19)) (f7 0 0 55 12 67 (-96) 36) (f7 0 0 0 (-43) 12 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-55) 0 (-215) 12 0) (f7 0 (-55) (-110) (-55) (-99) (-43) 0) (f7 (-24) 0 (-3676) (-4378) (-154) (-2219) (-154)) (f7 (-79) (-2375) (-188) (-132) (-188) (-2723) (-188)) (f7 (-24) (-77) (-3608) (-188) (-3687) (-188) (-182)) (f7 0 (-132) (-188) (-2233) (-188) (-182) (-127)) (f7 0 0 (-132) (-188) (-243) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 5 (-171) (-129) (-1746) 0) (f7 0 (-159) 17 5 47 (-129) 0) (f7 (-741) 17 (-222) (-574) 223 47 (-748)) (f7 (-159) 17 0 0 (-574) 23 (-153)) (f7 (-808) (-29) (-176) (-574) (-222) 0 (-176)) (f7 0 (-238) (-62) (-63) (-32) (-309) 0) (f7 0 0 (-895) (-600) (-927) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 208 239 238 414 0) (f7 0 176 (-91) 63 62 205 0) (f7 176 0 (-906) 176 176 29 205) (f7 153 (-23) (-1450) (-1994) (-1450) (-331) 159) (f7 129 (-47) (-223) (-1450) (-906) (-17) 159) (f7 0 129 (-47) (-5) (-17) 159 (-504)) (f7 0 0 129 171 (-74) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-280) (-280) (-280) (-280) (-280) (-280) (-280)
private def a1 : Fin 7 → ℤ := f7 (-2196) (-2196) (-2196) (-2196) (-2196) (-2196) (-2196)
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 (-94) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 (-76) 0 (-59) 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-42) (-50) (-22) 5 0 (-7) (-15)
private def b1 : Fin 7 → ℤ := f7 (-12) 15 7 0 (-7) (-15) (-964)
private def b2 : Fin 7 → ℤ := f7 (-981) (-953) (-1033) (-968) (-1009) (-983) (-990)
private def b3 : Fin 7 → ℤ := f7 894 887 879 872 864 857 326
private def b4 : Fin 7 → ℤ := f7 37 30 22 15 7 0 (-7)
private def b5 : Fin 7 → ℤ := f7 74 67 22 52 45 37 30
private def b6 : Fin 7 → ℤ := f7 82 74 67 59 52 45 32
private def b7 : Fin 7 → ℤ := f7 7 (-15) (-22) (-15) (-103) (-30) (-37)
private def a8 : Fin 7 → ℤ := f7 (-24) (-29) (-55) (-61) (-56) 0 (-5)
private def a9 : Fin 7 → ℤ := f7 37 32 5 0 5 61 55
private def a10 : Fin 7 → ℤ := f7 49 43 27 22 16 0 (-11)
private def a11 : Fin 7 → ℤ := f7 6 0 (-16) (-27) (-38) (-49) (-59)
private def a12 : Fin 7 → ℤ := f7 45 39 33 17 (-333) 6 0
private def a13 : Fin 7 → ℤ := f7 (-22) (-38) (-43) (-80) (-86) (-91) (-107)
private def a14 : Fin 7 → ℤ := f7 (-22) (-38) (-43) (-49) (-65) (-71) (-77)
private def a15 : Fin 7 → ℤ := f7 71 43 27 43 27 22 16
private def b8 : Fin 7 → ℤ := f7 (-52) 0 (-27) (-48) (-75) 26 (-36)
private def b9 : Fin 7 → ℤ := f7 (-4) 83 21 0 (-27) 74 47
private def b10 : Fin 7 → ℤ := f7 (-26) (-26) (-26) (-26) (-26) (-26) (-26)
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-77)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 25 65 88 26 48 0 22
private def a17 : Fin 7 → ℤ := f7 25 (-322) 88 26 48 0 22
private def a18 : Fin 7 → ℤ := f7 (-101) (-189) (-237) (-228) (-276) (-256) (-279)
private def a19 : Fin 7 → ℤ := f7 (-1250) (-1266) (-1278) (-1294) (-1310) (-1345) (-1361)
private def a20 : Fin 7 → ℤ := f7 1145 1110 1094 587 1062 1050 970
private def a21 : Fin 7 → ℤ := f7 408 (-211) 354 342 326 314 298
private def b16 : Fin 7 → ℤ := f7 1475 1445 1443 1372 1411 1340 1379
private def b17 : Fin 7 → ℤ := f7 135 105 103 32 71 0 39
private def b18 : Fin 7 → ℤ := f7 (-64) (-112) (-96) (-104) (-65) (-26) 13
private def b19 : Fin 7 → ℤ := f7 (-565) (-377) (-357) (-350) (-286) (-222) (-158)
private def b20 : Fin 7 → ℤ := f7 (-394) (-560) (-352) (-336) (-224) (-112) 0
private def b21 : Fin 7 → ℤ := f7 350 366 374 181 403 633 745
private def a22 : Fin 7 → ℤ := f7 79 59 39 0 0 (-20) (-39)
private def a23 : Fin 7 → ℤ := f7 (-1635) (-1655) (-1676) (-1695) (-1714) (-1734) (-1754)
private def a24 : Fin 7 → ℤ := f7 39 20 0 (-25) (-39) (-59) (-79)
private def a25 : Fin 7 → ℤ := f7 1714 1195 1675 1655 1357 1616 1596
private def a26 : Fin 7 → ℤ := f7 118 99 79 59 39 20 0
private def a27 : Fin 7 → ℤ := f7 0 20 0 (-20) (-39) (-59) (-676)
private def b22 : Fin 7 → ℤ := f7 181 194 558 632 1167 1181 1194
private def b23 : Fin 7 → ℤ := f7 (-548) (-13) 0 13 27 40 (-543)
private def b24 : Fin 7 → ℤ := f7 (-478) (-404) (-40) (-86) (-13) 0 13
private def b25 : Fin 7 → ℤ := f7 27 40 44 66 80 93 106
private def b26 : Fin 7 → ℤ := f7 (-133) (-119) (-106) (-93) (-80) (-66) (-53)
private def b27 : Fin 7 → ℤ := f7 (-13) 0 13 27 40 53 66
private def a28 : Fin 7 → ℤ := f7 (-3) (-1) 1 0 1 (-122) (-223)
private def a29 : Fin 7 → ℤ := f7 0 (-1) 0 2 3 5 6
private def a30 : Fin 7 → ℤ := f7 (-205) (-205) (-205) (-205) (-205) (-205) (-207)
private def a31 : Fin 7 → ℤ := f7 205 0 205 174 171 171 171
private def a32 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a33 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 (-7) (-7) (-6) (-9) (-8) (-8) (-2)
private def b29 : Fin 7 → ℤ := f7 (-1) (-1) 0 (-3) (-2) 4 5
private def b30 : Fin 7 → ℤ := f7 (-3) (-1) (-3) (-1) 1 0 (-2)
private def b31 : Fin 7 → ℤ := f7 (-4) (-2) (-4) (-2) 1 (-1) 1
private def b32 : Fin 7 → ℤ := f7 (-3) (-5) (-2) 0 (-2) 0 3
private def b33 : Fin 7 → ℤ := f7 (-9) 1 (-1) 1 3 2 (-4)
private def a34 : Fin 7 → ℤ := f7 58 (-144) 66 0 27 (-26) 1
private def a35 : Fin 7 → ℤ := f7 84 31 58 (-9) 18 0 (-6)
private def a36 : Fin 7 → ℤ := f7 64 71 123 80 80 0 (-43)
private def a37 : Fin 7 → ℤ := f7 123 43 0 0 (-46) 9 0
private def b34 : Fin 7 → ℤ := f7 (-50) (-32) 0 18 50 69 100
private def b35 : Fin 7 → ℤ := f7 (-107) (-76) (-57) (-25) (-7) 25 43
private def b36 : Fin 7 → ℤ := f7 (-36) 7 50 74 81 25 32
private def b37 : Fin 7 → ℤ := f7 (-25) (-81) (-74) (-67) (-112) 0 31
private def a38 : Fin 7 → ℤ := f7 3312 2470 1757 1171 716 384 185
private def a39 : Fin 7 → ℤ := f7 58 51 39 32 0 (-16) (-48)
private def a40 : Fin 7 → ℤ := f7 116 106 (-108) 87 80 48 16
private def a41 : Fin 7 → ℤ := f7 (-212) (-187) (-200) (-206) (-238) (-255) (-287)
private def a42 : Fin 7 → ℤ := f7 174 142 126 94 87 57 68
private def b38 : Fin 7 → ℤ := f7 (-45) (-364) 81 0 64 (-283) 545
private def b39 : Fin 7 → ℤ := f7 (-764) 66 49 49 32 32 0
private def b40 : Fin 7 → ℤ := f7 (-15) (-47) (-47) (-64) (-64) (-81) (-81)
private def b41 : Fin 7 → ℤ := f7 (-43) (-43) (-99) (-51) (-69) (-69) (-101)
private def b42 : Fin 7 → ℤ := f7 101 69 69 51 52 34 35
private def a43 : Fin 7 → ℤ := f7 79 55 0 (-23) (-47) (-12) (-36)
private def a44 : Fin 7 → ℤ := f7 91 68 (-36) (-11) (-34) 0 (-23)
private def a45 : Fin 7 → ℤ := f7 11 (-49) (-68) (-91) (-115) (-80) (-112)
private def b43 : Fin 7 → ℤ := f7 536 539 519 515 519 591 570
private def b44 : Fin 7 → ℤ := f7 (-34) (-30) (-51) (-55) (-51) 21 0
private def b45 : Fin 7 → ℤ := f7 (-539) (-536) (-539) (-560) (-557) (-485) (-488)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a10 (xIdx s) + b1 (yIdx s) + b10 (yIdx s)
  | 3 => a19 (xIdx s) + b19 (yIdx s)
  | 4 => a39 (xIdx s) + b39 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a11 (xIdx s) + b0 (yIdx s) + b11 (yIdx s)
  | 6 => a23 (xIdx s) + a30 (xIdx s) + b23 (yIdx s) + b30 (yIdx s)
  | 7 => a18 (xIdx s) + b18 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a8 (xIdx s) + b2 (yIdx s) + b8 (yIdx s)
  | 9 => m3 s + a40 (xIdx s) + b40 (yIdx s)
  | 10 => a36 (xIdx s) + b36 (yIdx s)
  | 12 => a43 (xIdx s) + b43 (yIdx s)
  | 13 => m4 s + a24 (xIdx s) + a28 (xIdx s) + b24 (yIdx s) + b28 (yIdx s)
  | 14 => a3 (xIdx s) + a12 (xIdx s) + a38 (xIdx s) + b3 (yIdx s) + b12 (yIdx s) + b38 (yIdx s)
  | 15 => m6 s + a16 (xIdx s) + b16 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 20 => m12 s + a4 (xIdx s) + a13 (xIdx s) + a22 (xIdx s) + a31 (xIdx s) + b4 (yIdx s) + b13 (yIdx s) + b22 (yIdx s) + b31 (yIdx s)
  | 21 => m13 s + a34 (xIdx s) + b34 (yIdx s)
  | 22 => m15 s
  | 24 => a41 (xIdx s) + b41 (yIdx s)
  | 25 => a44 (xIdx s) + b44 (yIdx s)
  | 26 => m2 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 27 => m5 s + a20 (xIdx s) + a25 (xIdx s) + a29 (xIdx s) + b20 (yIdx s) + b25 (yIdx s) + b29 (yIdx s)
  | 31 => m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 32 => a6 (xIdx s) + a14 (xIdx s) + a37 (xIdx s) + b6 (yIdx s) + b14 (yIdx s) + b37 (yIdx s)
  | 33 => m9 s
  | 34 => a26 (xIdx s) + a32 (xIdx s) + a42 (xIdx s) + b26 (yIdx s) + b32 (yIdx s) + b42 (yIdx s)
  | 37 => m11 s
  | 38 => a7 (xIdx s) + a15 (xIdx s) + a45 (xIdx s) + b7 (yIdx s) + b15 (yIdx s) + b45 (yIdx s)
  | 43 => m14 s + a21 (xIdx s) + a35 (xIdx s) + b21 (yIdx s) + b35 (yIdx s)
  | 45 => m16 s
  | 48 => a27 (xIdx s) + a33 (xIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (!(i.val == 20 && s.val == 5))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -1130 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -146 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 11 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 12 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 12 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1424 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 24 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 13 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -36 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (20, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (32, a6, 0, fun _ => 0), (38, a7, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -2476 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a8, (-4), fun _ => 0), (26, a9, 0, fun s => 5 * s ^ 2), (2, a10, 6, fun _ => 0), (5, a11, 0, fun _ => 0), (14, a12, 0, fun _ => 0), (20, a13, 0, fun _ => 0), (32, a14, 0, fun _ => 0), (38, a15, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a16, (-6), fun _ => 0), (31, a17, 0, fun s => 3 * s ^ 2), (7, a18, 0, fun s => 8 * s ^ 2), (3, a19, 4, fun _ => 0), (27, a20, 0, fun _ => 0), (43, a21, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 16 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a22, 6, fun _ => 0), (6, a23, 0, fun _ => 0), (13, a24, 0, fun _ => 0), (27, a25, 0, fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun s => 4 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 65 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a28, 6, fun _ => 0), (27, a29, 0, fun _ => 0), (6, a30, 0, fun _ => 0), (20, a31, 0, fun _ => 0), (34, a32, 0, fun _ => 0), (48, a33, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 7 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a34, 0, fun _ => 0), (43, a35, 0, fun s => 6 * s ^ 2), (10, a36, 0, fun _ => 0), (32, a37, 0, fun s => 20 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 167 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a38, (-8), fun s => 16 * s ^ 2), (4, a39, 0, fun _ => 0), (9, a40, 0, fun _ => 0), (24, a41, 0, fun _ => 0), (34, a42, 0, fun s => 8 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 121 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a43, 0, fun _ => 0), (25, a44, 0, fun _ => 0), (38, a45, 0, fun s => 24 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -35 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-6), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (20, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (32, b6, 0, fun _ => 0), (38, b7, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -9 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b8, (-4), fun _ => 0), (26, b9, 0, fun s => 5 * s ^ 2), (2, b10, (-6), fun _ => 0), (5, b11, 0, fun _ => 0), (14, b12, 0, fun _ => 0), (20, b13, 0, fun _ => 0), (32, b14, 0, fun _ => 0), (38, b15, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b16, (-6), fun _ => 0), (31, b17, 0, fun s => 3 * s ^ 2), (7, b18, 2, fun s => 8 * s ^ 2), (3, b19, 4, fun _ => 0), (27, b20, 0, fun _ => 0), (43, b21, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1358 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b22, (-6), fun _ => 0), (6, b23, 0, fun _ => 0), (13, b24, 0, fun _ => 0), (27, b25, 0, fun _ => 0), (34, b26, 0, fun _ => 0), (48, b27, 0, fun s => 3 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1184 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b28, (-6), fun _ => 0), (27, b29, 0, fun _ => 0), (6, b30, 0, fun _ => 0), (20, b31, 0, fun _ => 0), (34, b32, 0, fun _ => 0), (48, b33, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 11 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b34, 0, fun _ => 0), (43, b35, 0, fun s => 6 * s ^ 2), (10, b36, 0, fun _ => 0), (32, b37, 0, fun s => 20 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 4 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b38, 0, fun s => 16 * s ^ 2), (4, b39, 0, fun _ => 0), (9, b40, 0, fun _ => 0), (24, b41, 0, fun _ => 0), (34, b42, 0, fun s => 8 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 18 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b43, 0, fun _ => 0), (25, b44, 0, fun _ => 0), (38, b45, 0, fun s => 24 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 189278 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 267733 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hne_20_5 : q 20 ≠ 5) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 20 && (q i).val == 5)) = true := by
      by_cases hi : i = 20
      · subst hi; have : ((q 20).val == 5) = false := beq_false_of_ne (fun e => hne_20_5 (Fin.ext e)); simp [this]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 457011 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -1130 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -146 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 11 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 12 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 12 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 1424 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 13 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -36 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) - (0) ≤ -2476 := by
    convert chainVal_zero_le_dpList xq sx0 (-2476) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) - (5 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) - (3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx2 16 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_0]; ring
  have hcx_3 : (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) - (4 * Sx q 7 ^ 2) ≤ 65 := by
    convert chainVal_zero_le_dpList xq sx3 65 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) - (0) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx4 7 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) - (6 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 167 := by
    convert chainVal_zero_le_dpList xq sx5 167 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) - (16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 121 := by
    convert chainVal_zero_le_dpList xq sx6 121 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -35 := by
    convert chainVal_zero_le_dpList xq sx7 (-35) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ -9 := by
    convert chainVal_zero_le_dpList yq sy0 (-9) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) - (5 * Sy q 9 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy1 3 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) - (3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 1358 := by
    convert chainVal_zero_le_dpList yq sy2 1358 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_0]; ring
  have hcy_3 : (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) - (3 * Sy q 7 ^ 2) ≤ 1184 := by
    convert chainVal_zero_le_dpList yq sy3 1184 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq41, Yf_42]; ring
  have hcy_4 : (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) - (0) ≤ 11 := by
    convert chainVal_zero_le_dpList yq sy4 11 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) - (6 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy5 4 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 18 := by
    convert chainVal_zero_le_dpList yq sy6 18 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy7 1 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) + (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) + (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) + (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) + (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) + (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) + (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) + (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) + (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) + (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) + (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) + (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) + (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) + (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a10 (xq 2) + b1 (yq 2) + b10 (yq 2)) + (a19 (xq 3) + b19 (yq 3)) + (a39 (xq 4) + b39 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a11 (xq 5) + b0 (yq 5) + b11 (yq 5)) + (a23 (xq 6) + a30 (xq 6) + b23 (yq 6) + b30 (yq 6)) + (a18 (xq 7) + b18 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a8 (xq 8) + b2 (yq 8) + b8 (yq 8)) + (m3 (q 9) + a40 (xq 9) + b40 (yq 9)) + (a36 (xq 10) + b36 (yq 10)) + 0 + (a43 (xq 12) + b43 (yq 12)) + (m4 (q 13) + a24 (xq 13) + a28 (xq 13) + b24 (yq 13) + b28 (yq 13)) + (a3 (xq 14) + a12 (xq 14) + a38 (xq 14) + b3 (yq 14) + b12 (yq 14) + b38 (yq 14)) + (m6 (q 15) + a16 (xq 15) + b16 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + (m12 (q 20) + a4 (xq 20) + a13 (xq 20) + a22 (xq 20) + a31 (xq 20) + b4 (yq 20) + b13 (yq 20) + b22 (yq 20) + b31 (yq 20)) + (m13 (q 21) + a34 (xq 21) + b34 (yq 21)) + (m15 (q 22)) + 0 + (a41 (xq 24) + b41 (yq 24)) + (a44 (xq 25) + b44 (yq 25)) + (m2 (q 26) + a5 (xq 26) + a9 (xq 26) + b5 (yq 26) + b9 (yq 26)) + (m5 (q 27) + a20 (xq 27) + a25 (xq 27) + a29 (xq 27) + b20 (yq 27) + b25 (yq 27) + b29 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a17 (xq 31) + b17 (yq 31)) + (a6 (xq 32) + a14 (xq 32) + a37 (xq 32) + b6 (yq 32) + b14 (yq 32) + b37 (yq 32)) + (m9 (q 33)) + (a26 (xq 34) + a32 (xq 34) + a42 (xq 34) + b26 (yq 34) + b32 (yq 34) + b42 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a7 (xq 38) + a15 (xq 38) + a45 (xq 38) + b7 (yq 38) + b15 (yq 38) + b45 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a21 (xq 43) + a35 (xq 43) + b21 (yq 43) + b35 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a27 (xq 48) + a33 (xq 48) + b27 (yq 48) + b33 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 11 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 12 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 13 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 5 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 4 * Sx q 7 ^ 2 + 6 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 5 * Sy q 9 ^ 2 + 3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 3 * Sy q 7 ^ 2 + 6 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 80 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase g 20 = (0, 5) and g 27 ≠ (0, 2). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 ≠ (0, 2) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 20 = (0, 5) and g 27 = (0, 2). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20
  by_cases h20_5 : g 20 = (0, 5)
  · by_cases h27_2 : g 27 = (0, 2)
    · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20_5 h27_2
    · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20_5 h27_2
  · let q := toPerm g hinj
    have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
    dsimp only; rw [obj_eq_grid g q hq]
    have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
    have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
    have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
    have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
    have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
    have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
    have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
    have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
    have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
    have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
    have hq20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20 := by
      rcases h20 with h | h | h | h | h
      · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h])))))
      · exact Or.inl (Fin.ext (by simp [hq, h]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h])))))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
    have hne_20_5 : q 20 ≠ 5 := fun e => h20_5 (by
      have hv : 7 * (g 20).1.val + (g 20).2.val = 5 := congrArg Fin.val e
      have hlt := (g 20).2.isLt; ext <;> (try simp) <;> omega)
    exact L0.bound q hq11 hq17 hq19 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hq20 hne_20_5

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
