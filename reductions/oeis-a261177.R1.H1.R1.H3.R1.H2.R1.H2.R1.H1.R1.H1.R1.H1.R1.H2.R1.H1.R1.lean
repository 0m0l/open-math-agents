import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1: eliminates g 27 not in (0,2), (0,4) and splits into H1 (g 27 = (0,4)) and H2 (g 27 = (0,2)). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-217133) (-192557) (-184365) (-148620) (-220633) 0 1) (f7 (-61318) (-103563) 0 (-173987) 1071616 (-178030) 0) (f7 1 51945 (-189580) 1084928 (-176172) 1098240 1) (f7 0 (-136331) 1852416 (-181340) (-86347) (-109326) 1) (f7 (-217133) 363238 (-217133) 1 (-47698) (-128139) (-13738)) (f7 1870848 (-217133) (-121067) (-100110) 342663 (-217133) 1889280) (f7 (-217133) 120620 1138176 (-109708) (-217133) 2073600 (-165956))
private def V : Fin 49 → ℤ := f49 (f7 0 913917 674956 615052 674956 921156 0) (f7 903987 555148 396940 353801 396940 555148 920228) (f7 674956 396940 267309 242221 267309 396940 682934) (f7 614838 350253 242221 217133 242221 351205 614838) (f7 682934 396940 267309 242221 267309 396940 686887) (f7 0 560911 396940 352324 396940 555148 0) (f7 0 0 680338 614671 680338 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-108541) (-55436) (-57484) (-55436) (-56460) 0) (f7 (-98611) (-59532) (-87180) (-105993) (-87180) (-59532) (-60556)) (f7 (-55436) (-87180) (-143405) (-180269) (-143405) (-87180) (-63414)) (f7 (-57270) (-102445) (-180269) (-217133) (-180269) (-103397) (-57270)) (f7 (-63414) (-87180) (-143405) (-180269) (-143405) (-87180) (-67367)) (f7 0 (-65295) (-87180) (-104516) (-87180) (-59532) 0) (f7 0 0 (-60818) (-57103) (-60818) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 16384 9216 4096 1024 0 0) (f7 26624 17408 10240 5120 0 (-3072) (-4096)) (f7 29696 20480 13312 6144 1024 (-2048) (-3072)) (f7 34816 25600 16384 9216 4096 1024 0) (f7 41984 30720 21504 14336 9216 6144 5120) (f7 0 37888 28672 21504 16384 13312 0) (f7 0 0 37888 30720 25600 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-3072) 0 3239 (-78777) 0) (f7 0 3072 0 (-2905) 167 9383 (-77848)) (f7 9216 0 (-50081) (-81825) (-50081) (-9216) (-11050)) (f7 381 (-2691) (-81825) (-113569) (-81825) (-20313) 214) (f7 (-8835) (-5763) (-50081) (-11907) (-50081) 381 15741) (f7 0 (-2691) (-5763) (-2691) (-9216) 3072 0) (f7 0 0 (-8454) 381 15741 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 (-65774) 2691 5763 14979 (-73014) 0) (f7 (-381) 8835 5763 (-17146) 5763 14979 (-72085)) (f7 14979 5763 (-3072) (-76062) (-44318) 6144 (-5287)) (f7 5977 3072 (-76062) (-107806) (-76062) (-14550) 5977) (f7 2905 0 (-44318) (-76062) (-44318) 6144 (-9240)) (f7 0 3072 0 (-15670) (-3453) 15360 0) (f7 0 0 3072 6144 15360 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 23901 38914 36042 38914 35753 0) (f7 58725 44367 35753 (-44153) (-21373) 38624 0) (f7 55854 41496 (-90412) 30010 27138 30010 38624) (f7 58725 44367 (-136291) (-177122) (-136291) (-38918) 35753) (f7 67340 7859 38624 (-127290) (-86459) 30010 38624) (f7 0 50452 47239 38624 (-9526) 38624 0) (f7 0 0 61597 52982 50111 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 11486 2872 0 2872 11486 0) (f7 22973 8615 (-113934) (-149002) (-113934) 8325 5743) (f7 25844 11486 2872 (-277877) (-224758) (-290) 2582) (f7 699 20101 11486 (-323757) (-290) (-136400) (-290)) (f7 7523 28716 14358 5743 2582 (-107214) 2582) (f7 0 37330 22973 (-110280) 11197 8325 0) (f7 0 0 11984 28716 25554 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 87635 111354 100400 111354 284243 0) (f7 38483 27696 (-29339) (-57058) (-29339) 209991 299008) (f7 26195 (-55415) (-141026) (-186797) (-141026) 126881 22599) (f7 20480 (-74561) (-181772) (-227542) (-181772) 106782 24862) (f7 16384 (-57249) (-142860) (-188630) (-142860) 125047 16813) (f7 0 16741 (-34530) (-60773) (-34530) 204800 0) (f7 0 0 64417 59225 64417 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-196608) (-159744) (-116307) (-71251) 0 0) (f7 (-245760) (-217088) (-181843) (-144979) (-99923) (-46675) 14765) (f7 (-258048) (-230995) (-202323) (-165459) (-120403) (-67155) (-5715)) (f7 (-263763) (-243283) (-214611) (-177747) (-132691) (-79443) (-18003)) (f7 (-267859) (-247379) (-218707) (-181843) (-136787) (-83539) (-22099)) (f7 0 (-243283) (-214611) (-177747) (-132691) (-79443) 0) (f7 0 0 (-202323) (-165459) (-120403) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 85659 29449 42829 29449 28553 0) (f7 5942 60675 42829 (-109339) (-80932) 10707 (-10300)) (f7 67105 (-81051) (-174726) (-221184) (-174726) 0 3569) (f7 0 31414 14276 (-267761) (-221303) (-84983) 0) (f7 38552 20706 (-170773) (-217231) (-170773) (-55100) 3569) (f7 0 17137 (-77098) (-104028) 0 9999 0) (f7 0 0 9999 6430 9999 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 159074 134090 116245 85081 101968 0) (f7 83900 134090 (-2974) (-29071) (-2974) 84123 87692) (f7 84962 27264 (-101311) (-145459) (-101311) 14363 76985) (f7 73415 2286 (-147888) (-192036) 73415 69846 73415) (f7 111967 94122 (-97357) (-141505) (-97357) 18316 76985) (f7 0 90553 (-3682) (-28303) 73415 83414 0) (f7 0 0 83414 79845 83414 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-185201) 8192 0 0 8192 0) (f7 0 (-33792) 0 8192 0 0 (-191512)) (f7 (-70656) 0 5215 (-11169) 8192 0 (-78634)) (f7 (-52010) 8025 0 8192 0 7073 (-52010)) (f7 (-8192) 0 8192 0 8192 0 (-82587)) (f7 0 (-8192) 0 8192 0 (-33792) 0) (f7 0 0 (-76038) (-51843) (-76038) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 16384 0 (-3072) 8192 (-94137) 0) (f7 0 3072 0 (-8192) 0 8192 (-93208)) (f7 8192 0 (-8192) 0 (-31649) 0 8192) (f7 0 (-7073) 0 8192 (-60321) (-8025) 167) (f7 8192 0 (-8192) 0 (-5215) 0 (-21147)) (f7 0 0 0 (-8192) 0 8192 0) (f7 0 0 0 0 (-8192) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-171984) (-12383) (-47199) (-63583) (-179224) 0) (f7 (-3167) (-12383) (-3167) (-3548) (-3167) (-12383) (-178295)) (f7 0 (-3167) (-4096) 15265 6049 (-3167) (-71561)) (f7 (-9216) 0 0 9216 (-22528) 714 (-46985)) (f7 0 (-3167) 0 5120 (-4096) (-3167) (-75514)) (f7 0 (-12383) (-3167) 929 (-3167) (-12383) 0) (f7 0 0 (-4191) (-46818) (-68965) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-67346) 4191 8287 4191 (-74585) 0) (f7 (-57415) 12383 3167 (-9502) 3167 12383 9216) (f7 4191 3167 4096 (-65345) (-34625) 3167 0) (f7 8502 (-714) (-65345) (-96065) 0 0 9216) (f7 12383 3167 (-34625) (-65345) (-34625) 3167 0) (f7 0 12383 3167 (-6049) 3167 12383 0) (f7 0 0 (-1191) 12764 12383 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 4096 16384 36864 65536 0) (f7 8192 4096 8192 20480 40960 69632 106496) (f7 20480 16384 20480 32768 53248 81920 118784) (f7 40960 36864 40960 53248 73728 102400 139264) (f7 69632 65536 69632 81920 102400 131072 167936) (f7 0 102400 106496 118784 139264 167936 0) (f7 0 0 151552 163840 184320 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 153600 98304 55296 24576 6144 0) (f7 227328 159744 104448 61440 30720 12288 6144) (f7 245760 178176 122880 79872 49152 30720 24576) (f7 276480 208896 153600 110592 79872 61440 55296) (f7 319488 251904 196608 153600 122880 104448 98304) (f7 0 307200 251904 208896 178176 159744 0) (f7 0 0 319488 276480 245760 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-2654) (-5308) (-6455) (-3801) (-1148) 0) (f7 (-2654) (-5308) (-2654) (-5308) (-2654) 0 7961) (f7 (-5308) (-2654) (-137421) (-178460) 0 (-59289) 5308) (f7 (-2654) 0 2654 (-218815) 2654 0 2654) (f7 0 2654 887 2654 0 (-260) (-2914)) (f7 0 5308 3541 (-73981) (-50963) (-2914) 0) (f7 0 0 6195 5735 7701 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 (-2654) (-5308) (-3341) (-3801) (-1148) 0) (f7 7961 0 (-126558) (-161834) (-1148) (-2914) (-260)) (f7 2393 (-122444) 2393 (-260) 1506 (-260) 2393) (f7 (-17856) 2393 (-260) 2393 (-285299) 2393 5047) (f7 (-2914) (-116871) (-228855) 5047 (-227349) (-110358) 7701) (f7 0 (-2914) 5047 7701 (-113174) 7701 0) (f7 0 0 6195 8848 7701 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 (-158577) (-28410) (-50176) (-28410) (-165817) 0) (f7 (-148647) (-33792) (-22528) (-27005) (-17146) (-28410) (-17146)) (f7 (-62464) (-22528) (-11264) 0 (-5882) (-17146) (-28410)) (f7 (-49962) (-23457) (-58273) (-80801) (-58273) (-22742) (-49962)) (f7 (-33792) (-22528) (-35745) 0 (-11264) (-22528) (-33792)) (f7 0 (-43651) (-22528) (-22528) (-22528) (-33792) 0) (f7 0 0 (-67846) (-49795) (-67846) 0 0)
private def m19 : Fin 49 → ℤ := f49 (f7 0 45056 33792 33792 33792 45056 0) (f7 (-15527) 33792 22528 11264 12288 33792 45056) (f7 33792 22528 11264 0 (-37793) 22528 33792) (f7 34006 (-929) (-72609) (-107425) 22528 23457 34721) (f7 28410 12288 (-37793) 0 (-37793) 22528 33792) (f7 0 28410 17146 11264 12288 33792 0) (f7 0 0 28410 38269 28410 0 0)
private def a0 : Fin 7 → ℤ := f7 (-13949) 3248 3953 1378 0 (-586) 119
private def a1 : Fin 7 → ℤ := f7 4420 (-708) 4540 1965 586 0 705
private def a2 : Fin 7 → ℤ := f7 3715 1667 (-381) (-2286) (-4334) (-2286) 0
private def a3 : Fin 7 → ℤ := f7 381 (-1667) (-40579) (-75395) (-106115) (-132739) (-155267)
private def b0 : Fin 7 → ℤ := f7 0 (-586) 0 (-2694) 0 (-22585) 0
private def b1 : Fin 7 → ℤ := f7 (-22058) (-57543) (-22058) (-27062) (-22058) (-44642) (-22058)
private def b2 : Fin 7 → ℤ := f7 6335 4215 2167 4215 2167 4215 6382
private def b3 : Fin 7 → ℤ := f7 (-2167) (-4287) (-35007) (-61631) (-84159) (-102591) (-116927)
private def a4 : Fin 7 → ℤ := f7 0 2048 (-4096) (-7763) (-10883) (-12931) (-10883)
private def a5 : Fin 7 → ℤ := f7 10883 12931 9811 6144 0 (-4096) 0
private def a6 : Fin 7 → ℤ := f7 24576 18432 8192 2048 0 2048 8192
private def b4 : Fin 7 → ℤ := f7 (-2048) 0 (-3715) (-1667) (-1095) 953 3001
private def b5 : Fin 7 → ℤ := f7 (-664) (-2712) (-664) 1384 1956 4004 289
private def b6 : Fin 7 → ℤ := f7 (-151552) (-129024) (-102400) (-71680) (-36864) 2048 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 (-121177) (-84337) (-84337) (-84337) (-84337) (-84337) (-84337)
private def a9 : Fin 7 → ℤ := f7 3842 3842 0 3842 (-1207) (-2512) 3842
private def a10 : Fin 7 → ℤ := f7 80495 80495 80495 73256 80495 80495 80495
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 (-28934) 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 (-44350) (-44350) (-33601) (-33601) 0 0 0
private def b8 : Fin 7 → ℤ := f7 (-61184) (-27583) (-27583) (-27583) (-27583) (-27583) (-27583)
private def b9 : Fin 7 → ℤ := f7 (-52423) (-52423) (-41675) (-41675) (-41675) (-41675) (-41675)
private def b10 : Fin 7 → ℤ := f7 41675 41675 41675 41675 41675 41675 41675
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 4924 2747 970 0 (-1776) (-2747) (-11655)
private def a14 : Fin 7 → ℤ := f7 770 (-1280) (-1977) (-4154) (-5930) (-38525) (-8676)
private def a15 : Fin 7 → ℤ := f7 (-44988) (-46964) (-48941) (-49988) (-50084) (-52060) (-54037)
private def a16 : Fin 7 → ℤ := f7 53108 52060 50084 48107 46535 44559 44464
private def a17 : Fin 7 → ℤ := f7 3548 1572 0 (-1977) (-3953) (-5001) (-5096)
private def a18 : Fin 7 → ℤ := f7 (-833) 5096 1977 2072 1977 0 (-5930)
private def b13 : Fin 7 → ℤ := f7 1603 (-8912) 0 (-2177) 0 (-2070) 107
private def b14 : Fin 7 → ℤ := f7 (-2858) (-3352) (-1977) (-4154) (-1977) (-4046) (-1869)
private def b15 : Fin 7 → ℤ := f7 0 (-1977) 0 (-1977) 0 (-1977) 0
private def b16 : Fin 7 → ℤ := f7 0 (-1977) 0 (-1977) 0 (-1977) 0
private def b17 : Fin 7 → ℤ := f7 0 (-1977) 0 (-1977) 0 (-1977) 0
private def b18 : Fin 7 → ℤ := f7 (-5930) 0 1977 0 1977 0 (-5930)
private def a19 : Fin 7 → ℤ := f7 11312 8658 6305 3651 0 (-3990) (-5572)
private def a20 : Fin 7 → ℤ := f7 6596 3943 292 (-2627) (-5281) (-7935) (-10288)
private def a21 : Fin 7 → ℤ := f7 (-1024) (-1476) 452 1572 452 0 (-9752)
private def a22 : Fin 7 → ℤ := f7 4096 (-1929) (-2268) (-2596) (-10246) (-1929) 0
private def b19 : Fin 7 → ℤ := f7 5007 (-463) 0 (-1969) (-1506) (-3475) (-3012)
private def b20 : Fin 7 → ℤ := f7 8482 6513 6976 5007 5470 0 463
private def b21 : Fin 7 → ℤ := f7 1506 4435 6364 3935 6364 4435 0
private def b22 : Fin 7 → ℤ := f7 (-5470) (-9905) (-11834) (-9405) (-11834) (-9905) (-6976)
private def a23 : Fin 7 → ℤ := f7 (-61723) (-3974) 20769 14410 22602 1217 (-20167)
private def a24 : Fin 7 → ℤ := f7 214 0 (-21671) (-43056) (-64441) (-85825) (-85968)
private def a25 : Fin 7 → ℤ := f7 39245 41293 41079 43127 42913 42770 21385
private def a26 : Fin 7 → ℤ := f7 (-45175) (-52986) (-43341) (-43556) (-41508) (-41722) (-39674)
private def a27 : Fin 7 → ℤ := f7 (-3667) (-1619) (-2000) 214 (-1834) (-143) (-44889)
private def a28 : Fin 7 → ℤ := f7 (-8811) (-9025) (-6977) (-7192) (-11002) (-5358) (-3310)
private def a29 : Fin 7 → ℤ := f7 4929 6977 (-48319) (-99519) (-146623) (-189631) (-228543)
private def b23 : Fin 7 → ℤ := f7 0 (-1334) (-2667) (-4001) (-2667) (-183629) (-4382)
private def b24 : Fin 7 → ℤ := f7 (-1143) (-1524) (-1143) (-762) (-1334) 0 (-1334)
private def b25 : Fin 7 → ℤ := f7 953 1334 0 (-381) 0 381 (-953)
private def b26 : Fin 7 → ℤ := f7 (-762) (-381) 0 (-381) (-1715) (-1334) (-1715)
private def b27 : Fin 7 → ℤ := f7 4572 4953 3620 3239 3620 4001 2667
private def b28 : Fin 7 → ℤ := f7 (-4001) (-5334) (-5715) (-5334) (-5715) (-6287) (-6668)
private def b29 : Fin 7 → ℤ := f7 0 381 (-59011) (-114307) (-165507) (-212611) (-255619)
private def a30 : Fin 7 → ℤ := f7 (-2239) (-1310) (-2239) 0 (-2239) (-214) (-44961)
private def a31 : Fin 7 → ℤ := f7 (-24576) (-22337) (-30529) (-26219) (-24576) (-22337) (-24195)
private def a32 : Fin 7 → ℤ := f7 24195 22337 22337 22552 24576 22337 24576
private def b30 : Fin 7 → ℤ := f7 1857 1857 0 0 0 1857 (-45127)
private def b31 : Fin 7 → ℤ := f7 0 0 (-1857) (-1857) (-1857) 0 0
private def b32 : Fin 7 → ℤ := f7 1857 1857 0 0 0 1857 1857
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a25 (xIdx s) + b25 (yIdx s)
  | 5 => m0 s
  | 6 => a8 (xIdx s) + a15 (xIdx s) + b8 (yIdx s) + b15 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => a5 (xIdx s) + a26 (xIdx s) + b5 (yIdx s) + b26 (yIdx s)
  | 10 => a21 (xIdx s) + b21 (yIdx s)
  | 12 => a30 (xIdx s) + b30 (yIdx s)
  | 13 => m4 s + a9 (xIdx s) + a13 (xIdx s) + b9 (yIdx s) + b13 (yIdx s)
  | 14 => m6 s + a23 (xIdx s) + b23 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => m15 s + a7 (xIdx s) + a16 (xIdx s) + b7 (yIdx s) + b16 (yIdx s)
  | 21 => m16 s + a19 (xIdx s) + b19 (yIdx s)
  | 22 => m18 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a31 (xIdx s) + b31 (yIdx s)
  | 26 => m3 s
  | 27 => m5 s + a10 (xIdx s) + a14 (xIdx s) + b10 (yIdx s) + b14 (yIdx s)
  | 29 => m1 s + m7 s + a6 (xIdx s) + a24 (xIdx s) + b6 (yIdx s) + b24 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a22 (xIdx s) + b22 (yIdx s)
  | 33 => m11 s
  | 34 => a11 (xIdx s) + a17 (xIdx s) + a28 (xIdx s) + b11 (yIdx s) + b17 (yIdx s) + b28 (yIdx s)
  | 37 => m13 s
  | 38 => a32 (xIdx s) + b32 (yIdx s)
  | 39 => m14 s + a3 (xIdx s) + a4 (xIdx s) + a29 (xIdx s) + b3 (yIdx s) + b4 (yIdx s) + b29 (yIdx s)
  | 43 => m17 s + a20 (xIdx s) + b20 (yIdx s)
  | 45 => m19 s
  | 48 => a12 (xIdx s) + a18 (xIdx s) + b12 (yIdx s) + b18 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (!(i.val == 27 && s.val == 2)) && (!(i.val == 27 && s.val == 4))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 256 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -60556 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 768 * ((2 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 717 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 35799 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 1024 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 892 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 79873 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 1024 * ((6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m15 s0 - 1536 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 663 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 2402 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m18 s0 + m19 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 131 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 512 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 205 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(39, a4, 6, fun _ => 0), (9, a5, 0, fun _ => 0), (29, a6, 0, fun s => 512 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 24576 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a7, 6, fun _ => 0), (6, a8, 0, fun _ => 0), (13, a9, 0, fun _ => 0), (27, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a13, 6, fun _ => 0), (27, a14, 0, fun s => 50 * s ^ 2), (6, a15, 0, fun _ => 0), (20, a16, 0, fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun s => 494 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 2751 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a19, 0, fun _ => 0), (43, a20, 0, fun s => 616 * s ^ 2), (10, a21, 0, fun _ => 0), (32, a22, 0, fun s => 1280 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a23, 4, fun _ => 0), (29, a24, 0, fun _ => 0), (4, a25, 6, fun _ => 0), (9, a26, 0, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun _ => 0), (39, a29, 0, fun s => 512 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 22603 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a30, 0, fun _ => 0), (25, a31, 0, fun _ => 0), (38, a32, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 131 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 512 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -22559 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(39, b4, 4, fun _ => 0), (9, b5, 0, fun _ => 0), (29, b6, 0, fun s => 512 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -664 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b7, (-6), fun _ => 0), (6, b8, 0, fun _ => 0), (13, b9, 0, fun _ => 0), (27, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -27583 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b13, (-6), fun _ => 0), (27, b14, 0, fun s => 50 * s ^ 2), (6, b15, 0, fun _ => 0), (20, b16, 0, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 494 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -2065 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b19, 0, fun _ => 0), (43, b20, 0, fun s => 616 * s ^ 2), (10, b21, 0, fun _ => 0), (32, b22, 0, fun s => 1280 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 9 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b23, 6, fun _ => 0), (29, b24, 0, fun _ => 0), (4, b25, 4, fun _ => 0), (9, b26, 0, fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun _ => 0), (39, b29, 0, fun s => 512 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1857 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 8609059 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 20621697 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hal_39 : q 39 = 1 ∨ q 39 = 7) (hne_27_2 : q 27 ≠ 2) (hne_27_4 : q 27 ≠ 4) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases hal_29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases hal_39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 27 && (q i).val == 4)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 4) = false := beq_false_of_ne (fun e => hne_27_4 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 128 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 29230756 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -60556 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 768 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (2 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_41, Yf_35, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 717 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 35799 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 892 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 79873 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : m14 (q 39) - 1024 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hb := b2_20_ok (q 39) (hokS 39 (by decide))
    rw [Sx_20, Sy_20, hq19, Xf_47, Yf_47]; linarith
  have h2d_21 : m15 (q 20) - 1536 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m16 (q 21) + m17 (q 43)) - 663 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 2402 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m18 (q 22) + m19 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (131 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2) ≤ 205 := by
    convert chainVal_zero_le_dpList xq sx0 205 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 39) + a5 (xq 9) + a6 (xq 29)) - (512 * Sx q 10 ^ 2) ≤ 24576 := by
    convert chainVal_zero_le_dpList xq sx1 24576 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_10, hq19, Xf_47]; ring
  have hcx_2 : (a7 (xq 20) + a8 (xq 6) + a9 (xq 13) + a10 (xq 27) + a11 (xq 34) + a12 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq]; ring
  have hcx_3 : (a13 (xq 13) + a14 (xq 27) + a15 (xq 6) + a16 (xq 20) + a17 (xq 34) + a18 (xq 48)) - (50 * Sx q 14 ^ 2 + 494 * Sx q 7 ^ 2) ≤ 2751 := by
    convert chainVal_zero_le_dpList xq sx3 2751 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a19 (xq 21) + a20 (xq 43) + a21 (xq 10) + a22 (xq 32)) - (616 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx4 3 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_5 : (a23 (xq 14) + a24 (xq 29) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34) + a29 (xq 39)) - (512 * Sx q 5 ^ 2) ≤ 22603 := by
    convert chainVal_zero_le_dpList xq sx5 22603 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq44, Xf_47, Xf_41]; ring
  have hcx_6 : (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (131 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2) ≤ -22559 := by
    convert chainVal_zero_le_dpList yq sy0 (-22559) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 39) + b5 (yq 9) + b6 (yq 29)) - (512 * Sy q 10 ^ 2) ≤ -664 := by
    convert chainVal_zero_le_dpList yq sy1 (-664) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_10, hq19, Yf_47]; ring
  have hcy_2 : (b7 (yq 20) + b8 (yq 6) + b9 (yq 13) + b10 (yq 27) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ -27583 := by
    convert chainVal_zero_le_dpList yq sy2 (-27583) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 13) + b14 (yq 27) + b15 (yq 6) + b16 (yq 20) + b17 (yq 34) + b18 (yq 48)) - (50 * Sy q 14 ^ 2 + 494 * Sy q 7 ^ 2) ≤ -2065 := by
    convert chainVal_zero_le_dpList yq sy3 (-2065) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_4 : (b19 (yq 21) + b20 (yq 43) + b21 (yq 10) + b22 (yq 32)) - (616 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2) ≤ 9 := by
    convert chainVal_zero_le_dpList yq sy4 9 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_5 : (b23 (yq 14) + b24 (yq 29) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34) + b29 (yq 39)) - (512 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq44, Yf_47, Yf_41]; ring
  have hcy_6 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ 1857 := by
    convert chainVal_zero_le_dpList yq sy6 1857 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 39)) + (m15 (q 20)) + (m16 (q 21) + m17 (q 43)) + (m18 (q 22) + m19 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 39) + a5 (xq 9) + a6 (xq 29)) + (a7 (xq 20) + a8 (xq 6) + a9 (xq 13) + a10 (xq 27) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 13) + a14 (xq 27) + a15 (xq 6) + a16 (xq 20) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 21) + a20 (xq 43) + a21 (xq 10) + a22 (xq 32)) + (a23 (xq 14) + a24 (xq 29) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34) + a29 (xq 39)) + (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 39) + b5 (yq 9) + b6 (yq 29)) + (b7 (yq 20) + b8 (yq 6) + b9 (yq 13) + b10 (yq 27) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 13) + b14 (yq 27) + b15 (yq 6) + b16 (yq 20) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 21) + b20 (yq 43) + b21 (yq 10) + b22 (yq 32)) + (b23 (yq 14) + b24 (yq 29) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34) + b29 (yq 39)) + (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a25 (xq 4) + b25 (yq 4)) + (m0 (q 5)) + (a8 (xq 6) + a15 (xq 6) + b8 (yq 6) + b15 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (a5 (xq 9) + a26 (xq 9) + b5 (yq 9) + b26 (yq 9)) + (a21 (xq 10) + b21 (yq 10)) + 0 + (a30 (xq 12) + b30 (yq 12)) + (m4 (q 13) + a9 (xq 13) + a13 (xq 13) + b9 (yq 13) + b13 (yq 13)) + (m6 (q 14) + a23 (xq 14) + b23 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (m15 (q 20) + a7 (xq 20) + a16 (xq 20) + b7 (yq 20) + b16 (yq 20)) + (m16 (q 21) + a19 (xq 21) + b19 (yq 21)) + (m18 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a31 (xq 25) + b31 (yq 25)) + (m3 (q 26)) + (m5 (q 27) + a10 (xq 27) + a14 (xq 27) + b10 (yq 27) + b14 (yq 27)) + 0 + (m1 (q 29) + m7 (q 29) + a6 (xq 29) + a24 (xq 29) + b6 (yq 29) + b24 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a22 (xq 32) + b22 (yq 32)) + (m11 (q 33)) + (a11 (xq 34) + a17 (xq 34) + a28 (xq 34) + b11 (yq 34) + b17 (yq 34) + b28 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a32 (xq 38) + b32 (yq 38)) + (m14 (q 39) + a3 (xq 39) + a4 (xq 39) + a29 (xq 39) + b3 (yq 39) + b4 (yq 39) + b29 (yq 39)) + 0 + 0 + 0 + (m17 (q 43) + a20 (xq 43) + b20 (yq 43)) + 0 + (m19 (q 45)) + 0 + 0 + (a12 (xq 48) + a18 (xq 48) + b12 (yq 48) + b18 (yq 48)) = _; abel
  have hbud : (256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 768 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 717 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 892 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 1024 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 1536 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 663 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 131 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 512 * Sx q 10 ^ 2 + 50 * Sx q 14 ^ 2 + 494 * Sx q 7 ^ 2 + 616 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 131 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 512 * Sy q 10 ^ 2 + 50 * Sy q 14 ^ 2 + 494 * Sy q 7 ^ 2 + 616 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 5120 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase g 27 = (0, 4). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (6, 1) → g 17 = (5, 0) →
  (g 29 = (0, 5) ∨ g 29 = (1, 6)) →
  (g 39 = (0, 1) ∨ g 39 = (1, 0)) →
  (g 19 = (5, 6) ∨ g 19 = (6, 5)) →
  g 44 = (5, 6) →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  g 27 = (0, 4) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 27 = (0, 2). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (6, 1) → g 17 = (5, 0) →
  (g 29 = (0, 5) ∨ g 29 = (1, 6)) →
  (g 39 = (0, 1) ∨ g 39 = (1, 0)) →
  (g 19 = (5, 6) ∨ g 19 = (6, 5)) →
  g 44 = (5, 6) →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  g 27 = (0, 2) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 h44 h20
  by_cases h27_4 : g 27 = (0, 4)
  · exact h1 g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 h44 h20 h27_4
  · by_cases h27_2 : g 27 = (0, 2)
    · exact h2 g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 h44 h20 h27_2
    · let q := toPerm g hinj
      have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
      dsimp only; rw [obj_eq_grid g q hq]
      have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
      have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
      have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
      have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
      have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
      have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
      have hq44 : q 44 = 41 := Fin.ext (by simp [hq, h44])
      have hq19_47 : q 19 = 47 := by
        rcases h19 with h | h
        · exact absurd (hinj (h.trans h44.symm)) (by decide)
        · exact Fin.ext (by simp [hq, h])
      have hq29 : q 29 = 5 ∨ q 29 = 13 := by
        rcases h29 with h | h
        · exact Or.inl (Fin.ext (by simp [hq, h]))
        · exact Or.inr (Fin.ext (by simp [hq, h]))
      have hq39 : q 39 = 1 ∨ q 39 = 7 := by
        rcases h39 with h | h
        · exact Or.inl (Fin.ext (by simp [hq, h]))
        · exact Or.inr (Fin.ext (by simp [hq, h]))
      have hq20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20 := by
        rcases h20 with h | h | h | h | h
        · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h])))))
        · exact Or.inl (Fin.ext (by simp [hq, h]))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h])))))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
      have hne_27_4 : q 27 ≠ 4 := fun e => h27_4 (by
        have hv : 7 * (g 27).1.val + (g 27).2.val = 4 := congrArg Fin.val e
        have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
      have hne_27_2 : q 27 ≠ 2 := fun e => h27_2 (by
        have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
        have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
      exact L0.bound q hq11 hq17 hq19_47 hq23 hq35 hq41 hq44 hq47 hq20 hq29 hq39 hne_27_2 hne_27_4

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
