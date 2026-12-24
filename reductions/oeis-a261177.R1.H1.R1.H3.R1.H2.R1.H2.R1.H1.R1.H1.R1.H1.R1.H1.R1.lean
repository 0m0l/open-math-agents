import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Reduction of 7x7 Delacorte H1: pins all 10 outer labels to exact R=52 squares via single-leaf coupled-chain LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-1239) (-1047) (-983) (-703) (-915) 0 (-763)) (f7 (-36) (-438) 968 (-823) 8372 (-934) 1) (f7 724 1 (-993) 8476 (-950) 0 0) (f7 494 (-782) 14472 (-920) (-476) (-424) 0) (f7 (-1239) 2775 (-1239) 981 1 (-571) 4338) (f7 14616 (-1239) (-454) (-130) (-1201) (-1239) 14760) (f7 (-1239) 1380 1687 (-238) (-1239) 16200 (-823))
private def V : Fin 49 → ℤ := f49 (f7 0 6663 4900 4415 4892 6800 0) (f7 6846 3932 2643 2280 2643 3924 6928) (f7 4875 2643 1631 1435 1631 2643 4892) (f7 4385 2279 1435 1239 1435 2280 4384) (f7 4874 2643 1631 1435 1631 2643 4892) (f7 0 3894 2643 2279 2643 3894 6664) (f7 0 0 4913 4367 4906 6668 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-371) (-60) (-59) (-52) (-508) 0) (f7 (-554) (-60) (-223) (-344) (-223) (-52) (-60)) (f7 (-35) (-223) (-663) (-951) (-663) (-223) (-52)) (f7 (-29) (-343) (-951) (-1239) (-951) (-344) (-28)) (f7 (-34) (-223) (-663) (-951) (-663) (-223) (-52)) (f7 0 (-22) (-223) (-343) (-223) (-22) (-372)) (f7 0 0 (-73) (-11) (-66) (-376) 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 128 72 32 8 0 0) (f7 208 136 80 40 16 8 0) (f7 232 160 104 64 40 32 8) (f7 272 200 144 104 80 56 32) (f7 328 256 200 160 136 96 72) (f7 0 328 272 232 192 152 128) (f7 0 0 360 320 264 224 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 1469 1636 1612 1636 1660 0) (f7 1597 1684 1377 1230 1369 1684 1340) (f7 1828 1708 1636 336 1629 1653 1636) (f7 1787 1732 313 0 1605 1629 1612) (f7 1924 1804 649 1653 1629 1653 1636) (f7 0 1578 1797 1088 1225 1570 1460) (f7 0 0 1917 1845 1821 1845 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 89 17 (-7) (-24) 0 0) (f7 (-94) 65 (-914) (-31) (-914) (-24) (-8)) (f7 209 (-874) (-1746) (-55) (-1746) (-874) 16) (f7 281 (-1178) (-2218) (-32) (-56) (-32) (-8)) (f7 352 184 (-1786) (-8) (-1786) (-8) 16) (f7 0 (-282) 136 64 40 (-282) 88) (f7 0 0 256 141 62 184 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 428 302 227 201 227 0) (f7 428 302 176 101 76 101 (-245)) (f7 302 176 101 25 (-1321) (-495) 50) (f7 25 101 (-1650) 0 (-25) 0 25) (f7 201 76 (-1313) (-1691) (-1321) 25 50) (f7 0 94 19 (-694) 19 94 120) (f7 0 0 44 19 44 120 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 96 107 20 107 132 0) (f7 (-124) (-164) 82 (-838) (-19) 6 82) (f7 208 (-616) (-1357) (-1733) (-1365) (-626) 6) (f7 63 (-785) (-69) (-2070) (-120) (-94) (-19)) (f7 107 (-616) (-94) (-1733) (-94) (-626) 6) (f7 0 (-77) (-69) (-94) (-69) 0 25) (f7 0 0 0 (-25) 0 25 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-1458) 35 (-505) 35 (-29) 0) (f7 (-1641) (-346) (-29) 11 (-29) (-339) (-29)) (f7 (-642) (-29) 11 (-53) 11 (-29) (-93)) (f7 (-475) 11 (-117) (-245) (-53) 9 (-55)) (f7 (-640) (-29) 11 (-117) 11 (-29) (-93)) (f7 0 (-309) (-29) 29 (-29) (-93) (-1458)) (f7 0 0 (-680) (-457) (-673) (-157) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 157 93 35 93 157 0) (f7 157 0 29 (-29) 29 7 (-897)) (f7 93 29 (-219) (-443) (-219) 29 93) (f7 55 (-9) (-443) 117 53 (-28) 0) (f7 93 29 (-11) 53 (-11) 29 93) (f7 0 93 29 (-11) 29 93 0) (f7 0 0 (-35) (-15) (-134) (-636) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 8 (-549) (-12) 60 (-1430) 0) (f7 (-1476) (-261) 8 60 8 (-254) (-1558)) (f7 (-525) 8 0 (-144) 0 8 (-542)) (f7 6 32 (-144) 31 (-144) 31 (-374)) (f7 (-523) 8 80 (-144) 0 8 (-542)) (f7 0 (-224) 8 32 8 (-224) (-1293)) (f7 0 0 (-563) 36 (-555) (-1297) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 136 0 (-36) 36 136 0) (f7 (-724) 64 (-8) (-32) (-8) 64 (-806)) (f7 64 (-8) 0 (-544) (-80) (-8) 64) (f7 (-6) (-80) 41 64 (-544) (-32) (-6)) (f7 (-59) (-8) 0 (-544) (-304) (-8) 64) (f7 0 48 (-8) (-80) (-8) 64 136) (f7 0 0 (-60) 12 (-91) (-8) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 (-212) 0) (f7 25 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-25) (-25) (-25) (-25) (-25) 0) (f7 0 (-25) (-25) (-25) (-25) (-25) (-25)) (f7 (-25) (-25) (-25) (-25) (-25) (-25) (-25)) (f7 (-25) (-25) (-25) (-25) (-25) (-25) (-25)) (f7 (-25) (-25) (-25) (-25) (-25) (-25) (-25)) (f7 0 (-25) (-25) (-25) (-25) (-25) (-25)) (f7 0 0 (-25) (-25) (-25) (-25) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 1200 768 432 192 48 0) (f7 1776 1248 816 480 240 96 48) (f7 1920 1392 960 624 384 240 192) (f7 2160 1632 1200 864 624 480 432) (f7 2496 1968 1536 1200 960 816 768) (f7 0 2400 1968 1632 1392 1248 1200) (f7 0 0 2496 2160 1920 1776 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-73) (-49) (-24) 0 24 0) (f7 (-93) (-69) (-73) (-49) (-443) (-137) (-474)) (f7 (-69) (-45) (-49) (-24) (-1051) (-476) (-49)) (f7 (-24) (-674) (-24) 0 (-24) (-662) (-24)) (f7 (-49) (-24) (-49) (-1380) (-1061) (-73) (-68)) (f7 0 (-49) (-73) (-49) (-73) (-98) (-93)) (f7 0 0 (-49) (-73) (-98) (-122) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 73 49 24 0 24 0) (f7 44 49 (-916) (-1158) 24 0 24) (f7 0 24 (-1781) (-2189) 0 (-887) 0) (f7 (-24) 0 (-2230) 0 (-2214) (-1169) (-141)) (f7 0 (-917) (-1783) (-24) 0 (-888) 0) (f7 0 (-49) (-24) 0 24 20 45) (f7 0 0 (-49) (-24) 0 24 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-1045) (-12) (-284) (-88) (-1182) 0) (f7 (-1228) (-88) 0 (-10) 0 (-166) (-1310)) (f7 (-88) 0 (-104) (-280) (-10) 0 (-88)) (f7 (-254) 0 (-280) (-456) (-280) (-9) (-65)) (f7 (-371) 30 88 (-280) (-104) 38 (-50)) (f7 0 (-58) 0 53 0 (-136) (-138)) (f7 0 0 (-411) (-35) (-88) (-1049) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 176 88 35 88 0 0) (f7 138 50 0 (-53) 0 58 146) (f7 43 (-38) 50 0 (-456) (-64) 58) (f7 65 9 97 0 (-728) 0 66) (f7 88 0 10 98 0 0 88) (f7 0 88 0 10 (-64) 88 0) (f7 0 0 88 83 12 (-346) 0)
private def a0 : Fin 7 → ℤ := f7 753 751 753 706 753 652 753
private def a1 : Fin 7 → ℤ := f7 (-187) (-95) (-94) (-141) (-94) (-145) (-94)
private def a2 : Fin 7 → ℤ := f7 16 0 16 0 (-5) 38 59
private def a3 : Fin 7 → ℤ := f7 (-22) 0 (-304) (-576) (-816) (-1024) (-1200)
private def b0 : Fin 7 → ℤ := f7 105 0 90 84 98 0 105
private def b1 : Fin 7 → ℤ := f7 (-68) (-13) 0 (-8) 7 (-3) 15
private def b2 : Fin 7 → ℤ := f7 7 (-24) (-40) (-33) (-32) (-16) 8
private def b3 : Fin 7 → ℤ := f7 40 9 (-231) (-439) (-615) (-759) (-871)
private def a4 : Fin 7 → ℤ := f7 5 24 0 19 (-19) 62 53
private def a5 : Fin 7 → ℤ := f7 5 24 0 19 10 62 53
private def a6 : Fin 7 → ℤ := f7 (-75) (-56) (-91) (-115) (-91) (-19) 0
private def b4 : Fin 7 → ℤ := f7 30 34 0 14 28 42 55
private def b5 : Fin 7 → ℤ := f7 17 20 (-23) 0 (-23) 28 42
private def b6 : Fin 7 → ℤ := f7 (-18) (-42) (-68) (-92) (-68) 4 (-20)
private def a7 : Fin 7 → ℤ := f7 1982 1609 1237 901 657 481 401
private def a8 : Fin 7 → ℤ := f7 373 0 (-373) (-709) (-952) (-1128) (-1208)
private def a9 : Fin 7 → ℤ := f7 (-87) (-56) 0 5 0 (-21) (-104)
private def a10 : Fin 7 → ℤ := f7 424 312 8 (-264) (-504) (-712) (-888)
private def b7 : Fin 7 → ℤ := f7 688 384 176 64 16 32 48
private def b8 : Fin 7 → ℤ := f7 0 16 (-288) (-496) (-608) (-656) (-640)
private def b9 : Fin 7 → ℤ := f7 (-496) (-480) (-432) (-384) (-336) (-352) (-494)
private def b10 : Fin 7 → ℤ := f7 (-960) (-752) (-512) (-240) 64 400 448
private def a11 : Fin 7 → ℤ := f7 0 (-112) 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 (-40) 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 510 510 510 510 796 796 796
private def b12 : Fin 7 → ℤ := f7 (-346) (-60) (-60) (-60) (-60) (-60) (-345)
private def b13 : Fin 7 → ℤ := f7 (-1527) (-1360) (-1359) (-1383) (-1352) (-1352) (-1352)
private def b14 : Fin 7 → ℤ := f7 1412 1412 1412 1245 1412 1412 1412
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 (-19) 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 144 0 144 144 144 144 (-41)
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-100)
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-316) 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-47) (-24) 0 16 9 3 27
private def a24 : Fin 7 → ℤ := f7 12 6 (-1) 15 0 62 86
private def a25 : Fin 7 → ℤ := f7 (-103) (-63) (-40) (-33) (-40) (-62) (-84)
private def a26 : Fin 7 → ℤ := f7 16 (-7) (-13) (-7) 0 24 64
private def b17 : Fin 7 → ℤ := f7 21 14 23 (-26) (-8) 0 (-7)
private def b18 : Fin 7 → ℤ := f7 27 36 29 5 13 7 15
private def b19 : Fin 7 → ℤ := f7 (-23) 1 24 30 24 0 (-22)
private def b20 : Fin 7 → ℤ := f7 (-22) (-46) (-68) (-74) (-68) (-46) (-22)
private def a27 : Fin 7 → ℤ := f7 0 (-168) 112 65 113 (-130) (-14)
private def a28 : Fin 7 → ℤ := f7 (-130) (-177) (-257) (-304) (-384) (-431) (-383)
private def a29 : Fin 7 → ℤ := f7 300 220 174 94 47 0 48
private def a30 : Fin 7 → ℤ := f7 (-22) (-6) (-21) (-5) (-27) (-4) (-18)
private def a31 : Fin 7 → ℤ := f7 15 0 16 1 17 2 18
private def a32 : Fin 7 → ℤ := f7 (-20) (-4) (-19) (-34) (-18) (-32) (-16)
private def a33 : Fin 7 → ℤ := f7 (-15) 1 (-20) 2 (-12) 4 (-11)
private def a34 : Fin 7 → ℤ := f7 (-4076) (-4118) (-4075) (-4090) (-4074) (-4088) (-4072)
private def a35 : Fin 7 → ℤ := f7 4063 4079 3327 2607 1919 1263 639
private def b21 : Fin 7 → ℤ := f7 (-70) 25 17 0 32 127 75
private def b22 : Fin 7 → ℤ := f7 (-308) (-325) (-332) (-238) (-143) (-25) (-42)
private def b23 : Fin 7 → ℤ := f7 288 383 264 272 367 485 580
private def b24 : Fin 7 → ℤ := f7 (-404) 2 1 1 0 0 (-1)
private def b25 : Fin 7 → ℤ := f7 (-362) (-363) (-362) (-363) (-363) (-364) (-364)
private def b26 : Fin 7 → ℤ := f7 0 0 (-1) (-1) (-1) (-2) (-1)
private def b27 : Fin 7 → ℤ := f7 0 0 (-1) (-1) (-9) (-1) (-406)
private def b28 : Fin 7 → ℤ := f7 (-57) (-59) (-58) (-59) (-59) (-60) (-60)
private def b29 : Fin 7 → ℤ := f7 64 (-48) (-864) (-1648) (-2400) (-3120) (-3808)
private def a36 : Fin 7 → ℤ := f7 8 14 0 6 0 44 (-372)
private def a37 : Fin 7 → ℤ := f7 8 14 0 6 0 44 38
private def a38 : Fin 7 → ℤ := f7 (-44) (-49) (-52) (-58) (-52) (-19) (-14)
private def b30 : Fin 7 → ℤ := f7 (-8) 10 (-16) 0 (-16) 9 (-7)
private def b31 : Fin 7 → ℤ := f7 10 26 0 16 2 26 11
private def b32 : Fin 7 → ℤ := f7 16 0 6 (-10) 8 0 16
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b24 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b25 (yIdx s)
  | 10 => a25 (xIdx s) + b19 (yIdx s)
  | 12 => a36 (xIdx s) + b30 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s)
  | 14 => a27 (xIdx s) + b21 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b26 (yIdx s)
  | 20 => m12 s + a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s)
  | 21 => m13 s + a23 (xIdx s) + b17 (yIdx s)
  | 22 => m15 s
  | 24 => a33 (xIdx s) + b27 (yIdx s)
  | 25 => a37 (xIdx s) + b31 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b22 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b20 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b28 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b32 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b29 (yIdx s)
  | 43 => m14 s + a24 (xIdx s) + b18 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b23 (yIdx s)
  | 45 => m16 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (if i.val == 19 then R s == 52 && s.val != 41 && s.val != 47 else true) && (if i.val == 44 then R s == 52 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 2 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -60 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1605 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 6 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 21 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 12 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 6 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -48 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 666 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 25 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 8 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1162 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun _ => 0), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 144 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 3 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 10 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 14 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 8 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 4 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 2 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 12 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 132 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 2, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 6 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 35 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 8 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun _ => 0), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 796 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b17, 0, fun _ => 0), (43, b18, 0, fun s => 3 * s ^ 2), (10, b19, 0, fun _ => 0), (32, b20, 0, fun s => 10 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 6 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b21, 0, fun _ => 0), (29, b22, 0, fun _ => 0), (44, b23, 0, fun s => 8 * s ^ 2), (4, b24, 0, fun _ => 0), (9, b25, 0, fun _ => 0), (19, b26, 0, fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun _ => 0), (39, b29, 0, fun s => 4 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 12 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 27 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 66969 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 156673 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (h29 : q 29 = 5 ∨ q 29 = 13) (h39 : q 39 = 1 ∨ q 39 = 7) (hR19 : R (q 19) = 52) (hR44 : R (q 44) = 52) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h19n1 : q 19 ≠ 41) (h19n2 : q 19 ≠ 47) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h2 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases h39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h3 : (if i.val == 19 then R (q i) == 52 && (q i).val != 41 && (q i).val != 47 else true) = true := by
      by_cases hi : i = 19
      · subst hi
        have hn1 : ((q 19).val != 41) = true := bne_iff_ne.mpr (fun e => h19n1 (Fin.ext e))
        have hn2 : ((q 19).val != 47) = true := bne_iff_ne.mpr (fun e => h19n2 (Fin.ext e))
        simp [hR19, hn1, hn2]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h4 : (if i.val == 44 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [h1, h2, h3, h4, h5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 223642 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -60 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 1605 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 21 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 6 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -48 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ 666 := by
    convert chainVal_zero_le_dpList xq sx0 666 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (6 * Sx q 9 ^ 2) ≤ 25 := by
    convert chainVal_zero_le_dpList xq sx1 25 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_43, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 1162 := by
    convert chainVal_zero_le_dpList xq sx2 1162 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (0) ≤ 144 := by
    convert chainVal_zero_le_dpList xq sx4 144 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (3 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList xq sx5 14 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx6 2 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 132 := by
    convert chainVal_zero_le_dpList yq sy0 132 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (6 * Sy q 9 ^ 2) ≤ 35 := by
    convert chainVal_zero_le_dpList yq sy1 35 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_43, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (0) ≤ 796 := by
    convert chainVal_zero_le_dpList yq sy3 796 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_5 : (b17 (yq 21) + b18 (yq 43) + b19 (yq 10) + b20 (yq 32)) - (3 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy5 6 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b21 (yq 14) + b22 (yq 29) + b23 (yq 44) + b24 (yq 4) + b25 (yq 9) + b26 (yq 19) + b27 (yq 24) + b28 (yq 34) + b29 (yq 39)) - (8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ 27 := by
    convert chainVal_zero_le_dpList yq sy7 27 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 21) + b18 (yq 43) + b19 (yq 10) + b20 (yq 32)) + (b21 (yq 14) + b22 (yq 29) + b23 (yq 44) + b24 (yq 4) + b25 (yq 9) + b26 (yq 19) + b27 (yq 24) + b28 (yq 34) + b29 (yq 39)) + (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b24 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b25 (yq 9)) + (a25 (xq 10) + b19 (yq 10)) + 0 + (a36 (xq 12) + b30 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13)) + (a27 (xq 14) + b21 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b26 (yq 19)) + (m12 (q 20) + a11 (xq 20) + a20 (xq 20) + b11 (yq 20)) + (m13 (q 21) + a23 (xq 21) + b17 (yq 21)) + (m15 (q 22)) + 0 + (a33 (xq 24) + b27 (yq 24)) + (a37 (xq 25) + b31 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b22 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b20 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b28 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b32 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b29 (yq 39)) + 0 + 0 + 0 + (m14 (q 43) + a24 (xq 43) + b18 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b23 (yq 44)) + (m16 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48)) = _; abel
  have hbud : (2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 6 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 6 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 3 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 6 * Sy q 9 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 3 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 40 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-405) (-213) (-149) 131 (-236) 0 12) (f7 0 391 1 (-44) 8372 1 1) (f7 767 1790 (-84) 8476 (-95) 1 0) (f7 0 52 14472 49 377 0 1) (f7 (-405) 4212 (-405) 1179 763 0 0) (f7 14616 (-405) 336 573 6666 (-405) 14760) (f7 (-405) 2182 3474 528 (-405) 16200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 5828 4062 3562 4062 6008 0) (f7 5791 3106 1809 1445 1809 3106 6055) (f7 4056 1809 797 601 797 1809 4074) (f7 3588 1456 601 405 601 1459 3577) (f7 4096 1831 797 601 797 1831 4106) (f7 0 3132 1831 1471 1831 3128 5863) (f7 0 0 4126 3611 4120 5842 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 464 778 794 778 284 0) (f7 501 766 611 491 611 766 758) (f7 784 611 171 (-117) 171 611 766) (f7 768 480 (-117) (-405) (-117) 477 779) (f7 744 589 171 (-117) 171 589 734) (f7 0 740 589 465 589 744 429) (f7 0 0 714 745 720 450 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 139 83 43 19 11 0) (f7 219 147 91 51 27 19 0) (f7 243 171 115 75 51 32 8) (f7 283 211 155 115 91 56 32) (f7 339 267 211 171 136 96 72) (f7 0 339 283 243 192 152 128) (f7 0 0 371 320 264 224 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-8) 22 (-8) 22 (-1) 0) (f7 186 69 (-370) (-25) (-370) (-23) 0) (f7 210 (-228) (-952) (-1) 22 (-370) 23) (f7 280 163 93 22 (-1276) (-541) 0) (f7 350 233 (-926) (-1260) (-926) 46 23) (f7 0 66 (-370) (-540) (-370) (-73) (-149)) (f7 0 0 303 233 210 82 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 139 23 46 23 47 0) (f7 189 116 (-849) 22 (-849) 23 0) (f7 51 (-839) 69 46 69 47 70) (f7 34 (-971) (-1997) 69 47 23 47) (f7 350 (-794) (-1641) 94 70 47 70) (f7 0 350 (-849) (-966) 141 117 141) (f7 0 0 351 281 11 234 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 323 189 (-142) 81 108 0) (f7 346 (-233) (-693) (-27) (-700) (-27) 10) (f7 212 77 (-27) (-108) (-135) (-108) (-71)) (f7 (-98) (-4) (-1753) (-2122) (-162) (-838) (-98)) (f7 (-51) (-31) (-1394) (-1763) (-135) (-108) (-71)) (f7 0 (-143) (-600) (-112) (-85) (-27) 0) (f7 0 0 (-58) (-85) (-58) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 978 843 762 736 762 0) (f7 978 843 709 628 601 628 686) (f7 843 149 (-749) (-1096) (-756) (-9) 605) (f7 762 628 (-1097) (-1443) (-1104) 520 578) (f7 736 601 520 (-1064) 520 0 605) (f7 0 628 547 (-164) 547 605 632) (f7 0 0 618 591 618 655 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-104) (-45) (-109) (-738) 0 0) (f7 (-232) (-168) (-104) (-45) (-104) (-64) (-104)) (f7 (-168) (-104) (-64) (-7) (-40) (-104) (-168)) (f7 (-135) (-71) (-7) 185 (-192) (-79) (-127)) (f7 (-71) (-127) (-63) (-7) (-63) (-127) (-63)) (f7 0 (-191) (-127) (-71) (-127) (-191) (-127)) (f7 0 0 (-191) (-53) (-63) (-127) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 291 227 218 138 419 0) (f7 (-331) 355 291 235 291 254 299) (f7 227 291 43 43 107 291 235) (f7 291 235 43 235 43 235 299) (f7 333 269 43 43 43 269 333) (f7 0 228 269 209 269 333 397) (f7 0 0 74 273 209 269 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-1313) (-566) (-406) (-566) (-13) 0) (f7 (-1275) (-85) (-13) 11 (-13) (-290) (-13)) (f7 (-561) (-13) 59 (-165) (-21) (-13) (-578)) (f7 (-36) 36 (-165) 324 (-165) 36 (-421)) (f7 (-601) (-36) (-21) (-165) 36 (-36) (-610)) (f7 0 (-47) (-36) (-15) (-36) (-313) (-1347)) (f7 0 0 (-630) (-455) (-624) (-1326) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-496) 108 26 108 119 0) (f7 (-458) 108 36 (-36) 36 47 0) (f7 0 36 (-260) (-500) (-260) 36 0) (f7 0 (-48) (-500) (-740) (-500) (-36) 36) (f7 85 13 (-260) (-500) (-180) 13 85) (f7 0 85 13 (-62) 13 85 157) (f7 0 0 85 61 0 157 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-181) (-21) (-55) (-21) 14 0) (f7 (-34) (-21) (-417) (-21) (-432) (-137) 14) (f7 0 (-34) (-1011) (-1352) (-1026) (-446) (-21)) (f7 34 0 (-1337) (-21) (-1352) (-21) (-55)) (f7 0 34 (-1012) (-1352) (-1026) (-60) (-94)) (f7 0 0 (-34) (-69) (-34) (-94) (-242)) (f7 0 0 0 (-34) (-69) (-103) 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 103 69 (-187) (-69) 34 0) (f7 128 69 34 69 34 0 34) (f7 89 (-835) 69 (-2154) 0 (-865) 0) (f7 (-159) 21 (-2210) (-2646) 34 0 (-34)) (f7 21 55 (-1788) 55 69 34 0) (f7 0 21 55 (-1201) 55 (-361) 34) (f7 0 0 (-94) 55 (-103) 55 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-88) (-73) (-88) 0 0) (f7 0 (-88) 0 15 0 (-88) 0) (f7 (-88) 0 88 176 (-104) 0 (-405)) (f7 (-107) (-19) (-280) (-456) (-280) (-23) (-280)) (f7 (-79) (-23) 65 (-280) (-104) (-23) (-96)) (f7 0 (-207) (-23) (-34) (-23) (-111) (-184)) (f7 0 0 (-111) (-122) (-451) (-1057) 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 199 111 122 111 199 0) (f7 184 111 4 (-100) 23 111 167) (f7 96 23 (-388) 23 (-65) 4 79) (f7 111 (-112) (-660) (-932) (-660) 19 107) (f7 88 (-19) (-388) (-660) (-388) (-19) 88) (f7 0 88 (-19) (-88) 0 88 0) (f7 0 0 88 73 88 (-286) 0)
private def a0 : Fin 7 → ℤ := f7 25 (-4) 0 (-56) (-32) (-120) (-57)
private def a1 : Fin 7 → ℤ := f7 (-175) (-62) (-58) (-94) (-90) (-119) (-115)
private def a2 : Fin 7 → ℤ := f7 48 26 16 0 (-24) 0 (-1)
private def a3 : Fin 7 → ℤ := f7 16 0 (-304) (-576) (-816) (-1024) (-1200)
private def b0 : Fin 7 → ℤ := f7 (-3) (-17) 0 (-15) 6 (-34) 9
private def b1 : Fin 7 → ℤ := f7 (-10) (-178) (-8) (-45) (-1) (-20) 1
private def b2 : Fin 7 → ℤ := f7 768 740 730 746 730 748 779
private def b3 : Fin 7 → ℤ := f7 (-732) (-754) (-1058) (-1330) (-1570) (-1778) (-1954)
private def a4 : Fin 7 → ℤ := f7 71 58 34 21 0 32 19
private def a5 : Fin 7 → ℤ := f7 39 26 2 (-11) (-24) 0 (-13)
private def a6 : Fin 7 → ℤ := f7 13 0 (-312) (-576) (-792) (-960) (-1080)
private def b4 : Fin 7 → ℤ := f7 (-3) (-2) (-26) (-24) 0 2 26
private def b5 : Fin 7 → ℤ := f7 419 420 389 398 422 424 430
private def b6 : Fin 7 → ℤ := f7 (-1718) (-1550) (-1334) (-1070) (-758) (-398) (-422)
private def a7 : Fin 7 → ℤ := f7 752 448 208 (-64) (-48) 0 16
private def a8 : Fin 7 → ℤ := f7 (-1084) (-1068) (-1372) (-1612) (-1884) (-1836) (-1820)
private def a9 : Fin 7 → ℤ := f7 1084 1228 1116 1100 1084 1068 1060
private def a10 : Fin 7 → ℤ := f7 9 0 (-336) (-640) (-912) (-1152) (-1360)
private def b7 : Fin 7 → ℤ := f7 3390 3096 2888 2741 2661 2645 2629
private def b8 : Fin 7 → ℤ := f7 64 48 (-246) (-454) (-600) (-680) (-696)
private def b9 : Fin 7 → ℤ := f7 (-26) (-32) (-16) 0 (-8) 30 (-18)
private def b10 : Fin 7 → ℤ := f7 (-1376) (-1168) (-928) (-656) (-352) (-16) (-22)
private def a11 : Fin 7 → ℤ := f7 0 42 181 215 546 972 1494
private def a12 : Fin 7 → ℤ := f7 (-303) 0 (-6) (-11) (-17) (-23) (-28)
private def a13 : Fin 7 → ℤ := f7 6 0 (-6) (-11) (-17) (-23) (-228)
private def a14 : Fin 7 → ℤ := f7 6 0 (-6) (-11) (-17) (-23) (-28)
private def a15 : Fin 7 → ℤ := f7 28 23 17 11 6 0 (-6)
private def a16 : Fin 7 → ℤ := f7 0 6 0 (-6) (-11) (-17) (-324)
private def b11 : Fin 7 → ℤ := f7 3354 2826 2394 2058 1818 1636 1626
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 2189 2189 2189 2041 2189 2189 2189
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-301)
private def a17 : Fin 7 → ℤ := f7 1230 1221 1225 1219 1211 1221 1218
private def a18 : Fin 7 → ℤ := f7 1 (-8) (-14) (-152) (-70) (-8) (-11)
private def a19 : Fin 7 → ℤ := f7 6 0 6 0 (-6) 0 (-6)
private def a20 : Fin 7 → ℤ := f7 0 (-79) 0 (-6) (-11) (-6) (-11)
private def a21 : Fin 7 → ℤ := f7 0 (-6) 0 (-6) (-11) (-17) (-11)
private def a22 : Fin 7 → ℤ := f7 (-11) 6 11 6 0 6 (-11)
private def b17 : Fin 7 → ℤ := f7 (-166) (-140) 0 (-2) 0 2 3
private def b18 : Fin 7 → ℤ := f7 3 1 (-1) (-3) (-1) 1 2
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 (-24) 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 (-11) 0 (-10) 0 (-12) (-25)
private def a24 : Fin 7 → ℤ := f7 95 83 0 60 71 61 71
private def a25 : Fin 7 → ℤ := f7 (-16) 19 23 16 0 (-7) (-23)
private def a26 : Fin 7 → ℤ := f7 49 19 26 10 3 (-3) 0
private def b23 : Fin 7 → ℤ := f7 1264 1269 1279 1283 1294 1298 1308
private def b24 : Fin 7 → ℤ := f7 (-19) (-15) (-4) 0 10 15 25
private def b25 : Fin 7 → ℤ := f7 (-25) (-3) 0 5 0 (-7) (-11)
private def b26 : Fin 7 → ℤ := f7 (-5) (-11) (-16) (-17) (-13) (-15) 7
private def a27 : Fin 7 → ℤ := f7 968 487 529 433 489 121 50
private def a28 : Fin 7 → ℤ := f7 225 0 (-214) (-439) (-653) (-856) (-837)
private def a29 : Fin 7 → ℤ := f7 0 (-214) (-439) (-653) (-878) (-1081) (-1061)
private def a30 : Fin 7 → ℤ := f7 (-272) 145 133 132 120 119 (-52)
private def a31 : Fin 7 → ℤ := f7 (-132) (-304) (-145) (-157) (-158) (-171) (-171)
private def a32 : Fin 7 → ℤ := f7 117 105 104 92 91 91 78
private def a33 : Fin 7 → ℤ := f7 (-130) (-131) (-143) (-144) (-156) (-157) (-169)
private def a34 : Fin 7 → ℤ := f7 1018 1006 1005 993 992 980 979
private def a35 : Fin 7 → ℤ := f7 (-887) (-888) (-1704) (-2488) (-3240) (-3960) (-4648)
private def b27 : Fin 7 → ℤ := f7 288 493 697 920 1208 674 582
private def b28 : Fin 7 → ℤ := f7 (-1329) (-1124) (-920) (-715) (-492) (-205) 0
private def b29 : Fin 7 → ℤ := f7 (-1329) (-1124) (-920) (-715) (-492) (-205) 0
private def b30 : Fin 7 → ℤ := f7 (-36) 8 0 7 6 5 4
private def b31 : Fin 7 → ℤ := f7 3 3 2 1 0 (-1) (-2)
private def b32 : Fin 7 → ℤ := f7 (-198) (-199) (-200) (-155) (-156) (-2) (-3)
private def b33 : Fin 7 → ℤ := f7 0 (-1) (-2) (-3) (-3) (-4) (-422)
private def b34 : Fin 7 → ℤ := f7 2 1 0 (-1) (-2) (-3) (-3)
private def b35 : Fin 7 → ℤ := f7 (-4) (-5) (-821) (-1605) (-2357) (-3077) (-3765)
private def a36 : Fin 7 → ℤ := f7 (-501) (-83) (-94) (-96) (-109) (-109) (-111)
private def a37 : Fin 7 → ℤ := f7 0 (-2) (-13) (-26) (-36) (-28) (-41)
private def a38 : Fin 7 → ℤ := f7 74 61 40 48 0 35 25
private def b36 : Fin 7 → ℤ := f7 (-11) 0 (-8) (-2) (-8) 3 10
private def b37 : Fin 7 → ℤ := f7 (-15) 8 0 (-6) 0 11 5
private def b38 : Fin 7 → ℤ := f7 11 5 (-3) 3 (-29) 8 14
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m10 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m12 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m11 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m13 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (if i.val == 19 then s.val == 41 || s.val == 47 else true) && (if i.val == 44 then s.val == 5 || s.val == 13 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 2 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 770 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 5 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 90 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 6 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 546 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 165 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 8 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 5 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -111 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 21 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 8 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun s => 12 * s ^ 2), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun s => 1 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -25 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 1 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1234 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 1 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 10 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 104 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 8 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 4 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 12 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -63 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 10 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 2, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 6 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -3 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 8 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 2646 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun s => 12 * s ^ 2), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3815 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 6 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 1 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 10 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1283 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 8 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 4 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 12 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 15 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 96727 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 121287 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (h29 : q 29 = 5 ∨ q 29 = 13) (h39 : q 39 = 1 ∨ q 39 = 7) (h19 : q 19 = 41 ∨ q 19 = 47) (h44 : q 44 = 5 ∨ q 44 = 13) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h2 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases h39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h3 : (if i.val == 19 then (q i).val == 41 || (q i).val == 47 else true) = true := by
      by_cases hi : i = 19
      · subst hi; rcases h19 with h | h <;> simp [h]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h4 : (if i.val == 44 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 44
      · subst hi; rcases h44 with h | h <;> simp [h]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [h1, h2, h3, h4, h5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 218014 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 770 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 5 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 90 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 546 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 165 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m10 (q 21) + m11 (q 43)) - 8 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 5 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ -111 := by
    convert chainVal_zero_le_dpList xq sx0 (-111) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (6 * Sx q 9 ^ 2) ≤ 21 := by
    convert chainVal_zero_le_dpList xq sx1 21 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_43, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx2 1 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (12 * Sx q 21 ^ 2 + 1 * Sx q 7 ^ 2) ≤ -25 := by
    convert chainVal_zero_le_dpList xq sx3 (-25) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (1 * Sx q 7 ^ 2) ≤ 1234 := by
    convert chainVal_zero_le_dpList xq sx4 1234 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (1 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 104 := by
    convert chainVal_zero_le_dpList xq sx5 104 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ -63 := by
    convert chainVal_zero_le_dpList xq sx7 (-63) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList yq sy0 10 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (6 * Sy q 9 ^ 2) ≤ -3 := by
    convert chainVal_zero_le_dpList yq sy1 (-3) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_43, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 2646 := by
    convert chainVal_zero_le_dpList yq sy2 2646 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 3815 := by
    convert chainVal_zero_le_dpList yq sy3 3815 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy4 6 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (1 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 1283 := by
    convert chainVal_zero_le_dpList yq sy5 1283 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList yq sy7 15 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 21) + m11 (q 43)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m10 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m12 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m11 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m13 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 5 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 8 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 6 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 12 * Sx q 21 ^ 2 + 1 * Sx q 7 ^ 2 + 1 * Sx q 7 ^ 2 + 1 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 6 * Sy q 9 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 12 * Sy q 21 ^ 2 + 1 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 40 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-1478) (-1286) (-1222) (-937) 0 0 (-1048)) (f7 (-273) (-683) 0 228 8372 0 0) (f7 0 1 (-1209) 8476 (-1182) 8580 1) (f7 1 (-945) 14472 (-1254) (-703) (-654) 2) (f7 (-1478) 10244 (-1478) 377 (-286) (-846) 0) (f7 14616 (-1478) (-713) (-387) 9828 (-1478) 14760) (f7 (-1478) 1 8892 (-598) (-1478) 16200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 5137 4626 5134 0 0) (f7 0 4161 2877 2518 2882 4198 7037) (f7 5097 2877 1870 1674 1870 2890 5166) (f7 4610 2518 1674 1478 1674 2545 4664) (f7 5108 2885 1870 1674 1870 2898 5177) (f7 0 4198 2893 2529 2898 4188 0) (f7 0 0 5198 4664 5260 6991 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-198) (-254) (-294) 0 0) (f7 0 (-134) (-206) (-262) (-302) (-326) (-334)) (f7 (-38) (-126) (-198) (-254) (-294) (-318) (-326)) (f7 (-14) (-102) (-174) (-230) (-270) (-294) (-302)) (f7 26 (-62) (-134) (-190) (-230) (-254) (-262)) (f7 0 (-6) (-78) (-134) (-174) (-198) 0) (f7 0 0 (-6) (-62) (-102) (-126) 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 189 117 93 0 0) (f7 0 141 69 45 21 37 (-581)) (f7 189 69 (-3) (-27) (-299) 13 (-8)) (f7 157 45 (-27) (-51) (-35) (-11) 16) (f7 133 61 (-299) (-32) (-11) 5 0) (f7 0 37 13 (-8) 5 48 0) (f7 0 0 37 16 0 (-24) 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 144 120 96 0 0) (f7 0 144 72 48 24 8 (-13)) (f7 192 72 0 (-24) 0 (-16) (-37)) (f7 120 48 (-576) (-48) (-576) 8 (-13)) (f7 96 24 0 (-24) 0 32 (-37)) (f7 0 8 (-16) 8 35 51 0) (f7 0 0 8 (-13) 3 (-565) 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-261) (-181) (-69) 0 0) (f7 0 (-517) (-469) (-389) (-277) (-133) 43) (f7 (-709) (-693) (-645) (-565) (-453) (-309) (-133)) (f7 (-853) (-837) (-789) (-709) (-597) (-453) (-277)) (f7 (-965) (-949) (-901) (-821) (-709) (-565) (-389)) (f7 0 (-1029) (-981) (-901) (-789) (-645) 0) (f7 0 0 (-1029) (-949) (-837) (-693) 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 71 48 71 0 0) (f7 0 116 48 25 48 25 23) (f7 208 94 25 2 25 23 46) (f7 169 116 48 25 23 0 23) (f7 208 185 (-897) (-1235) 46 23 46) (f7 0 300 (-209) 183 114 92 0) (f7 0 0 30 31 (-34) (-168) 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-23) 0 0 0) (f7 0 46 (-23) (-46) (-23) (-25) (-2)) (f7 183 (-564) 0 (-23) (-25) (-48) (-25)) (f7 206 92 (-2076) 0 (-48) (-71) (-48)) (f7 275 160 92 44 (-25) (-48) (-25)) (f7 0 12 (-873) 112 44 (-198) 0) (f7 0 0 (-41) (-40) 158 135 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 2176 2080 2048 0 0) (f7 0 1856 1696 1600 1568 1600 1696) (f7 1664 1440 1280 1184 1152 1184 1280) (f7 1312 1088 928 832 800 832 928) (f7 1024 800 640 544 512 544 640) (f7 0 576 416 320 288 320 0) (f7 0 0 256 160 128 160 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 304 228 203 0 0) (f7 0 304 177 101 76 101 (-39)) (f7 392 228 101 25 0 25 51) (f7 265 139 63 0 (-25) 0 25) (f7 189 63 (-13) (-39) (-51) (-25) 51) (f7 0 37 (-39) (-64) (-39) 37 0) (f7 0 0 (-13) (-39) (-13) 63 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 127 216 191 0 0) (f7 0 292 165 89 64 89 165) (f7 393 216 89 13 (-12) 13 89) (f7 304 (-676) 64 (-12) (-1579) (-12) 64) (f7 228 (-504) 25 0 (-1236) 13 89) (f7 0 76 0 (-25) 0 76 0) (f7 0 0 25 0 25 51 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 3 (-61) 3 0 0) (f7 0 (-19) (-48) 3 (-53) (-117) (-61)) (f7 (-648) (-48) 16 67 3 (-61) (-717)) (f7 (-64) 0 64 128 56 (-8) (-72)) (f7 (-659) (-56) 0 56 (-5) (-69) (-8)) (f7 0 (-397) (-64) (-8) (-69) (-45) 0) (f7 0 0 (-128) (-72) (-811) (-1570) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 133 72 128 0 0) (f7 0 45 69 8 64 120 184) (f7 8 69 0 (-64) 0 56 120) (f7 72 8 (-64) (-3) (-64) 0 64) (f7 125 61 (-3) (-67) (-16) 48 112) (f7 0 117 53 (-3) 48 19 0) (f7 0 0 (-3) 61 (-213) (-685) 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-67) 0 72 0 0) (f7 0 (-67) 5 72 0 (-72) (-1435)) (f7 77 5 24 0 (-8) (-8) (-584)) (f7 5 24 (-48) 24 128 (-3) (-75)) (f7 (-75) (-3) 24 (-16) 56 (-16) (-88)) (f7 0 (-75) (-11) 13 (-16) (-285) 0) (f7 0 0 (-83) (-59) (-88) (-1389) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 88 59 83 0 0) (f7 0 88 16 (-13) 11 75 147) (f7 88 16 (-56) 16 (-24) 3 67) (f7 75 (-56) (-128) (-56) 48 (-24) (-5)) (f7 80 8 (-56) 0 (-24) (-5) (-77)) (f7 0 72 0 (-72) (-5) 67 0) (f7 0 0 (-72) 0 67 139 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-1003) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 (-429) 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-2171) 0 0 0) (f7 0 0 (-2181) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 (-312) 0) (f7 0 0 0 0 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-155) (-333) (-155) 0 0) (f7 0 (-155) (-67) (-85) (-67) (-155) (-1256)) (f7 (-432) (-67) 21 109 21 (-85) (-501)) (f7 (-317) (-85) (-357) 0 (-88) (-112) (-200)) (f7 (-144) (-56) 0 (-88) (-176) (-93) (-181)) (f7 0 (-144) (-88) (-96) (-93) (-181) 0) (f7 0 0 (-144) (-184) (-181) (-1210) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 181 184 144 0 0) (f7 0 181 93 96 88 144 (-355)) (f7 181 93 176 88 0 56 144) (f7 200 (-48) (-608) (-21) (-608) 85 173) (f7 173 67 (-336) (-109) (-336) 67 155) (f7 0 155 67 (-59) 67 155 0) (f7 0 0 155 173 155 (-309) 0)
private def a0 : Fin 7 → ℤ := f7 (-115) (-167) (-125) (-177) (-136) (-289) (-147)
private def a1 : Fin 7 → ℤ := f7 103 123 164 112 153 0 143
private def a2 : Fin 7 → ℤ := f7 64 16 0 3 (-11) 5 32
private def b0 : Fin 7 → ℤ := f7 639 694 762 742 700 704 708
private def b1 : Fin 7 → ℤ := f7 (-65) (-11) 57 37 (-4) 0 4
private def b2 : Fin 7 → ℤ := f7 16 (-32) (-88) (-61) (-85) (-48) (-5)
private def a3 : Fin 7 → ℤ := f7 (-48) 0 144 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 (-113) 0
private def a6 : Fin 7 → ℤ := f7 1140 1127 1140 1044 1140 1140 1140
private def a7 : Fin 7 → ℤ := f7 (-62) (-62) (-62) (-62) (-62) (-62) (-62)
private def a8 : Fin 7 → ℤ := f7 (-1078) (-1078) (-1078) (-1078) (-1078) (-1078) (-1078)
private def b3 : Fin 7 → ℤ := f7 2324 1796 1364 1028 788 500 596
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 (-3) 0
private def b5 : Fin 7 → ℤ := f7 0 (-125) 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 (-304) 0 (-96) 0 (-86) 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 115 109 104 98 94 92 95
private def a10 : Fin 7 → ℤ := f7 5 (-1) (-5) (-12) (-16) (-18) (-15)
private def a11 : Fin 7 → ℤ := f7 5 0 (-5) (-11) (-13) (-16) (-21)
private def a12 : Fin 7 → ℤ := f7 8 5 0 (-5) (-11) (-13) (-16)
private def a13 : Fin 7 → ℤ := f7 16 11 5 3 0 (-5) (-11)
private def a14 : Fin 7 → ℤ := f7 16 21 16 11 8 5 0
private def b9 : Fin 7 → ℤ := f7 (-89) (-5) (-3) (-1) 0 (-2) 4
private def b10 : Fin 7 → ℤ := f7 (-6) (-5) (-3) (-2) 0 (-2) 4
private def b11 : Fin 7 → ℤ := f7 (-275) (-3) (-8) (-8) (-13) (-13) (-19)
private def b12 : Fin 7 → ℤ := f7 8 3 3 (-3) (-3) 0 5
private def b13 : Fin 7 → ℤ := f7 3 (-3) (-5) (-8) (-8) (-5) 0
private def b14 : Fin 7 → ℤ := f7 (-11) 5 0 0 (-5) (-5) (-11)
private def a15 : Fin 7 → ℤ := f7 (-1173) (-1184) (-1160) (-1162) (-1170) (-1178) (-1186)
private def a16 : Fin 7 → ℤ := f7 1156 1148 1140 1132 1124 1122 1146
private def a17 : Fin 7 → ℤ := f7 27 29 27 13 16 19 0
private def a18 : Fin 7 → ℤ := f7 27 8 11 13 0 (-3) 0
private def b15 : Fin 7 → ℤ := f7 1383 1335 1356 1378 1359 1362 1314
private def b16 : Fin 7 → ℤ := f7 48 0 3 (-16) 5 27 (-21)
private def b17 : Fin 7 → ℤ := f7 (-1327) (-1335) (-1343) (-1351) (-1359) (-1362) (-1380)
private def b18 : Fin 7 → ℤ := f7 19 0 (-8) (-11) (-35) (-27) (-35)
private def a19 : Fin 7 → ℤ := f7 197 186 192 (-152) 186 176 181
private def a20 : Fin 7 → ℤ := f7 (-186) (-181) (-192) (-186) (-197) (-192) (-202)
private def a21 : Fin 7 → ℤ := f7 0 (-11) (-5) (-16) (-11) (-21) (-16)
private def a22 : Fin 7 → ℤ := f7 (-11) (-5) (-16) (-11) (-21) (-16) (-27)
private def a23 : Fin 7 → ℤ := f7 48 37 43 32 37 27 32
private def b19 : Fin 7 → ℤ := f7 107 (-438) 5 71 71 0 (-363)
private def b20 : Fin 7 → ℤ := f7 (-957) (-962) (-977) (-977) (-993) (-998) (-1290)
private def b21 : Fin 7 → ℤ := f7 868 852 847 831 826 479 223
private def b22 : Fin 7 → ℤ := f7 123 115 101 101 85 80 64
private def b23 : Fin 7 → ℤ := f7 (-5) (-21) (-53) (-43) (-48) (-64) (-64)
private def a24 : Fin 7 → ℤ := f7 (-1152) (-1158) (-1164) (-1162) (-1168) (-1158) (-1164)
private def a25 : Fin 7 → ℤ := f7 10 4 (-3) 0 (-6) 4 (-3)
private def a26 : Fin 7 → ℤ := f7 0 (-6) (-28) (-10) (-16) (-6) (-12)
private def b24 : Fin 7 → ℤ := f7 25 4 2 0 (-22) (-23) (-45)
private def b25 : Fin 7 → ℤ := f7 17 27 25 4 1 0 (-22)
private def b26 : Fin 7 → ℤ := f7 (-1) (-23) (-25) (-27) (-48) (-50) (-52)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a11 (xIdx s) + b4 (yIdx s) + b11 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a21 (xIdx s) + b21 (yIdx s)
  | 10 => a17 (xIdx s) + b17 (yIdx s)
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 14 => m6 s + a19 (xIdx s) + b19 (yIdx s)
  | 15 => m7 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => a3 (xIdx s) + a12 (xIdx s) + b3 (yIdx s) + b12 (yIdx s)
  | 21 => m13 s + a15 (xIdx s) + b15 (yIdx s)
  | 22 => m15 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m2 s
  | 27 => m5 s + a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | 31 => m8 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a18 (xIdx s) + b18 (yIdx s)
  | 33 => m10 s
  | 34 => a7 (xIdx s) + a13 (xIdx s) + a23 (xIdx s) + b7 (yIdx s) + b13 (yIdx s) + b23 (yIdx s)
  | 37 => m12 s
  | 38 => a26 (xIdx s) + b26 (yIdx s)
  | 43 => m14 s + a16 (xIdx s) + b16 (yIdx s)
  | 45 => m16 s
  | 48 => a8 (xIdx s) + a14 (xIdx s) + b8 (yIdx s) + b14 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 2 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -334 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 4 * ((-8 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -1109 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 5 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 38 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 8 * ((-10 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 6 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 49 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 24 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 12 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -48 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun _ => 0), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 1 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 123 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 1 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 10 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 13 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, (-10), fun _ => 0), (4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 4 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 12 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -1164 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 2, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 730 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 12 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 596 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun _ => 0), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun s => 1 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 14 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun s => 10 * s ^ 2), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 10 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, (-2), fun _ => 0), (4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 4 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 12 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -23 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 90479 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 139478 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i; unfold okP
    by_cases hi : i = 20
    · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
    · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
      simp [this]
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 229957 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -334 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -1109 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_1, Yf_41, Yf_5, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 5 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 38 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_7, Yf_5, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 49 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 0 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ 24 := by
    convert chainVal_zero_le_dpList xq sx0 24 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (12 * Sx q 21 ^ 2) ≤ -48 := by
    convert chainVal_zero_le_dpList xq sx1 (-48) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (1 * Sx q 7 ^ 2) ≤ 123 := by
    convert chainVal_zero_le_dpList xq sx2 123 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (1 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList xq sx3 13 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (4 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_1, Xf_7]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ -1164 := by
    convert chainVal_zero_le_dpList xq sx5 (-1164) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 730 := by
    convert chainVal_zero_le_dpList yq sy0 730 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 596 := by
    convert chainVal_zero_le_dpList yq sy1 596 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (1 * Sy q 7 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList yq sy2 14 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (4 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_1, Yf_7]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ -23 := by
    convert chainVal_zero_le_dpList yq sy5 (-23) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_1, Yf_41, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (m6 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m13 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m15 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m10 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 5 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 12 * Sx q 21 ^ 2 + 1 * Sx q 7 ^ 2 + 1 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 12 * Sy q 21 ^ 2 + 1 * Sy q 7 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 104 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-18591) (-15519) (-14495) (-9990) 1 0 0) (f7 302 (-10131) 1 (-11183) 133952 (-13693) 1) (f7 1 1 (-22590) 135616 (-20030) 137280 0) (f7 (-13527) 0 231552 (-14717) (-7350) 0 1) (f7 (-18591) 163904 (-18591) 1 1 0 18509) (f7 233856 (-18591) 0 1 157248 (-18591) 236160) (f7 (-18591) 23538 142272 (-14219) (-18591) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 77429 68900 77019 106335 0) (f7 0 61394 41030 35317 41030 61531 0) (f7 76882 41030 24863 21727 24863 41030 77190) (f7 68934 35231 21727 18591 21727 35590 69070) (f7 76951 41081 24863 21727 24863 41081 77241) (f7 0 61446 41081 35231 41081 61446 0) (f7 0 0 77241 68985 77633 105431 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 1445 805 421 293 0) (f7 0 2469 1573 933 549 421 0) (f7 4005 2853 1957 1317 933 805 933) (f7 4645 3493 2597 1957 1573 1445 1573) (f7 5541 4389 3493 2853 2469 2341 2469) (f7 0 5541 4645 4005 3621 3493 0) (f7 0 0 6053 5413 5029 4901 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 7822 7438 4153 6585 0) (f7 0 5569 4622 3231 4622 5433 0) (f7 4289 4622 (-523) (-4491) 4750 4622 3982) (f7 5134 3317 (-4491) (-8459) (-4491) 2958 4998) (f7 7054 5902 4750 (-4491) (-523) 5902 5382) (f7 0 5518 5134 3317 4571 7003 0) (f7 0 0 3931 5083 5467 5851 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-6389) (-4964) (-5979) (-3547) 0) (f7 0 (-3931) (-5510) (-5467) (-5083) (-4699) 0) (f7 (-5842) (-5083) (-10655) (-14623) (-6235) (-5083) (-6150)) (f7 (-4998) (-6815) (-14623) (-7003) (-14623) (-5467) (-5134)) (f7 (-5911) (-5561) (-6235) (-14623) (-6235) (-5561) (-5518)) (f7 0 (-4614) (-5561) (-6815) (-5561) (-3982) 0) (f7 0 0 (-4665) (-5049) (-6593) (-13079) 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 11520 13312 15616 18432 0) (f7 0 7424 8704 10496 12800 15616 0) (f7 4352 5120 6400 8192 10496 13312 16640) (f7 2560 3328 4608 6400 8704 11520 14848) (f7 1280 2048 3328 5120 7424 10240 13568) (f7 0 1280 2560 4352 6656 9472 0) (f7 0 0 2304 4096 6400 9216 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 8340 7986 8340 8694 0) (f7 0 9048 3574 7632 3164 8067 0) (f7 11173 2789 (-6884) 7278 6923 7278 8067) (f7 12235 9756 7986 6923 6569 6923 7713) (f7 12590 10111 (-6832) (-12580) 6923 7278 8067) (f7 0 9185 9402 8340 7986 8340 0) (f7 0 0 11173 10111 9756 10111 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 273 (-81) 273 1062 0) (f7 0 (-9) (-81) (-435) (-81) 708 0) (f7 1297 1335 273 (-354) (-27665) (-354) 0) (f7 4169 (-13568) (-32593) (-708) (-33003) (-708) (-354)) (f7 1280 2479 708 (-32951) (-708) (-354) 0) (f7 0 3541 1771 708 (-9033) 708 0) (f7 0 0 3541 346 171 2479 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 3226 (-403) 529 (-1018) 0) (f7 0 3226 1210 (-12890) (-403) 0 0) (f7 4838 (-9521) (-21931) (-27454) (-1613) (-9935) (-431)) (f7 4435 (-12638) (-27710) (-1613) (-27317) (-13410) (-834)) (f7 3226 (-9521) 0 (-1210) (-1613) (-9935) (-431)) (f7 0 (-1715) (-403) (-806) (-1210) (-431) 0) (f7 0 0 0 (-403) 0 (-28) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 561 3657 1363 (-183) 0) (f7 0 (-898) (-9109) 1641 1237 (-1449) 0) (f7 4077 (-8687) 1641 431 28 0 403) (f7 5269 (-11411) (-26483) (-32006) (-375) (-12183) 0) (f7 4060 (-8687) (-21045) 431 28 0 403) (f7 0 1641 (-9092) (-11902) 431 1210 0) (f7 0 0 834 431 834 1613 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-2998) 347 (-2588) (-16353) 0) (f7 0 2668 7481 8351 7481 2532 0) (f7 (-2452) 7481 8505 6047 8095 7481 (-2759)) (f7 313 8454 6047 10553 6047 8351 176) (f7 (-2520) 7430 8095 6047 8095 7430 (-2810)) (f7 0 6406 7430 8095 7430 2617 0) (f7 0 0 (-2810) 262 (-3203) (-15448) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-10229) (-7071) (-6406) (-5382) 0) (f7 0 (-7634) (-7430) (-8095) (-7430) (-6406) 0) (f7 (-6406) (-7430) (-11423) (-15007) (-11423) (-7430) (-9990)) (f7 (-7327) (-8351) (-15007) (-18591) (-15007) (-8454) (-8590)) (f7 (-9751) (-7481) (-11423) (-15007) (-8505) (-7481) (-6457)) (f7 0 (-7686) (-7481) (-8351) (-7481) (-7686) 0) (f7 0 0 (-6457) (-8505) (-10433) (-18071) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 7353 91 7353 6790 0) (f7 0 2156 6201 7327 6201 2020 0) (f7 7302 6201 6201 7353 7353 6201 (-2759)) (f7 6150 6559 7353 8505 7353 6201 5049) (f7 (-2520) 6150 6201 3743 6047 6150 (-2810)) (f7 0 5723 6150 6559 6150 2105 0) (f7 0 0 7259 6 7268 6150 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-7268) (-6116) (-7259) (-15647) 0) (f7 0 (-4998) (-6150) (-7413) (-6150) (-5723) 0) (f7 (-4998) (-6150) (-10911) (-14751) (-6201) (-6150) (-4998)) (f7 (-5049) (-6201) (-7353) (-18591) (-14751) (-7686) (-6150)) (f7 (-5049) (-6201) (-10911) (-14751) (-6201) (-6201) (-7302)) (f7 0 (-5638) (-6201) (-7327) (-6201) (-5049) 0) (f7 0 0 (-7481) (-6201) (-7873) (-6201) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 21006 21179 21156 21731 0) (f7 0 21006 21581 12553 21731 21156 0) (f7 22038 21731 22306 21731 22038 15996 20969) (f7 22613 22038 260 (-4961) 0 20888 20493) (f7 22038 22613 22038 21463 22038 21463 20888) (f7 0 21514 22089 22038 14801 22038 0) (f7 0 0 21514 22089 21514 22089 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-575) 0 575 0) (f7 0 (-524) 51 (-18943) (-575) (-524) 0) (f7 626 51 (-524) 51 (-524) (-14815) (-524)) (f7 1021 626 51 358 (-217) (-524) (-2455)) (f7 545 (-14240) (-28011) (-217) (-792) (-217) (-524)) (f7 0 358 (-217) 358 (-14291) 358 0) (f7 0 0 358 336 508 1083 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-17909) (-12917) (-17499) (-28959) 0) (f7 0 (-13778) (-11270) (-11509) (-11270) (-12678) 0) (f7 (-12678) (-11270) (-12959) (-15775) (-9862) (-11270) (-12678)) (f7 (-15366) (-11133) (-9725) (-8317) (-15775) (-11782) (-13190)) (f7 (-12592) (-11184) (-12959) (-15775) (-9913) (-11321) (-12729)) (f7 0 (-12592) (-11321) (-11423) (-11321) (-12729) 0) (f7 0 0 (-12729) (-12831) (-18113) (-28055) 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 12729 12831 12729 14000 0) (f7 0 12729 11321 11423 11321 12592 0) (f7 12729 10630 4332 (-20) 4332 11184 12592) (f7 13190 8940 (-20) (-4372) 9725 11133 12541) (f7 12678 10578 4332 (-20) 4332 10578 12678) (f7 0 12678 10578 8940 10578 12678 0) (f7 0 0 12678 12917 11466 6133 0)
private def a0 : Fin 7 → ℤ := f7 68 (-262) 51 (-314) 0 (-331) (-17)
private def a1 : Fin 7 → ℤ := f7 399 68 382 (-375) 331 0 314
private def a2 : Fin 7 → ℤ := f7 887 256 0 205 (-68) 205 802
private def b0 : Fin 7 → ℤ := f7 14770 14840 15576 14955 15184 15254 15990
private def b1 : Fin 7 → ℤ := f7 11459 13675 14411 13791 14019 14089 14825
private def b2 : Fin 7 → ℤ := f7 256 0 (-905) (-393) (-768) 631 119
private def a3 : Fin 7 → ℤ := f7 0 (-2057) 1869 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-10860) (-11116) (-11270) (-11474) (-11679) (-11884) (-16338)
private def a5 : Fin 7 → ℤ := f7 614 410 188 0 (-222) (-1357) (-1425)
private def a6 : Fin 7 → ℤ := f7 (-2628) (-2833) (-3038) (-4762) (-3447) (-3652) (-3857)
private def a7 : Fin 7 → ℤ := f7 614 410 205 0 (-205) (-410) (-614)
private def a8 : Fin 7 → ℤ := f7 154 768 614 410 205 0 (-1946)
private def b3 : Fin 7 → ℤ := f7 41953 33761 27002 21780 18196 16148 15329
private def b4 : Fin 7 → ℤ := f7 (-1382) (-1126) (-973) (-819) (-563) (-614) (-5205)
private def b5 : Fin 7 → ℤ := f7 (-290) (-521) 0 273 427 580 836
private def b6 : Fin 7 → ℤ := f7 23879 24033 24186 23000 24596 24750 25006
private def b7 : Fin 7 → ℤ := f7 (-12806) (-12652) (-12498) (-12242) (-12089) (-11935) (-11679)
private def b8 : Fin 7 → ℤ := f7 (-13241) (-12473) (-12319) (-12166) (-11910) (-11961) (-12729)
private def a9 : Fin 7 → ℤ := f7 (-1280) (-2470) (-1161) (-1011) (-802) (-892) (-563)
private def a10 : Fin 7 → ℤ := f7 1190 0 1310 1459 1668 (-2782) 1907
private def a11 : Fin 7 → ℤ := f7 0 179 358 538 717 896 717
private def a12 : Fin 7 → ℤ := f7 (-179) (-358) (-179) (-358) (-179) (-358) (-179)
private def a13 : Fin 7 → ℤ := f7 (-1254) (-1434) (-1254) (-1075) (-896) (-717) (-538)
private def a14 : Fin 7 → ℤ := f7 (-1254) (-358) (-179) 0 179 358 (-2330)
private def b9 : Fin 7 → ℤ := f7 154 235 17 115 0 (-21) 0
private def b10 : Fin 7 → ℤ := f7 149 (-2202) 30 51 30 (-85) 13
private def b11 : Fin 7 → ℤ := f7 (-384) 128 0 (-128) (-410) (-384) (-512)
private def b12 : Fin 7 → ℤ := f7 (-444) (-572) (-700) (-828) (-956) 0 (-128)
private def b13 : Fin 7 → ℤ := f7 256 128 0 (-128) (-256) (-384) (-256)
private def b14 : Fin 7 → ℤ := f7 (-256) 128 0 (-128) (-256) (-384) (-1024)
private def a15 : Fin 7 → ℤ := f7 213 (-139) (-13) 53 0 (-53) (-107)
private def a16 : Fin 7 → ℤ := f7 (-80) (-133) (-187) (-240) (-293) (-347) (-101)
private def a17 : Fin 7 → ℤ := f7 (-5536) (-199) (-191) (-447) (-242) (-251) (-490)
private def a18 : Fin 7 → ℤ := f7 239 0 (-9) 196 (-60) (-51) 154
private def b15 : Fin 7 → ℤ := f7 (-260) (-415) 0 (-155) 260 (-924) 519
private def b16 : Fin 7 → ℤ := f7 (-260) 155 0 415 260 674 519
private def b17 : Fin 7 → ℤ := f7 (-1167) (-817) (-1167) (-916) (-1167) (-1176) (-6176)
private def b18 : Fin 7 → ℤ := f7 566 558 46 558 208 558 467
private def a19 : Fin 7 → ℤ := f7 36875 30202 9091 19945 16481 13904 12487
private def a20 : Fin 7 → ℤ := f7 (-12060) (-11941) (-11958) (-11958) (-11975) (-11856) (-18409)
private def a21 : Fin 7 → ℤ := f7 (-307) (-324) (-205) (-222) (-102) (-119) (-137)
private def a22 : Fin 7 → ℤ := f7 (-119) 0 (-17) (-17) (-34) 85 68
private def a23 : Fin 7 → ℤ := f7 (-102) 17 0 0 (-17) 102 85
private def b19 : Fin 7 → ℤ := f7 4864 2048 512 (-256) 119 1399 3959
private def b20 : Fin 7 → ℤ := f7 (-1223) (-1360) (-1616) (-1616) (-1872) (-1872) (-2128)
private def b21 : Fin 7 → ℤ := f7 1872 1616 1479 1223 (-3897) (-6798) (-10706)
private def b22 : Fin 7 → ℤ := f7 (-5239) 1417 1161 1161 905 905 649
private def b23 : Fin 7 → ℤ := f7 (-512) (-649) (-905) (-905) (-1161) (-1417) (-1417)
private def a24 : Fin 7 → ℤ := f7 102 137 (-205) 0 (-205) 222 (-119)
private def a25 : Fin 7 → ℤ := f7 1508 1542 1200 1405 1200 1627 1149
private def a26 : Fin 7 → ℤ := f7 (-1200) (-1405) (-1200) (-1542) (-1508) (-1320) (-1286)
private def b24 : Fin 7 → ℤ := f7 137 222 (-85) 0 (-85) 85 0
private def b25 : Fin 7 → ℤ := f7 137 222 (-341) 0 (-85) 85 0
private def b26 : Fin 7 → ℤ := f7 0 (-85) (-1075) (-307) (-222) (-222) (-137)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a11 (xIdx s) + b4 (yIdx s) + b11 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a21 (xIdx s) + b21 (yIdx s)
  | 10 => a17 (xIdx s) + b17 (yIdx s)
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 14 => a19 (xIdx s) + b19 (yIdx s)
  | 15 => m6 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 20 => a3 (xIdx s) + a12 (xIdx s) + b3 (yIdx s) + b12 (yIdx s)
  | 21 => m12 s + a15 (xIdx s) + b15 (yIdx s)
  | 22 => m14 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m2 s
  | 27 => m5 s + a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | 31 => m7 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a18 (xIdx s) + b18 (yIdx s)
  | 33 => m9 s
  | 34 => a7 (xIdx s) + a13 (xIdx s) + a23 (xIdx s) + b7 (yIdx s) + b13 (yIdx s) + b23 (yIdx s)
  | 37 => m11 s
  | 38 => a26 (xIdx s) + b26 (yIdx s)
  | 43 => m13 s + a16 (xIdx s) + b16 (yIdx s)
  | 45 => m15 s
  | 48 => a8 (xIdx s) + a14 (xIdx s) + b8 (yIdx s) + b14 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 293 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 96 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 64 * ((-6 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 88 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 7668 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 100 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -349 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 143 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 21520 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 27 * s ^ 2), (7, a2, 0, fun s => 64 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 212 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 192 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun s => 51 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -14305 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun s => 7 * s ^ 2), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 44 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 20 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 1 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 160 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -117 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, (-8), fun s => 128 * s ^ 2), (4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 64 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 192 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 223 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 27 * s ^ 2), (7, b2, 2, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 29903 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 192 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun s => 64 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 15126 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 7 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 17 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun s => 16 * s ^ 2), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 160 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 8 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 0, fun s => 128 * s ^ 2), (4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 64 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 192 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1575818 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2025822 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i; unfold okP
    by_cases hi : i = 20
    · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
    · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
      simp [this]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3601640 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 293 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_13, Xf_1, Yf_41, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 88 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 7668 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 100 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -349 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 143 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 21520 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (27 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ 212 := by
    convert chainVal_zero_le_dpList xq sx0 212 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (192 * Sx q 21 ^ 2 + 51 * Sx q 7 ^ 2) ≤ -14305 := by
    convert chainVal_zero_le_dpList xq sx1 (-14305) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (7 * Sx q 14 ^ 2 + 44 * Sx q 7 ^ 2) ≤ 20 := by
    convert chainVal_zero_le_dpList xq sx2 20 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (1 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ -117 := by
    convert chainVal_zero_le_dpList xq sx3 (-117) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_13, Xf_1, Xf_7]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 223 := by
    convert chainVal_zero_le_dpList xq sx5 223 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (27 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 29903 := by
    convert chainVal_zero_le_dpList yq sy0 29903 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (192 * Sy q 21 ^ 2 + 64 * Sy q 7 ^ 2) ≤ 15126 := by
    convert chainVal_zero_le_dpList yq sy1 15126 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (7 * Sy q 14 ^ 2 + 32 * Sy q 7 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList yq sy2 17 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (16 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy3 8 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_13, Yf_1, Yf_7]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_1, Yf_41, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (a19 (xq 14) + b19 (yq 14)) + (m6 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m12 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m14 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m9 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m13 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m15 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 88 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 100 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 143 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 27 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 192 * Sx q 21 ^ 2 + 51 * Sx q 7 ^ 2 + 7 * Sx q 14 ^ 2 + 44 * Sx q 7 ^ 2 + 1 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 27 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 192 * Sy q 21 ^ 2 + 64 * Sy q 7 ^ 2 + 7 * Sy q 14 ^ 2 + 32 * Sy q 7 ^ 2 + 16 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1664 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-16205) (-14669) (-14157) (-11844) (-14062) 0 0) (f7 (-6499) (-9075) 1 (-13494) 66976 0 (-3737)) (f7 0 1 (-14668) 67808 (-13307) 68640 1) (f7 (-6314) (-13452) 115776 (-19516) 1 (-10329) 1) (f7 (-16205) 81952 (-16205) (-72) (-6565) (-10564) 0) (f7 116928 (-16205) (-10645) (-17738) 78624 (-16205) 118080) (f7 (-16205) 4807 71136 (-7274) (-16205) 129600 (-12996))
private def V : Fin 49 → ℤ := f49 (f7 0 0 45214 41393 45274 0 0) (f7 0 37666 27364 24525 27398 37786 60180) (f7 45154 27364 19341 17773 19341 27484 45632) (f7 41299 24525 17773 16205 17773 24798 41641) (f7 45299 27509 19341 17773 19341 27629 45777) (f7 0 37956 27595 24730 27629 37981 60362) (f7 0 0 46084 41811 46642 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-5786) (-6234) (-6554) 0 0) (f7 0 (-5274) (-5850) (-6298) (-6618) (-6810) (-6874)) (f7 (-4506) (-5210) (-5786) (-6234) (-6554) (-6746) (-6810)) (f7 (-4314) (-5018) (-5594) (-6042) (-6362) (-6554) (-6618)) (f7 (-3994) (-4698) (-5274) (-5722) (-6042) (-6234) (-6298)) (f7 0 (-4250) (-4826) (-5274) (-5594) (-5786) (-5850)) (f7 0 0 (-4250) (-4698) (-5018) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 960 384 192 0 0) (f7 0 576 0 (-1242) (-384) (-294) (-486)) (f7 (-559) 0 (-3162) (-5146) (-576) (-486) (-678)) (f7 (-256) (-465) (-5146) (-7130) (-5146) (-576) (-597)) (f7 (-81) (-657) (-3162) (-768) (-576) (-384) (-405)) (f7 0 (-465) (-657) (-576) (-384) 192 (-5111)) (f7 0 0 (-960) (-768) (-576) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 636 1536 1344 0 0) (f7 0 1344 768 13 768 960 1152) (f7 695 768 (-1907) 0 192 768 849) (f7 998 13 0 (-5875) 0 576 657) (f7 1173 597 (-1907) (-3891) (-1907) 768 849) (f7 0 789 597 576 768 960 384) (f7 0 0 678 486 576 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-700) (-316) 324 0 0) (f7 0 (-2236) (-2108) (-1724) (-1084) (-188) 964) (f7 (-3260) (-3388) (-3260) (-2876) (-2236) (-1340) (-188)) (f7 (-4156) (-4284) (-4156) (-3772) (-3132) (-2236) (-1084)) (f7 (-4796) (-4924) (-4796) (-4412) (-3772) (-2876) (-1724)) (f7 0 (-5308) (-5180) (-4796) (-4156) (-3260) (-2108)) (f7 0 0 (-5308) (-4924) (-4284) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 643 465 643 0 0) (f7 0 715 179 0 179 357 179) (f7 1429 (-2265) (-7387) (-179) (-7327) 179 357) (f7 1608 715 (-9989) (-12597) (-9929) 0 179) (f7 2144 1251 715 (-9850) (-7182) (-2622) 357) (f7 0 977 (-1807) (-3118) 893 715 893) (f7 0 0 181 2323 1787 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-179) 0 0 0) (f7 0 357 (-179) (-9290) (-179) 0 179) (f7 277 536 0 (-17550) (-357) (-465) (-286)) (f7 1608 715 179 (-20921) (-465) (-6963) (-465)) (f7 2144 (-6973) 715 (-17405) (-13969) (-4711) (-286)) (f7 0 2144 (-7161) (-9241) 250 59 250) (f7 0 0 2573 1679 1143 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 17408 16640 16384 0 0) (f7 0 14848 13568 12800 12544 12800 13568) (f7 13312 11520 10240 9472 9216 9472 10240) (f7 10496 8704 7424 6656 6400 6656 7424) (f7 8192 6400 5120 4352 4096 4352 5120) (f7 0 4608 3328 2560 2304 2560 3328) (f7 0 0 2048 1280 1024 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 2927 803 1963 0 0) (f7 0 708 (-3506) 1254 (-2982) 708 917) (f7 2091 1045 418 (-13572) 290 81 290) (f7 1463 418 (-209) (-418) (-209) (-5680) 81) (f7 1254 209 (-10513) (-13427) (-418) (-4165) 290) (f7 0 418 (-209) (-418) (-209) 0 627) (f7 0 0 0 (-209) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 2718 722 1882 0 0) (f7 0 (-325) (-4540) 1045 836 (-35) (-116)) (f7 346 836 (-10739) 0 (-10181) (-3956) 209) (f7 0 (-5607) (-418) (-16286) (-12814) (-209) 0) (f7 1045 (-4246) (-10594) (-836) (-627) 0 209) (f7 0 (-176) (-418) (-627) (-418) 209 418) (f7 0 0 (-81) (-290) (-81) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-4625) (-3396) (-4685) 0 0) (f7 0 (-2261) 265 725 230 0 (-11815)) (f7 (-4565) 265 777 1169 657 145 (-5043)) (f7 119 631 1143 (-1536) (-512) 512 (-3644)) (f7 (-4710) 119 546 (-512) 512 0 (-5188)) (f7 0 (-2551) 34 307 0 (-512) (-11997)) (f7 0 0 (-5495) 589 (-6053) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-1050) (-589) (-77) 0 0) (f7 0 512 0 (-307) (-34) 393 (-5936)) (f7 512 0 (-512) (-3849) (-2057) (-119) (-1468)) (f7 (-495) (-512) (-145) (-5641) (-3849) (-631) (-119)) (f7 367 (-145) (-657) (-3849) (-2057) (-265) (-1613)) (f7 0 0 (-230) (-725) (-265) 247 (-6118)) (f7 0 0 (-1920) (-1007) (-2478) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 119 (-226) (-802) 0 0) (f7 0 (-1033) (-457) (-337) (-491) (-2718) (-11513)) (f7 (-4646) (-457) (-593) 576 0 (-576) (-5124)) (f7 (-3511) (-26) 431 1007 431 (-610) (-3853)) (f7 (-4791) (-602) (-111) (-1745) (-145) (-721) (-5269)) (f7 0 (-1178) (-687) (-145) (-721) (-2913) (-11695)) (f7 0 0 (-1263) (-4023) (-6134) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 1297 721 1263 0 0) (f7 0 1297 721 145 687 1178 1754) (f7 1297 721 145 (-3639) (-1719) 602 (-107)) (f7 1186 145 (-3639) (-5559) (-431) 26 602) (f7 1152 576 0 (-3639) (-1719) 457 (-252)) (f7 0 1067 491 0 457 1033 1609) (f7 0 0 802 226 (-1117) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 3208 3225 3241 0 0) (f7 0 3145 48 3210 107 3210 3194) (f7 3145 3161 3178 3194 3178 3194 3178) (f7 3161 (-1667) (-7745) 3178 3194 3178 3194) (f7 3145 3161 (-4785) 3163 3178 3163 3178) (f7 0 3145 0 3178 59 3178 3194) (f7 0 0 3147 3163 3147 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 31 16 31 0 0) (f7 0 0 (-7476) (-9543) (-7384) 33 49) (f7 0 16 0 16 (-14127) 17 33) (f7 (-16) (-8241) (-16555) 0 16 (-8265) 17) (f7 0 (-16) 0 (-16) (-13982) (-7081) 33) (f7 0 (-31) (-7524) (-31) (-7432) 2 49) (f7 0 0 (-62) (-47) (-31) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 1105 (-1156) 230 0 0) (f7 0 265 969 1105 934 230 849) (f7 (-1941) 969 1673 (-1344) 230 849 145) (f7 (-1062) 832 2231 0 (-1344) 593 (-111)) (f7 (-2086) 823 1527 823 64 704 0) (f7 0 119 823 627 704 0 0) (f7 0 0 (-2871) (-1574) 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-439) (-363) (-559) 0 0) (f7 0 (-439) (-1143) (-2274) (-1404) (-559) 145) (f7 (-439) (-1143) (-4578) (-1263) (-1967) (-1263) (-559)) (f7 (-329) (-2274) (-6754) (-8930) (-6754) (-2547) (-567)) (f7 (-585) (-1289) (-670) (-6754) (-4578) (-1408) (-704)) (f7 0 (-670) (-1374) (-1545) (-1408) (-704) 0) (f7 0 0 (-670) (-841) (-1545) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-436) (-816) 439 0 294 (-303) 158
private def a1 : Fin 7 → ℤ := f7 (-134) 439 742 303 597 0 461
private def a2 : Fin 7 → ℤ := f7 512 128 0 (-17) (-145) (-17) 94
private def b0 : Fin 7 → ℤ := f7 380 (-438) 158 0 (-400) (-558) 38
private def b1 : Fin 7 → ℤ := f7 230 (-588) 9 (-149) (-549) (-997) (-111)
private def b2 : Fin 7 → ℤ := f7 65 (-319) (-507) (-558) (-566) (-438) (-276)
private def a3 : Fin 7 → ℤ := f7 (-509) 0 1079 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-7891) (-5551) (-5623) (-5696) (-5769) (-5841) (-5914)
private def a5 : Fin 7 → ℤ := f7 645 0 500 428 355 (-606) 210
private def a6 : Fin 7 → ℤ := f7 4978 4906 4833 4761 4688 4599 4543
private def a7 : Fin 7 → ℤ := f7 653 580 508 435 363 290 218
private def a8 : Fin 7 → ℤ := f7 (-205) 13 0 (-73) (-145) (-218) (-435)
private def b3 : Fin 7 → ℤ := f7 5157 1006 (-2378) (-4993) (-4818) (-7181) (-6209)
private def b4 : Fin 7 → ℤ := f7 (-1732) 363 435 508 580 653 725
private def b5 : Fin 7 → ℤ := f7 (-363) (-290) (-218) (-145) (-73) 0 73
private def b6 : Fin 7 → ℤ := f7 (-798) (-725) (-653) (-580) (-508) (-2830) (-363)
private def b7 : Fin 7 → ℤ := f7 (-218) (-145) (-73) 0 73 145 218
private def b8 : Fin 7 → ℤ := f7 (-290) (-73) 0 73 145 218 0
private def a9 : Fin 7 → ℤ := f7 13 0 13 0 13 53 40
private def a10 : Fin 7 → ℤ := f7 13 0 13 0 13 53 40
private def a11 : Fin 7 → ℤ := f7 53 107 107 107 107 107 107
private def a12 : Fin 7 → ℤ := f7 (-160) (-107) (-107) (-1120) (-1120) (-1120) (-1120)
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 (-436) (-305) 0 (-152) (-205) (-357) (-277)
private def b10 : Fin 7 → ℤ := f7 760 608 687 535 483 331 410
private def b11 : Fin 7 → ℤ := f7 (-7770) (-7650) (-7735) (-7855) (-7915) (-8060) (-8119)
private def b12 : Fin 7 → ℤ := f7 7398 7305 7253 7134 7253 7134 7287
private def b13 : Fin 7 → ℤ := f7 171 51 (-34) (-128) (-213) (-299) (-179)
private def b14 : Fin 7 → ℤ := f7 145 265 179 60 0 (-145) (-503)
private def a15 : Fin 7 → ℤ := f7 453 182 416 542 271 0 (-271)
private def a16 : Fin 7 → ℤ := f7 453 182 (-89) (-1243) (-234) 0 (-271)
private def a17 : Fin 7 → ℤ := f7 397 431 316 246 176 200 130
private def a18 : Fin 7 → ℤ := f7 230 160 184 114 0 (-70) (-37)
private def b15 : Fin 7 → ℤ := f7 159 (-62) 0 (-84) (-93) (-210) (-216)
private def b16 : Fin 7 → ℤ := f7 369 249 243 126 117 0 95
private def b17 : Fin 7 → ℤ := f7 (-2419) 115 (-61) (-44) (-95) (-66) (-254)
private def b18 : Fin 7 → ℤ := f7 0 (-285) (-159) (-210) (-219) (-369) (-341)
private def a19 : Fin 7 → ℤ := f7 239 205 154 119 68 34 0
private def a20 : Fin 7 → ℤ := f7 0 (-34) (-85) (-119) (-179) (-239) (-3721)
private def a21 : Fin 7 → ℤ := f7 119 (-2867) 34 (-17) (-51) (-85) (-137)
private def a22 : Fin 7 → ℤ := f7 5717 5683 5632 5598 5538 5478 5427
private def a23 : Fin 7 → ℤ := f7 (-5222) (-5700) (-5427) (-5427) (-5427) (-5478) (-5513)
private def b19 : Fin 7 → ℤ := f7 (-2205) (-2282) (-3012) (-2483) (-2546) (-2657) (-5068)
private def b20 : Fin 7 → ℤ := f7 717 606 529 452 341 265 (-2978)
private def b21 : Fin 7 → ℤ := f7 (-452) (-563) (-640) (-751) (-828) (-939) (-1015)
private def b22 : Fin 7 → ℤ := f7 452 375 265 188 77 0 (-111)
private def b23 : Fin 7 → ℤ := f7 452 375 265 188 77 0 (-111)
private def a24 : Fin 7 → ℤ := f7 (-3226) 43 21 0 (-60) (-162) (-183)
private def a25 : Fin 7 → ℤ := f7 (-9850) (-9872) (-9974) (-10081) (-10055) (-10077) (-10462)
private def a26 : Fin 7 → ℤ := f7 9974 9914 9761 9872 9769 9710 9688
private def b24 : Fin 7 → ℤ := f7 (-16819) (-13645) (-13807) (-13687) (-13841) (-13905) (-13884)
private def b25 : Fin 7 → ℤ := f7 174 110 (-44) 43 (-87) 0 (-154)
private def b26 : Fin 7 → ℤ := f7 263 110 (-10) 67 154 0 (-64)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a11 (xIdx s) + b4 (yIdx s) + b11 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a21 (xIdx s) + b21 (yIdx s)
  | 10 => a17 (xIdx s) + b17 (yIdx s)
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 14 => m6 s + a19 (xIdx s) + b19 (yIdx s)
  | 15 => m7 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => a3 (xIdx s) + a12 (xIdx s) + b3 (yIdx s) + b12 (yIdx s)
  | 21 => m13 s + a15 (xIdx s) + b15 (yIdx s)
  | 22 => m15 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m2 s
  | 27 => m5 s + a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | 31 => m8 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a18 (xIdx s) + b18 (yIdx s)
  | 33 => m10 s
  | 34 => a7 (xIdx s) + a13 (xIdx s) + a23 (xIdx s) + b7 (yIdx s) + b13 (yIdx s) + b23 (yIdx s)
  | 37 => m12 s
  | 38 => a26 (xIdx s) + b26 (yIdx s)
  | 43 => m14 s + a16 (xIdx s) + b16 (yIdx s)
  | 45 => m16 s
  | 48 => a8 (xIdx s) + a14 (xIdx s) + b8 (yIdx s) + b14 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -6874 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 48 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 32 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ -5436 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 44 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 48 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 64 * ((-10 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 52 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -191 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 3 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 3197 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -439 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 11 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 735 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 96 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun s => 18 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -455 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun s => 3 * s ^ 2), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 18 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 76 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 543 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, (-10), fun _ => 0), (4, a20, 0, fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -161 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 11 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -531 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 96 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun s => 18 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -6352 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 3 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun s => 29 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 13 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun _ => 0), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, (-2), fun _ => 0), (4, b20, 0, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -2468 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -13577 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 575920 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1286362 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i; unfold okP
    by_cases hi : i = 20
    · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
    · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
      simp [this]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1862282 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -6874 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -5436 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_5, Xf_1, Yf_47, Yf_5, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 44 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 48 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_7, Yf_5, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 52 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -191 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 3 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 3197 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -439 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (11 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 735 := by
    convert chainVal_zero_le_dpList xq sx0 735 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (96 * Sx q 21 ^ 2 + 18 * Sx q 7 ^ 2) ≤ -455 := by
    convert chainVal_zero_le_dpList xq sx1 (-455) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (3 * Sx q 14 ^ 2) ≤ 18 := by
    convert chainVal_zero_le_dpList xq sx2 18 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (76 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 543 := by
    convert chainVal_zero_le_dpList xq sx3 543 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_5, Xf_1, Xf_7]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -161 := by
    convert chainVal_zero_le_dpList xq sx5 (-161) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (11 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ -531 := by
    convert chainVal_zero_le_dpList yq sy0 (-531) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (96 * Sy q 21 ^ 2 + 18 * Sy q 7 ^ 2) ≤ -6352 := by
    convert chainVal_zero_le_dpList yq sy1 (-6352) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (3 * Sy q 14 ^ 2 + 29 * Sy q 7 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList yq sy2 13 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (80 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ -2468 := by
    convert chainVal_zero_le_dpList yq sy4 (-2468) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_5, Yf_1, Yf_7]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -13577 := by
    convert chainVal_zero_le_dpList yq sy5 (-13577) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (m6 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m13 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m15 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m10 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 44 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 52 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 3 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 11 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 96 * Sx q 21 ^ 2 + 18 * Sx q 7 ^ 2 + 3 * Sx q 14 ^ 2 + 76 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 11 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 96 * Sy q 21 ^ 2 + 18 * Sy q 7 ^ 2 + 3 * Sy q 14 ^ 2 + 29 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-6432) (-4896) (-4384) (-2080) (-3872) 0 (-1611)) (f7 3488 800 0 (-3104) 66976 (-3872) 1) (f7 0 10091 (-4832) 67808 (-4576) 68640 0) (f7 7200 (-3424) 115776 0 0 160 19264) (f7 (-6432) 81952 (-6432) 9899 3488 (-608) 5024) (f7 116928 (-6432) 416 2752 78624 (-6432) 118080) (f7 (-6432) 15200 71136 2464 (-6432) 129600 (-3104))
private def V : Fin 49 → ℤ := f49 (f7 0 0 34976 31360 34976 0 0) (f7 48960 27488 17600 14752 17600 27488 50176) (f7 35232 17600 9568 8000 9568 17600 35744) (f7 31616 14752 8000 6432 8000 14752 31616) (f7 35232 17600 9568 8000 9568 17600 35872) (f7 0 27488 17600 14752 17600 27488 0) (f7 0 0 35488 31360 35403 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 4512 4064 3744 0 0) (f7 5728 5024 4448 4000 3680 3488 3424) (f7 5792 5088 4512 4064 3744 3552 3488) (f7 5984 5280 4704 4256 3936 3744 3680) (f7 6304 5600 5024 4576 4256 4064 4000) (f7 0 6048 5472 5024 4704 4512 0) (f7 0 0 6048 5600 5280 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-192) 0 0 0) (f7 (-3584) 128 (-576) (-1344) (-640) 128 (-4800)) (f7 (-512) (-640) (-3264) (-5248) (-3264) (-640) 1536) (f7 (-448) (-640) (-5248) (-7232) 192 1152 2112) (f7 (-256) (-448) (-3264) (-5248) (-3264) (-640) (-1152)) (f7 0 128 320 896 (-640) 2688 0) (f7 0 0 1280 (-192) 2816 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 640 448 640 0 0) (f7 (-192) 768 64 (-704) 0 768 (-4160)) (f7 384 64 (-2624) (-4608) (-2624) 0 (-384)) (f7 192 (-704) (-4608) (-6592) (-4608) (-704) 192) (f7 384 0 (-2624) (-4608) 1408 0 (-512)) (f7 0 768 0 (-704) 0 768 0) (f7 0 0 1920 2496 (-43) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 6784 7424 8320 0 0) (f7 4608 4736 5120 5760 6656 7808 9216) (f7 3200 3328 3712 4352 5248 6400 7808) (f7 2048 2176 2560 3200 4096 5248 6656) (f7 1152 1280 1664 2304 3200 4352 5760) (f7 0 640 1024 1664 2560 3712 0) (f7 0 0 640 1280 2176 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 3349 3179 3349 0 0) (f7 4203 3349 2837 (-939) 0 3221 1472) (f7 4032 3179 (-4992) 2496 2667 2709 2880) (f7 4203 (-1621) (-7723) (-9941) 2709 2539 2709) (f7 4715 (-43) 3349 (-7083) 2880 213 2880) (f7 0 2965 0 (-939) 0 3221 0) (f7 0 0 5397 3819 4245 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 341 171 341 0 0) (f7 1536 683 171 0 (-171) (-1963) 384) (f7 1707 853 341 (-171) (-14144) (-299) (-128)) (f7 2219 1365 512 0 (-16875) (-469) (-299)) (f7 448 (-6891) (-14016) 384 (-128) (-299) (-128)) (f7 0 2731 1749 896 384 (-1579) 0) (f7 0 0 2603 1749 1237 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 4608 6400 8704 0 0) (f7 1280 2048 3328 5120 7424 10240 13568) (f7 512 1280 2560 4352 6656 9472 12800) (f7 256 1024 2304 4096 6400 9216 12544) (f7 512 1280 2560 4352 6656 9472 12800) (f7 0 2048 3328 5120 7424 10240 0) (f7 0 0 4608 6400 8704 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 896 139 811 0 0) (f7 1184 4032 2699 (-6187) (-4747) 491 736) (f7 768 2805 1579 (-13579) (-10859) (-245) 0) (f7 3296 2069 (-13579) 107 (-245) (-491) (-245)) (f7 896 (-4405) 597 (-139) (-10731) (-245) 0) (f7 0 (-107) (-4491) 107 (-139) 0 0) (f7 0 0 597 352 597 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 4416 629 1301 0 0) (f7 4277 4907 3189 (-4757) (-3317) 981 1227) (f7 5013 (-4043) 2453 (-13088) (-10368) 245 491) (f7 3787 2560 (-13088) (-15893) 245 0 245) (f7 3051 1824 (-10155) (-12960) 491 (-4085) 491) (f7 0 384 843 597 843 981 0) (f7 0 0 1088 843 1088 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-320) 192 (-4224) 0 0) (f7 (-10432) (-1920) 192 704 192 (-1920) (-11648)) (f7 (-4480) 192 704 (-576) 704 192 (-4992)) (f7 (-3456) 448 960 1728 1216 704 (-3456)) (f7 (-320) 192 704 (-576) 704 192 (-5120)) (f7 0 (-320) 192 704 192 0 0) (f7 0 0 (-4736) (-3200) 704 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-768) (-192) 320 0 0) (f7 (-4672) 0 (-192) (-704) (-192) 320 832) (f7 320 (-192) (-704) (-4032) (-2240) (-192) (-1536)) (f7 (-768) (-704) (-4032) (-5824) (-4032) (-448) 64) (f7 (-1024) (-192) (-2240) (-1216) (-2240) (-192) (-1664)) (f7 0 320 (-192) (-704) (-192) 320 0) (f7 0 0 320 (-512) 320 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 939 363 (-3200) 0 0) (f7 576 0 576 939 576 (-1152) (-10240)) (f7 (-3456) 576 448 1024 448 576 (-3968)) (f7 (-2560) 704 (-704) (-1856) 1024 1152 (-2560)) (f7 (-3456) 576 1152 (-704) 1152 576 (-4096)) (f7 0 0 576 704 576 (-1152) 0) (f7 0 0 (-3712) 128 512 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-512) (-128) 0 0 0) (f7 576 0 (-576) (-704) (-576) 0 (-5248)) (f7 0 (-576) (-3008) (-4928) (-3008) (-576) 0) (f7 (-640) (-1152) (-4928) (-6848) (-4928) (-704) (-128)) (f7 0 (-576) (-448) (-4928) (-448) (-576) (-1408)) (f7 0 0 (-576) (-939) (-576) 0 0) (f7 0 0 0 (-363) (-939) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-128) 64 0 0 0) (f7 64 (-128) 64 0 (-192) 0 192) (f7 (-128) 64 0 (-192) 0 192 0) (f7 (-320) (-128) (-192) 0 (-192) (-5312) (-576)) (f7 (-128) 64 0 (-192) (-384) (-576) (-768)) (f7 0 (-128) 149 (-43) (-235) (-768) 0) (f7 0 0 (-43) 149 (-43) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 107 (-1600) 107 0 0) (f7 1024 491 (-7808) 107 (-7808) (-2624) 384) (f7 832 640 448 (-18176) (-14720) (-7680) 192) (f7 256 (-9728) (-18048) 448 (-18048) (-9728) 384) (f7 64 (-7424) (-14464) 256 (-14464) (-7424) 192) (f7 0 64 256 (-9472) (-7296) 192 0) (f7 0 0 64 0 192 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-1792) 128 (-1792) 0 0) (f7 (-6848) 0 704 832 704 0 704) (f7 (-2048) 704 0 (-1600) 1408 704 0) (f7 (-128) 576 704 1408 1280 576 (-1408)) (f7 (-2048) 704 1408 2112 1408 704 0) (f7 0 0 704 832 704 0 0) (f7 0 0 (-2304) 128 (-2219) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-128) 0 0 0) (f7 (-2752) 0 (-704) (-1408) (-704) 0 704) (f7 0 (-704) (-4544) (-6720) (-4544) (-1344) 0) (f7 128 (-576) (-6720) (-8896) (-704) (-2240) 128) (f7 0 (-1344) (-4544) (-6720) 0 (-1344) 0) (f7 0 0 (-1344) (-832) (-704) 0 0) (f7 0 0 0 (-128) 0 0 0)
private def a0 : Fin 7 → ℤ := f7 171 (-96) 128 (-139) 0 (-267) (-43)
private def a1 : Fin 7 → ℤ := f7 (-43) (-1248) (-85) (-352) (-213) (-480) (-256)
private def a2 : Fin 7 → ℤ := f7 128 128 0 0 (-128) 0 (-85)
private def b0 : Fin 7 → ℤ := f7 181 (-85) 267 0 352 85 437
private def b1 : Fin 7 → ℤ := f7 (-1568) (-171) 181 (-85) 267 0 352
private def b2 : Fin 7 → ℤ := f7 128 0 128 85 213 256 384
private def a3 : Fin 7 → ℤ := f7 (-384) 0 1024 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 128 128 128 0 0 (-128) (-256)
private def a5 : Fin 7 → ℤ := f7 4149 3637 3893 3893 3765 3637 3509
private def a6 : Fin 7 → ℤ := f7 (-4405) (-4533) (-4661) (-5429) (-4789) (-4917) (-5045)
private def a7 : Fin 7 → ℤ := f7 768 512 512 384 384 256 128
private def a8 : Fin 7 → ℤ := f7 (-1600) 256 128 0 0 (-128) (-512)
private def b3 : Fin 7 → ℤ := f7 22027 17867 14475 12533 11360 10144 9824
private def b4 : Fin 7 → ℤ := f7 (-811) (-64) 0 (-64) 0 (-64) (-2368)
private def b5 : Fin 7 → ℤ := f7 (-747) 0 64 (-384) 64 (-256) 64
private def b6 : Fin 7 → ℤ := f7 0 (-64) 0 (-64) 0 (-64) 0
private def b7 : Fin 7 → ℤ := f7 0 (-320) 0 (-64) 0 (-64) (-256)
private def b8 : Fin 7 → ℤ := f7 (-384) (-64) 0 (-64) 0 (-64) (-256)
private def a9 : Fin 7 → ℤ := f7 21 (-21) (-21) 21 (-21) (-21) 21
private def a10 : Fin 7 → ℤ := f7 43 0 0 43 0 0 43
private def a11 : Fin 7 → ℤ := f7 (-384) (-320) (-256) (-192) (-128) (-64) (-1984)
private def a12 : Fin 7 → ℤ := f7 (-64) 0 (-64) (-4288) (-4224) (-4160) (-4096)
private def a13 : Fin 7 → ℤ := f7 (-128) (-192) (-128) (-64) 0 64 128
private def a14 : Fin 7 → ℤ := f7 (-384) (-64) 0 64 128 192 0
private def b9 : Fin 7 → ℤ := f7 171 (-21) 0 (-21) 0 (-21) 0
private def b10 : Fin 7 → ℤ := f7 85 0 21 0 21 0 21
private def b11 : Fin 7 → ℤ := f7 (-1237) (-1237) (-1237) (-1237) (-1237) (-1237) (-1237)
private def b12 : Fin 7 → ℤ := f7 1152 1152 1152 1152 1152 0 1152
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 768 640 512 384 256 128 0
private def a16 : Fin 7 → ℤ := f7 256 128 0 (-128) (-256) (-384) (-512)
private def a17 : Fin 7 → ℤ := f7 (-256) (-256) (-256) (-256) (-256) (-256) (-512)
private def a18 : Fin 7 → ℤ := f7 256 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 (-2624) 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-256)
private def a19 : Fin 7 → ℤ := f7 (-3840) (-960) 0 (-640) 0 (-2816) (-4352)
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 (-128) 0 (-3008)
private def a21 : Fin 7 → ℤ := f7 3872 3872 3872 2336 3872 3872 3872
private def a22 : Fin 7 → ℤ := f7 (-3872) (-3872) (-3872) (-3872) (-3872) (-3872) (-3872)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 9376 9376 9376 7200 9376 9376 9376
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 (-2752) 256 (-128) 0 (-128) 256 128
private def a25 : Fin 7 → ℤ := f7 128 256 (-128) 0 (-128) 256 128
private def a26 : Fin 7 → ℤ := f7 (-256) (-384) (-512) (-640) (-512) (-384) (-256)
private def b24 : Fin 7 → ℤ := f7 (-3264) 0 (-128) (-256) (-128) 0 (-128)
private def b25 : Fin 7 → ℤ := f7 (-224) 160 32 (-96) 32 160 32
private def b26 : Fin 7 → ℤ := f7 (-32) 96 (-32) (-160) (-32) 96 (-32)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a11 (xIdx s) + b4 (yIdx s) + b11 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a21 (xIdx s) + b21 (yIdx s)
  | 10 => a17 (xIdx s) + b17 (yIdx s)
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 14 => m6 s + a19 (xIdx s) + b19 (yIdx s)
  | 15 => m7 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => a3 (xIdx s) + a12 (xIdx s) + b3 (yIdx s) + b12 (yIdx s)
  | 21 => m13 s + a15 (xIdx s) + b15 (yIdx s)
  | 22 => m15 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m2 s
  | 27 => m5 s + a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | 31 => m8 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a18 (xIdx s) + b18 (yIdx s)
  | 33 => m10 s
  | 34 => a7 (xIdx s) + a13 (xIdx s) + a23 (xIdx s) + b7 (yIdx s) + b13 (yIdx s) + b23 (yIdx s)
  | 37 => m12 s
  | 38 => a26 (xIdx s) + b26 (yIdx s)
  | 43 => m14 s + a16 (xIdx s) + b16 (yIdx s)
  | 45 => m16 s
  | 48 => a8 (xIdx s) + a14 (xIdx s) + b8 (yIdx s) + b14 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 3424 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 48 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 32 * ((-8 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 42 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2928 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 64 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 61 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 624 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 48 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 64 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 2 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -242 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 96 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -512 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun s => 5 * s ^ 2), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 12 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 32 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, 0, fun _ => 0), (4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -128 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 2 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 718 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 96 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 9824 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 5 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -73 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun _ => 0), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 8, fun _ => 0), (4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 9376 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 910380 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 894475 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i; unfold okP
    by_cases hi : i = 20
    · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
    · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
      simp [this]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1804855 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 3424 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_1, Yf_41, Yf_5, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 42 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 2928 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 61 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 624 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 48 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 64 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (2 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -242 := by
    convert chainVal_zero_le_dpList xq sx0 (-242) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (96 * Sx q 21 ^ 2 + 32 * Sx q 7 ^ 2) ≤ -512 := by
    convert chainVal_zero_le_dpList xq sx1 (-512) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (5 * Sx q 14 ^ 2 + 16 * Sx q 7 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx2 12 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (32 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_1, Xf_47]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -128 := by
    convert chainVal_zero_le_dpList xq sx5 (-128) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (2 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 718 := by
    convert chainVal_zero_le_dpList yq sy0 718 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (96 * Sy q 21 ^ 2 + 16 * Sy q 7 ^ 2) ≤ 9824 := by
    convert chainVal_zero_le_dpList yq sy1 9824 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (5 * Sy q 14 ^ 2) ≤ -73 := by
    convert chainVal_zero_le_dpList yq sy2 (-73) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (80 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 9376 := by
    convert chainVal_zero_le_dpList yq sy4 9376 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_1, Yf_47]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_1, Yf_41, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (m6 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m13 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m15 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m10 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 42 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 61 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 48 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 96 * Sx q 21 ^ 2 + 32 * Sx q 7 ^ 2 + 5 * Sx q 14 ^ 2 + 16 * Sx q 7 ^ 2 + 32 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 96 * Sy q 21 ^ 2 + 16 * Sy q 7 ^ 2 + 5 * Sy q 14 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 832 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-3140) (-2756) (-2628) (-2068) (-2780) 0 1) (f7 (-708) (-1315) 0 (-2422) 16744 (-2567) 1) (f7 0 908 (-2627) 16952 (-2643) 17160 0) (f7 1 (-2227) 28944 0 (-1156) (-1555) 1) (f7 (-3140) 20488 (-3140) (-510) (-676) (-1827) (-2970)) (f7 29232 (-3140) (-1491) (-1319) 19656 (-3140) 29520) (f7 (-3140) 2250 17784 (-1107) (-3140) 32400 (-2312))
private def V : Fin 49 → ℤ := f49 (f7 0 0 10356 9394 10356 14172 0) (f7 13816 8420 5948 5236 5948 8420 0) (f7 10372 5948 3924 3532 3924 5948 10503) (f7 9461 5220 3532 3140 3532 5220 9461) (f7 10372 5948 3924 3532 3924 5948 10519) (f7 0 8436 5948 5220 5948 8420 0) (f7 0 0 10356 9388 10356 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-548) (-628) (-676) (-692) 0) (f7 (-276) (-420) (-532) (-612) (-660) (-676) 0) (f7 (-228) (-372) (-484) (-564) (-612) (-628) (-612)) (f7 (-148) (-292) (-404) (-484) (-532) (-548) (-532)) (f7 (-36) (-180) (-292) (-372) (-420) (-436) (-420)) (f7 0 (-36) (-148) (-228) (-276) (-292) 0) (f7 0 0 28 (-52) (-100) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-96) (-86) (-38) 106 0) (f7 (-336) 0 (-192) (-144) (-86) 58 0) (f7 (-106) (-192) (-240) (-1328) (-48) 0 (-307)) (f7 (-154) (-352) (-192) (-144) (-1328) 0 (-154)) (f7 (-106) (-58) (-832) 0 0 (-192) 720) (f7 0 (-16) 134 240 384 0 0) (f7 0 0 (-160) (-80) 720 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 106 154 202 (-1072) 0) (f7 (-716) 240 48 (-128) 48 240 0) (f7 134 48 (-592) (-1088) (-592) 48 586) (f7 86 (-112) (-1088) (-1584) (-1088) (-112) 730) (f7 134 144 192 (-1088) (-592) 624 960) (f7 0 288 48 (-112) 48 240 0) (f7 0 0 80 160 80 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 1440 1664 1952 2304 0) (f7 832 928 1088 1312 1600 1952 0) (f7 544 640 800 1024 1312 1664 2080) (f7 320 416 576 800 1088 1440 1856) (f7 160 256 416 640 928 1280 1696) (f7 0 160 320 544 832 1184 0) (f7 0 0 288 512 800 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 110 85 110 34 0) (f7 287 161 85 25 0 25 0) (f7 312 151 25 (-50) (-76) (-717) (-25)) (f7 155 126 0 (-76) (-2633) (-76) (-50)) (f7 320 (-573) 25 (-50) (-1950) (-50) (-25)) (f7 0 227 (-768) 25 0 25 0) (f7 0 0 227 107 126 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 50 25 50 76 0) (f7 227 101 25 0 (-1811) (-441) 0) (f7 252 126 50 (-25) (-85) (-110) (-85)) (f7 (-440) (-1945) 41 (-5207) (-4417) (-2263) (-110)) (f7 (-80) 193 (-3538) (-9) (-85) (-110) (-85)) (f7 0 268 (-1404) 66 (-9) (-34) 0) (f7 0 0 268 193 117 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 314 772 314 535 0) (f7 430 1188 (-1019) 475 297 7 0) (f7 324 (-747) (-2545) (-3295) (-2545) 59 119) (f7 133 664 (-3254) (-4004) 0 0 59) (f7 340 486 308 (-3279) 119 0 119) (f7 0 427 248 189 (-907) 119 0) (f7 0 0 308 248 308 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 2390 1455 1915 1318 0) (f7 1981 2509 2093 103 1618 1559 0) (f7 1645 574 (-1224) 1618 (-1224) 250 1440) (f7 1454 201 (-1933) (-2683) (-1933) 1321 1381) (f7 2104 1807 1629 (-1958) (-1208) 1381 1440) (f7 0 1748 1570 0 1570 1510 0) (f7 0 0 1629 1570 1629 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-208) (-934) 0 (-3120) 0) (f7 (-2764) (-208) (-80) 32 (-80) (-208) 0) (f7 (-1264) (-80) 48 (-256) 48 (-80) (-1395)) (f7 (-80) 0 128 (-512) (-256) 0 (-1002)) (f7 (-1264) (-80) 0 (-256) 0 (-80) 48) (f7 0 (-208) (-80) 0 (-80) (-128) 0) (f7 0 0 (-208) (-128) (-208) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 208 128 (-128) 336 0) (f7 (-1068) 128 80 0 80 208 0) (f7 (-144) 80 0 (-864) (-416) 80 (-275)) (f7 (-74) (-32) 80 (-1312) (-864) 0 (-74)) (f7 (-144) 80 (-48) (-864) (-48) 80 208) (f7 0 208 80 (-32) 80 208 0) (f7 0 0 0 0 208 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-912) 0 (-912) (-2688) 0) (f7 (-2332) (-336) 96 144 96 (-336) 0) (f7 (-928) 96 240 (-208) 80 96 (-1059)) (f7 (-698) 240 384 720 (-208) 144 (-698)) (f7 (-48) 96 80 (-208) 80 96 (-1075)) (f7 0 (-352) 96 198 96 (-336) 0) (f7 0 0 (-912) (-624) (-912) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 48 (-54) 48 (-1344) 0) (f7 (-988) 48 (-96) (-198) (-96) 48 0) (f7 (-160) (-96) (-688) (-1168) (-688) (-96) 48) (f7 (-122) (-144) (-1168) (-1648) (-1168) (-240) (-96)) (f7 (-160) (-96) (-688) (-1168) (-432) (-96) 48) (f7 0 48 (-96) (-144) (-96) 48 0) (f7 0 0 48 0 48 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-144) 0 75 0) (f7 (-281) 135 67 (-1277) (-925) 7 0) (f7 0 (-896) 135 (-2736) (-2064) 75 7) (f7 67 (-1234) 67 (-3410) (-2738) 7 (-60)) (f7 20 (-876) 0 67 0 (-60) (-128)) (f7 0 135 67 0 67 (-128) 0) (f7 0 0 135 67 135 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-67) 0 (-67) 0 0) (f7 262 67 (-1917) 67 0 (-621) 0) (f7 195 128 67 0 67 0 48) (f7 128 (-2038) (-4118) (-4982) 0 67 0) (f7 60 (-1838) (-3582) (-4446) (-3582) 0 67) (f7 0 60 (-1840) 67 (-1840) (-67) 0) (f7 0 0 60 135 67 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-176) (-470) (-112) (-2272) 0) (f7 (-1916) (-176) 0 (-32) 0 (-240) 0) (f7 (-16) 0 0 352 (-208) 16 (-835)) (f7 (-538) (-16) 512 336 512 106 (-70)) (f7 (-16) 0 176 (-560) 0 0 (-851)) (f7 0 (-176) 0 (-16) 0 (-176) 0) (f7 0 0 (-688) (-138) (-688) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 176 138 176 (-896) 0) (f7 (-540) 176 (-160) 16 (-160) 176 0) (f7 176 (-160) (-944) (-160) (-944) (-160) 16) (f7 70 (-368) (-512) (-2032) (-1488) (-368) 192) (f7 160 (-160) (-336) (-1488) (-944) (-160) (-51)) (f7 0 160 0 (-368) (-160) 176 0) (f7 0 0 112 208 176 0 0)
private def a0 : Fin 7 → ℤ := f7 5 (-54) 16 (-43) 0 (-166) 11
private def a1 : Fin 7 → ℤ := f7 170 (-119) 182 123 166 0 177
private def a2 : Fin 7 → ℤ := f7 26 32 0 16 (-16) 16 32
private def b0 : Fin 7 → ℤ := f7 (-19) (-324) 18 0 18 0 55
private def b1 : Fin 7 → ℤ := f7 (-87) (-392) (-50) (-69) (-50) (-69) (-14)
private def b2 : Fin 7 → ℤ := f7 32 0 6 0 6 74 106
private def a3 : Fin 7 → ℤ := f7 0 (-122) 376 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 10 8 6 4 2 0 (-522)
private def a5 : Fin 7 → ℤ := f7 6 (-23) (-2) 0 (-6) (-21) (-10)
private def a6 : Fin 7 → ℤ := f7 (-16) (-22) (-24) (-26) (-36) (-30) (-32)
private def a7 : Fin 7 → ℤ := f7 14 8 6 4 2 0 (-2)
private def a8 : Fin 7 → ℤ := f7 (-4) 10 8 6 4 2 (-8)
private def b3 : Fin 7 → ℤ := f7 4050 2994 2170 1498 1406 1118 891
private def b4 : Fin 7 → ℤ := f7 (-2310) (-2310) (-2310) (-2310) (-2310) (-2310) (-2871)
private def b5 : Fin 7 → ℤ := f7 (-170) 218 218 214 218 218 218
private def b6 : Fin 7 → ℤ := f7 2051 1773 2091 2091 2091 2091 2091
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 0 (-5) (-4) (-3) (-8) (-7) 0
private def a10 : Fin 7 → ℤ := f7 5 0 1 2 (-3) (-399) 5
private def a11 : Fin 7 → ℤ := f7 (-6) (-6) (-4) (-2) 0 2 (-4)
private def a12 : Fin 7 → ℤ := f7 (-2) (-8) (-10) (-8) (-6) (-4) (-2)
private def a13 : Fin 7 → ℤ := f7 4 (-6) (-4) (-2) 0 2 4
private def a14 : Fin 7 → ℤ := f7 (-12) (-6) (-4) (-2) 0 2 (-8)
private def b9 : Fin 7 → ℤ := f7 132 (-259) (-50) (-124) (-50) (-124) (-50)
private def b10 : Fin 7 → ℤ := f7 255 0 73 0 73 0 73
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-41)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 77 48 20 22 0 (-29) (-57)
private def a16 : Fin 7 → ℤ := f7 22 0 (-29) (-407) (-79) (-77) (-106)
private def a17 : Fin 7 → ℤ := f7 19 35 35 51 35 51 35
private def a18 : Fin 7 → ℤ := f7 0 0 (-16) 0 (-16) 0 0
private def b15 : Fin 7 → ℤ := f7 248 248 248 248 248 248 248
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 (-682) 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 (-628) 0 60 (-157) 60 28 (-621)
private def a20 : Fin 7 → ℤ := f7 136 168 152 184 152 184 (-584)
private def a21 : Fin 7 → ℤ := f7 (-276) (-292) (-260) (-493) (-244) (-276) (-244)
private def a22 : Fin 7 → ℤ := f7 (-48) (-16) (-32) 0 (-32) 0 (-32)
private def a23 : Fin 7 → ℤ := f7 32 (-16) 32 0 32 16 48
private def b19 : Fin 7 → ℤ := f7 848 604 1552 1386 1552 3632 4624
private def b20 : Fin 7 → ℤ := f7 64 96 64 96 64 96 0
private def b21 : Fin 7 → ℤ := f7 (-288) (-320) (-400) (-320) (-352) (-320) (-352)
private def b22 : Fin 7 → ℤ := f7 (-2596) (-2500) (-2532) (-2500) (-2532) (-2500) (-2532)
private def b23 : Fin 7 → ℤ := f7 2724 2692 2724 2692 2724 2692 2724
private def a24 : Fin 7 → ℤ := f7 32 61 (-35) 0 (-29) 67 32
private def a25 : Fin 7 → ℤ := f7 (-323) (-288) (-384) (-355) (-384) (-288) (-317)
private def a26 : Fin 7 → ℤ := f7 378 349 317 282 317 349 384
private def b24 : Fin 7 → ℤ := f7 38 67 38 0 38 67 38
private def b25 : Fin 7 → ℤ := f7 (-38) 0 (-38) (-67) (-38) 0 (-38)
private def b26 : Fin 7 → ℤ := f7 0 38 0 (-29) 0 38 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a11 (xIdx s) + b4 (yIdx s) + b11 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a21 (xIdx s) + b21 (yIdx s)
  | 10 => a17 (xIdx s) + b17 (yIdx s)
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 14 => a19 (xIdx s) + b19 (yIdx s)
  | 15 => m6 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 20 => a3 (xIdx s) + a12 (xIdx s) + b3 (yIdx s) + b12 (yIdx s)
  | 21 => m12 s + a15 (xIdx s) + b15 (yIdx s)
  | 22 => m14 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m2 s
  | 27 => m5 s + a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | 31 => m7 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a18 (xIdx s) + b18 (yIdx s)
  | 33 => m9 s
  | 34 => a7 (xIdx s) + a13 (xIdx s) + a23 (xIdx s) + b7 (yIdx s) + b13 (yIdx s) + b23 (yIdx s)
  | 37 => m11 s
  | 38 => a26 (xIdx s) + b26 (yIdx s)
  | 43 => m13 s + a16 (xIdx s) + b16 (yIdx s)
  | 45 => m15 s
  | 48 => a8 (xIdx s) + a14 (xIdx s) + b8 (yIdx s) + b14 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -692 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-6 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 6 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -9 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 14 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1697 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 77 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 178 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 24 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 24 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun _ => 0), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 11 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 3 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 20 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 25 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, 2, fun _ => 0), (4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 8 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 24 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 61 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 2, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 6 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 24 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1021 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 5 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 25 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun _ => 0), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 20 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 248 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 10, fun s => 16 * s ^ 2), (4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 8 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 592 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 24 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 38 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 170398 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 284022 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i; unfold okP
    by_cases hi : i = 20
    · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
    · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
      simp [this]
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 454420 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -692 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_13, Xf_1, Yf_41, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -9 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 14 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 1697 := by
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
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 16 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 77 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (1 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ 178 := by
    convert chainVal_zero_le_dpList xq sx0 178 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (24 * Sx q 21 ^ 2) ≤ 24 := by
    convert chainVal_zero_le_dpList xq sx1 24 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (0) ≤ 11 := by
    convert chainVal_zero_le_dpList xq sx2 11 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (3 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 25 := by
    convert chainVal_zero_le_dpList xq sx3 25 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_13, Xf_1, Xf_47]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 61 := by
    convert chainVal_zero_le_dpList xq sx5 61 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (1 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy0 6 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (24 * Sy q 21 ^ 2) ≤ 1021 := by
    convert chainVal_zero_le_dpList yq sy1 1021 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (5 * Sy q 14 ^ 2) ≤ 25 := by
    convert chainVal_zero_le_dpList yq sy2 25 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (20 * Sy q 11 ^ 2) ≤ 248 := by
    convert chainVal_zero_le_dpList yq sy3 248 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 592 := by
    convert chainVal_zero_le_dpList yq sy4 592 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_13, Yf_1, Yf_47]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 38 := by
    convert chainVal_zero_le_dpList yq sy5 38 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_1, Yf_41, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (a19 (xq 14) + b19 (yq 14)) + (m6 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m12 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m14 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m9 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m13 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m15 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 14 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 16 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 24 * Sx q 21 ^ 2 + 3 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 24 * Sy q 21 ^ 2 + 5 * Sy q 14 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 208 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L6


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> (try simp) <;> omega))

private lemma R_toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) (i : Fin 49) :
    R (toPerm g hinj i) = (2 * ((g i).1.val : ℤ) - 6) ^ 2 + (2 * ((g i).2.val : ℤ) - 6) ^ 2 := by
  unfold R X Y
  have h2 := (g i).2.isLt
  have hdiv : (toPerm g hinj i).val / 7 = (g i).1.val := by
    have : (toPerm g hinj i).val = 7 * (g i).1.val + (g i).2.val := rfl; omega
  have hmod : (toPerm g hinj i).val % 7 = (g i).2.val := by
    have : (toPerm g hinj i).val = 7 * (g i).1.val + (g i).2.val := rfl; omega
  rw [hdiv, hmod]

private lemma S52_cases (p : Fin 7 × Fin 7)
    (h : (2 * (p.1.val : ℤ) - 6) ^ 2 + (2 * (p.2.val : ℤ) - 6) ^ 2 = 52) :
    p = (0, 1) ∨ p = (0, 5) ∨ p = (1, 0) ∨ p = (1, 6) ∨
    p = (5, 0) ∨ p = (5, 6) ∨ p = (6, 1) ∨ p = (6, 5) := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp_all

/-- Subcase (g 44 = (5, 6) ∨ g 44 = (0, 1)). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  (g 29 = (0, 5) ∨ g 29 = (1, 6)) →
  (g 39 = (0, 1) ∨ g 39 = (1, 0)) →
  (g 19 = (5, 6) ∨ g 19 = (6, 5)) →
  (g 44 = (5, 6) ∨ g 44 = (0, 1)) →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Pinned outer configuration: g 44 = (1, 0), g 19 = (6, 5), g 29 = (1, 6), g 39 = (0, 1). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Pinned outer configuration: g 44 = (6, 5), g 19 = (5, 6), g 29 = (0, 5), g 39 = (1, 0). -/
def H3 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (6, 5) → g 19 = (5, 6) → g 29 = (0, 5) → g 39 = (1, 0) →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Pinned outer configuration: g 44 = (6, 5), g 19 = (5, 6), g 29 = (1, 6), g 39 = (1, 0). -/
def H4 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (6, 5) → g 19 = (5, 6) → g 29 = (1, 6) → g 39 = (1, 0) →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 g hinj h47 h23 h35 h41 h11 h17 h29 h39 hR19 hR44 h20
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
  have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
  have hqR19 : R (q 19) = 52 := by rw [R_toPerm]; exact hR19
  have hqR44 : R (q 44) = 52 := by rw [R_toPerm]; exact hR44
  have hq29 : q 29 = 5 ∨ q 29 = 13 := by
    rcases h29 with h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Fin.ext (by simp [hq, h]))
  have hq39 : q 39 = 1 ∨ q 39 = 7 := by
    rcases h39 with h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Fin.ext (by simp [hq, h]))
  have hq20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12 := by
    rcases h20 with h | h | h | h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h])))))
  by_cases h19 : g 19 = (5, 6) ∨ g 19 = (6, 5)
  swap
  · dsimp only; rw [obj_eq_grid g q hq]
    have h19n1 : q 19 ≠ 41 := fun e => h19 (Or.inl (by
      have hv : 7 * (g 19).1.val + (g 19).2.val = 41 := congrArg Fin.val e
      have hlt := (g 19).2.isLt; ext <;> (try simp) <;> omega))
    have h19n2 : q 19 ≠ 47 := fun e => h19 (Or.inr (by
      have hv : 7 * (g 19).1.val + (g 19).2.val = 47 := congrArg Fin.val e
      have hlt := (g 19).2.isLt; ext <;> (try simp) <;> omega))
    exact L0.bound q hq11 hq17 hq23 hq35 hq41 hq47 hq29 hq39 hqR19 hqR44 hq20 h19n1 h19n2
  have hq19 : q 19 = 41 ∨ q 19 = 47 := by
    rcases h19 with h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Fin.ext (by simp [hq, h]))
  rcases S52_cases (g 44) hR44 with h44_01 | h44_05 | h44_10 | h44_16 | h44_50 | h44_56 | h44_61 | h44_65
  · · exact h1 g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 (Or.inr h44_01) h20
  · dsimp only; rw [obj_eq_grid g q hq]
    exact L1.bound q hq11 hq17 hq23 hq35 hq41 hq47 hq29 hq39 hq19 (Or.inl (Fin.ext (by simp [hq, h44_05]))) hq20
  · have h39_01 : g 39 = (0, 1) := by
      rcases h39 with h | h
      · exact h
      · exact absurd (hinj (h.trans h44_10.symm)) (by decide)
    have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44_10])
    have hq39_1 : q 39 = 1 := Fin.ext (by simp [hq, h39_01])
    rcases h19 with h19_56 | h19_65
    · have hq19_41 : q 19 = 41 := Fin.ext (by simp [hq, h19_56])
      rcases h29 with h29_05 | h29_16
      · dsimp only; rw [obj_eq_grid g q hq]
        exact L2.bound q hq11 hq17 hq19_41 hq23 (Fin.ext (by simp [hq, h29_05])) hq35 hq39_1 hq41 hq44 hq47 hq20
      · dsimp only; rw [obj_eq_grid g q hq]
        exact L3.bound q hq11 hq17 hq19_41 hq23 (Fin.ext (by simp [hq, h29_16])) hq35 hq39_1 hq41 hq44 hq47 hq20
    · have hq19_47 : q 19 = 47 := Fin.ext (by simp [hq, h19_65])
      rcases h29 with h29_05 | h29_16
      · dsimp only; rw [obj_eq_grid g q hq]
        exact L4.bound q hq11 hq17 hq19_47 hq23 (Fin.ext (by simp [hq, h29_05])) hq35 hq39_1 hq41 hq44 hq47 hq20
      · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44_10 h19_65 h29_16 h39_01 h20
  · dsimp only; rw [obj_eq_grid g q hq]
    exact L1.bound q hq11 hq17 hq23 hq35 hq41 hq47 hq29 hq39 hq19 (Or.inr (Fin.ext (by simp [hq, h44_16]))) hq20
  · exact absurd (hinj (h44_50.trans (h11).symm)) (by decide)
  · · exact h1 g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 (Or.inl h44_56) h20
  · exact absurd (hinj (h44_61.trans (h17).symm)) (by decide)
  · have h19_56 : g 19 = (5, 6) := by
      rcases h19 with h | h
      · exact h
      · exact absurd (hinj (h.trans h44_65.symm)) (by decide)
    have hq44 : q 44 = 47 := Fin.ext (by simp [hq, h44_65])
    have hq19_41 : q 19 = 41 := Fin.ext (by simp [hq, h19_56])
    rcases h39 with h39_01 | h39_10
    · have hq39_1 : q 39 = 1 := Fin.ext (by simp [hq, h39_01])
      rcases h29 with h29_05 | h29_16
      · dsimp only; rw [obj_eq_grid g q hq]
        exact L5.bound q hq11 hq17 hq19_41 hq23 (Fin.ext (by simp [hq, h29_05])) hq35 hq39_1 hq41 hq44 hq47 hq20
      · dsimp only; rw [obj_eq_grid g q hq]
        exact L6.bound q hq11 hq17 hq19_41 hq23 (Fin.ext (by simp [hq, h29_16])) hq35 hq39_1 hq41 hq44 hq47 hq20
    · rcases h29 with h29_05 | h29_16
      · exact h3 g hinj h47 h23 h35 h41 h11 h17 h44_65 h19_56 h29_05 h39_10 h20
      · exact h4 g hinj h47 h23 h35 h41 h11 h17 h44_65 h19_56 h29_16 h39_10 h20

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
