import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Reduction of 7x7 Delacorte H2: pins all 10 outer labels to exact R=52 squares via single-leaf coupled-chain LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-416) (-224) (-160) 120 2492 0 0) (f7 831 448 1 (-63) 8372 (-107) 0) (f7 1809 0 (-200) 8476 168 1 0) (f7 1322 40 14472 (-127) (-40) 481 0) (f7 (-416) 4098 (-416) 30 770 280 1) (f7 14616 (-416) 72 1100 3237 (-416) 14760) (f7 (-416) 1 1277 600 (-416) 16200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 5798 4047 3571 4047 6067 0) (f7 6044 3079 1820 1457 1820 3079 6323) (f7 4032 1820 808 612 808 1820 4047) (f7 3548 1456 612 416 612 1456 3539) (f7 4031 1820 808 612 808 1820 4047) (f7 0 3056 1820 1456 1820 3056 5798) (f7 0 0 4071 3539 4064 5806 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 494 793 785 793 225 0) (f7 248 793 600 479 600 793 785) (f7 808 600 160 (-128) 160 600 793) (f7 808 480 (-128) (-416) (-128) 480 817) (f7 809 600 160 (-128) 160 600 793) (f7 0 816 600 480 600 816 494) (f7 0 0 769 817 776 486 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-657) (-713) (-753) (-777) (-785) 0) (f7 (-577) (-649) (-705) (-745) (-769) (-777) (-785)) (f7 (-553) (-625) (-681) (-721) (-745) (-753) (-777)) (f7 (-513) (-585) (-641) (-681) (-705) (-729) (-753)) (f7 (-457) (-529) (-585) (-625) (-649) (-689) (-713)) (f7 0 (-457) (-513) (-553) (-593) (-633) (-657)) (f7 0 0 (-425) (-465) (-521) (-561) 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-131) 24 0 24 0 0) (f7 (-152) 72 0 (-529) 0 (-24) 0) (f7 216 96 (-993) 0 24 (-409) 24) (f7 288 168 (-1329) (-1665) 48 24 0) (f7 217 240 168 96 72 48 24) (f7 0 120 (-240) (-408) (-240) 120 96) (f7 0 0 360 288 264 240 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 72 0 (-24) (-48) (-72) 0) (f7 168 48 (-24) (-48) (-24) (-48) (-72)) (f7 192 (-913) (-1723) (-2027) 0 (-24) 0) (f7 (-190) 96 24 0 (-24) (-48) (-24)) (f7 16 168 96 24 (-1771) (-24) 0) (f7 0 (-326) (-913) (-1049) (-961) (-326) 72) (f7 0 0 (-23) 9 192 168 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 363 224 (-91) 1 140 0) (f7 348 (-139) 84 0 (-28) 0 84) (f7 208 68 (-16) (-84) (-1400) (-84) 0) (f7 124 (-16) (-99) (-127) (-1745) (-112) (-33)) (f7 96 (-44) (-127) (-1772) (-127) (-84) 0) (f7 0 (-116) (-99) (-127) (-99) (-84) 28) (f7 0 0 (-16) (-44) (-16) 28 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 1761 2021 1937 1909 1937 0) (f7 1548 2021 1881 1797 1124 1797 1841) (f7 2021 1881 364 1713 357 1713 1757) (f7 1937 921 1713 1686 1658 1686 1729) (f7 1909 1769 1686 0 357 1713 1757) (f7 0 1641 1713 1686 1713 1639 1841) (f7 0 0 1741 1713 1741 1825 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 40 (-607) (-455) (-607) 40 0) (f7 40 (-24) 0 56 0 (-287) 0) (f7 (-592) 0 64 120 40 0 (-64)) (f7 39 40 104 296 120 40 0) (f7 (-591) 0 40 120 64 0 (-64)) (f7 0 (-264) 0 57 0 (-264) (-128)) (f7 0 0 (-631) (-7) (-624) (-1394) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 64 7 (-127) (-887) 0) (f7 128 64 0 (-57) 0 1 128) (f7 64 0 (-248) (-472) (-248) 0 25) (f7 0 (-56) (-232) (-56) (-472) (-40) (-39)) (f7 64 0 (-248) (-232) (-248) 0 24) (f7 0 24 0 (-56) 0 24 (-618)) (f7 0 0 (-151) (-39) (-144) (-626) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-1546) (-815) (-313) (-241) (-288) 0) (f7 (-1792) (-527) (-288) (-241) (-288) (-527) (-288)) (f7 (-800) (-288) (-296) (-440) (-216) (-288) (-815)) (f7 (-656) (-241) (-440) 72 (-440) (-264) (-304)) (f7 (-241) (-288) (-296) (-288) (-216) (-288) (-815)) (f7 0 (-504) (-288) (-264) (-288) (-504) (-288)) (f7 0 0 (-839) (-647) (-832) (-1554) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 432 241 281 241 (-471) 0) (f7 288 360 288 215 288 337 313) (f7 360 288 72 0 0 288 241) (f7 304 216 0 360 0 216 313) (f7 360 288 0 (-248) 0 288 241) (f7 0 360 288 216 288 360 0) (f7 0 0 241 313 360 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-147) (-147) (-147) (-147) (-147) 0) (f7 0 (-147) (-147) (-147) (-147) (-147) (-147)) (f7 (-147) (-147) (-147) (-147) (-147) (-147) (-147)) (f7 (-147) (-147) (-147) (-147) (-147) (-147) (-147)) (f7 (-147) (-147) (-147) (-147) (-147) (-147) (-147)) (f7 0 (-147) (-147) (-147) (-147) (-147) (-147)) (f7 0 0 (-147) (-147) (-147) (-147) 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 147 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 1200 768 432 192 48 0) (f7 1776 1248 816 480 240 96 48) (f7 1920 1392 960 624 384 240 192) (f7 2160 1632 1200 864 624 480 432) (f7 2496 1968 1536 1200 960 816 768) (f7 0 2400 1968 1632 1392 1248 1200) (f7 0 0 2496 2160 1920 1776 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-43) (-17) (-43) (-17) (-440) 0) (f7 (-51) (-25) 9 (-17) 0 (-126) 0) (f7 (-25) 1 (-1066) 0 (-26) 0 26) (f7 9 35 0 (-1743) (-1425) (-26) (-52)) (f7 35 61 (-1089) (-1415) (-78) (-104) (-89)) (f7 0 (-17) (-519) (-69) (-104) (-158) (-104)) (f7 0 0 (-26) (-52) (-130) (-156) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 217 66 113 87 104 0) (f7 (-52) 191 (-861) 130 52 26 52) (f7 139 113 (-1741) (-2164) 26 0 26) (f7 61 (-977) 113 87 (-2044) 26 52) (f7 35 61 87 (-2197) 78 52 78) (f7 0 87 (-916) 78 52 78 113) (f7 0 0 78 104 78 104 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-1002) (-16) (-263) (-88) (-1271) 0) (f7 (-1248) (-143) 0 (-9) 0 (-143) (-1527)) (f7 (-352) 0 (-104) (-280) 0 0 (-49)) (f7 (-240) (-8) (-280) (-456) (-280) (-8) (-231)) (f7 (-351) 23 111 80 (-104) 23 (-65)) (f7 0 (-120) 0 (-8) 23 (-120) (-1002)) (f7 0 0 (-33) (-96) (-65) (-1010) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 65 96 33 0 0) (f7 153 65 (-23) 8 (-80) 65 153) (f7 48 (-23) 0 (-80) (-111) (-23) 65) (f7 64 0 (-744) (-1016) (-744) 0 73) (f7 49 (-80) 0 0 0 0 88) (f7 0 88 0 0 0 88 0) (f7 0 0 88 73 16 0 0)
private def a0 : Fin 7 → ℤ := f7 1752 1713 1752 1713 1752 1713 1752
private def a1 : Fin 7 → ℤ := f7 (-34) (-73) (-34) (-73) (-34) (-73) (-34)
private def a2 : Fin 7 → ℤ := f7 (-7) (-23) (-23) (-23) (-23) 0 10
private def a3 : Fin 7 → ℤ := f7 16 23 (-281) (-553) (-793) (-1001) (-1177)
private def b0 : Fin 7 → ℤ := f7 (-8) (-13) (-7) (-12) 0 (-45) 1
private def b1 : Fin 7 → ℤ := f7 (-9) (-14) (-8) (-28) (-1) (-12) 0
private def b2 : Fin 7 → ℤ := f7 1 (-14) (-30) (-23) (-29) (-14) 10
private def b3 : Fin 7 → ℤ := f7 30 14 (-258) (-498) (-706) (-882) (-1026)
private def a4 : Fin 7 → ℤ := f7 (-23) 1 0 (-24) (-63) 24 23
private def a5 : Fin 7 → ℤ := f7 (-23) 1 (-64) (-24) 0 24 23
private def a6 : Fin 7 → ℤ := f7 (-71) (-143) (-167) (-143) (-71) (-24) 0
private def b4 : Fin 7 → ℤ := f7 24 24 0 0 0 24 33
private def b5 : Fin 7 → ℤ := f7 (-9) (-9) (-65) (-33) (-33) (-9) 0
private def b6 : Fin 7 → ℤ := f7 0 0 (-24) (-24) (-15) 9 9
private def a7 : Fin 7 → ℤ := f7 4382 3950 3372 2940 2913 2737 2501
private def a8 : Fin 7 → ℤ := f7 432 0 (-578) (-1010) (-1037) (-1213) (-1449)
private def a9 : Fin 7 → ℤ := f7 722 369 0 (-1) 0 7 (-102)
private def a10 : Fin 7 → ℤ := f7 678 470 166 (-106) (-346) (-554) (-730)
private def b7 : Fin 7 → ℤ := f7 816 301 240 64 16 32 48
private def b8 : Fin 7 → ℤ := f7 0 16 (-499) (-560) (-736) (-784) (-768)
private def b9 : Fin 7 → ℤ := f7 (-32) (-48) 0 48 32 (-62) (-32)
private def b10 : Fin 7 → ℤ := f7 (-1392) (-1184) (-944) (-672) (-368) (-32) (-48)
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 (-295) 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 (-61) 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 1641 1641 1641 1641 1641 1529 1641
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 (-177) 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 2294 2294 2233 2105 2281 2294 2294
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 169 121 169 169 169 0 169
private def a18 : Fin 7 → ℤ := f7 0 0 (-61) 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 1080 1080 1080 1080 1080 1080 1080
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-33) (-19) 0 14 23 37 55
private def a24 : Fin 7 → ℤ := f7 2199 2213 2221 2083 2254 2268 2287
private def a25 : Fin 7 → ℤ := f7 (-33) 0 31 31 23 0 0
private def a26 : Fin 7 → ℤ := f7 23 0 (-8) (-8) (-7) 23 56
private def b23 : Fin 7 → ℤ := f7 (-8) (-17) 1 (-9) 9 0 18
private def b24 : Fin 7 → ℤ := f7 (-41) (-50) (-32) (-41) (-23) (-33) (-15)
private def b25 : Fin 7 → ℤ := f7 (-32) 0 23 31 23 0 (-23)
private def b26 : Fin 7 → ℤ := f7 47 23 0 (-8) 0 23 55
private def a27 : Fin 7 → ℤ := f7 174 80 0 (-80) 1 (-83) (-177)
private def a28 : Fin 7 → ℤ := f7 80 (-14) (-108) (-191) (-271) (-319) (-271)
private def a29 : Fin 7 → ℤ := f7 1888 1794 1619 1539 1491 1489 1537
private def a30 : Fin 7 → ℤ := f7 (-2988) (-2588) (-2604) (-2588) (-2604) (-2588) (-2603)
private def a31 : Fin 7 → ℤ := f7 200 600 1000 985 1001 985 1001
private def a32 : Fin 7 → ℤ := f7 (-128) 2 (-316) (-735) (-749) (-764) (-748)
private def a33 : Fin 7 → ℤ := f7 (-1) 15 (-1) 15 0 15 1
private def a34 : Fin 7 → ℤ := f7 (-45) (-82) (-44) (-60) (-44) (-59) (-43)
private def a35 : Fin 7 → ℤ := f7 26 42 (-742) (-1494) (-2214) (-2902) (-3558)
private def b27 : Fin 7 → ℤ := f7 (-200) (-270) (-62) 0 62 142 (-192)
private def b28 : Fin 7 → ℤ := f7 (-205) (-142) (-80) (-4) 58 138 200
private def b29 : Fin 7 → ℤ := f7 (-80) 0 58 30 110 263 343
private def b30 : Fin 7 → ℤ := f7 (-30) 0 (-16) 0 (-16) 0 (-16)
private def b31 : Fin 7 → ℤ := f7 0 0 30 14 20 14 9
private def b32 : Fin 7 → ℤ := f7 (-1627) (-1627) (-1627) (-1627) (-1627) (-1627) (-1596)
private def b33 : Fin 7 → ℤ := f7 (-14) 16 0 16 0 16 0
private def b34 : Fin 7 → ℤ := f7 1092 1076 1078 1076 1078 1067 1092
private def b35 : Fin 7 → ℤ := f7 305 289 (-527) (-1311) (-2063) (-2783) (-3471)
private def a36 : Fin 7 → ℤ := f7 (-404) 11 0 (-1) 0 34 36
private def a37 : Fin 7 → ℤ := f7 415 416 367 404 367 439 438
private def a38 : Fin 7 → ℤ := f7 (-428) (-427) (-455) (-439) (-455) (-404) (-405)
private def b36 : Fin 7 → ℤ := f7 (-7) 13 (-20) 0 (-12) 13 (-370)
private def b37 : Fin 7 → ℤ := f7 13 33 0 20 9 33 22
private def b38 : Fin 7 → ℤ := f7 4 (-7) (-38) (-20) (-38) (-7) 13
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
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => m12 s + a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m13 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m15 s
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
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m14 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m16 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (if i.val == 19 then R s == 52 && s.val != 41 && s.val != 47 else true) && (if i.val == 44 then R s == 52 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 2 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -24 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 6 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1757 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 12 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 6 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 71 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1714 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-2), fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -23 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 8 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 3758 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun _ => 0), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 169 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 3 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 10 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 2285 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 8 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 4 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 12 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 12 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -4 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 6 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 8 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun _ => 0), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3935 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1080 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 3 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 10 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 8 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 8 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 4 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 12 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 26 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 92242 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 121170 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (h29 : q 29 = 5 ∨ q 29 = 13) (h39 : q 39 = 1 ∨ q 39 = 7) (hR19 : R (q 19) = 52) (hR44 : R (q 44) = 52) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h19n1 : q 19 ≠ 41) (h19n2 : q 19 ≠ 47) : obj q ≤ 228768 := by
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
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 213412 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -24 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 1757 := by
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
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 6 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 71 := by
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
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ 1714 := by
    convert chainVal_zero_le_dpList xq sx0 1714 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (6 * Sx q 9 ^ 2) ≤ -23 := by
    convert chainVal_zero_le_dpList xq sx1 (-23) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_35, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 3758 := by
    convert chainVal_zero_le_dpList xq sx2 3758 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (0) ≤ 169 := by
    convert chainVal_zero_le_dpList xq sx4 169 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (3 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 2285 := by
    convert chainVal_zero_le_dpList xq sx5 2285 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx7 12 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ -4 := by
    convert chainVal_zero_le_dpList yq sy0 (-4) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (6 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_35, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (0) ≤ 3935 := by
    convert chainVal_zero_le_dpList yq sy3 3935 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 1080 := by
    convert chainVal_zero_le_dpList yq sy4 1080 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (3 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy5 8 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ 26 := by
    convert chainVal_zero_le_dpList yq sy7 26 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (m12 (q 20) + a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m13 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m15 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m14 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m16 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 6 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 6 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 3 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 6 * Sy q 9 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 3 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 40 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 5608 5800 5864 6146 5692 0 0) (f7 6954 6467 1 6023 8372 1 1) (f7 7901 7815 5672 8476 5906 0 1) (f7 1 5960 14472 5911 6422 1 1) (f7 5608 17212 5608 7764 6804 6434 1) (f7 14616 5608 6360 6660 9750 5608 14760) (f7 5608 1 14558 6670 5608 16200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 (-177) (-1977) (-2477) (-1977) (-15) 0) (f7 (-218) (-2934) (-4206) (-4568) (-4206) (-2934) 0) (f7 (-1985) (-4206) (-5216) (-5412) (-5216) (-4206) (-1964)) (f7 (-2454) (-4557) (-5412) (-5608) (-5412) (-4551) (-2459)) (f7 (-1938) (-4180) (-5216) (-5412) (-5216) (-4180) (-1933)) (f7 0 (-2906) (-4180) (-4540) (-4180) (-2907) (-138)) (f7 0 0 (-1908) (-2423) (-1913) (-158) 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 6469 6817 6833 6817 6307 0) (f7 6510 6806 6626 6504 6626 6806 6798) (f7 6825 6626 6184 5896 6184 6626 6804) (f7 6810 6493 5896 5608 5896 6487 6815) (f7 6778 6600 6184 5896 6184 6600 6773) (f7 0 6778 6600 6476 6600 6779 6430) (f7 0 0 6748 6779 6753 6450 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 139 83 43 19 11 0) (f7 219 147 91 51 27 19 0) (f7 243 171 115 75 51 32 8) (f7 283 211 155 115 91 56 32) (f7 339 267 211 171 136 96 72) (f7 0 339 283 243 192 152 128) (f7 0 0 371 320 264 224 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 438 368 344 368 394 0) (f7 334 414 344 321 344 370 0) (f7 508 391 (-632) 298 321 347 370) (f7 531 414 344 321 300 323 347) (f7 601 484 414 347 323 (-42) 370) (f7 0 601 487 417 (-48) 275 164) (f7 0 0 604 334 356 196 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 44 (-26) (-49) (-26) (-3) 0) (f7 137 21 (-921) (-73) (-49) (-26) 0) (f7 161 (-921) (-1782) (-49) (-73) (-49) (-23)) (f7 231 114 (-2104) (-2431) (-96) (-73) (-47)) (f7 301 (-916) (-1750) (-2077) (-1750) (-49) (-23)) (f7 0 208 (-921) (-1084) (-3) 21 47) (f7 0 0 208 137 114 137 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 270 135 54 27 54 0) (f7 324 135 0 (-81) (-108) (-81) (-136)) (f7 189 54 (-1464) (-1832) (-189) (-162) (-81)) (f7 (-135) (-27) (-1817) (-2186) (-216) (-189) (-108)) (f7 (-71) (-54) (-1433) (-162) (-189) (-162) (-81)) (f7 0 (-117) (-108) (-135) (-108) (-81) 0) (f7 0 0 (-81) (-108) (-81) (-54) 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 224 378 297 270 297 0) (f7 459 324 243 (-726) 135 162 189) (f7 324 189 (-1275) 81 54 81 108) (f7 54 108 (-1629) (-1974) 27 54 81) (f7 216 (-531) (-1244) (-1590) (-1249) 81 108) (f7 0 (-45) (-521) 0 27 108 135) (f7 0 0 108 81 108 189 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 154 192 (-278) 90 154 0) (f7 26 90 154 192 154 (-146) 154) (f7 90 154 218 278 218 154 175) (f7 195 192 256 320 256 175 111) (f7 64 128 192 250 192 128 175) (f7 0 64 128 186 128 64 128) (f7 0 0 64 177 64 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-257) (-177) (-113) 0 0) (f7 (-756) (-64) (-128) (-186) (-128) (-140) 0) (f7 (-175) (-128) (-192) (-256) (-378) (-128) (-131)) (f7 (-111) (-197) (-602) (-826) (-256) (-203) (-195)) (f7 (-296) (-154) (-378) (-602) (-378) (-154) (-301)) (f7 0 (-90) (-154) (-214) (-154) (-90) (-26)) (f7 0 0 (-90) (-128) (-192) (-154) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-1309) (-529) (-369) (-72) 0 0) (f7 0 (-72) 0 22 0 (-252) 0) (f7 35 0 22 (-154) (-10) 0 (-542)) (f7 (-392) 35 (-154) (-298) (-154) 46 (-387)) (f7 35 (-26) 46 (-154) 46 (-26) (-573)) (f7 0 (-279) (-26) (-6) (-26) (-279) (-1348)) (f7 0 0 22 (-423) (-98) (-26) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 26 98 42 (-22) 50 0) (f7 0 98 26 6 26 62 0) (f7 0 26 (-46) (-512) (-46) 26 (-35)) (f7 18 (-59) 26 0 26 (-35) 37) (f7 72 0 10 50 (-22) 0 (-35)) (f7 0 72 0 (-22) 0 72 0) (f7 0 0 72 50 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 450 641 675 641 675 0) (f7 655 641 675 641 608 510 675) (f7 688 250 (-349) (-698) 641 675 641) (f7 675 708 675 (-1046) 675 0 608) (f7 641 661 (-348) (-697) 628 594 575) (f7 0 628 226 628 594 511 541) (f7 0 0 628 661 628 594 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 8343 8310 8276 8310 8343 0) (f7 8396 8376 8343 8310 8343 8310 8329) (f7 8363 8329 6488 8329 6463 7324 8296) (f7 8329 7111 6070 5625 6045 7055 8262) (f7 8296 7376 8296 8329 8296 8262 8206) (f7 0 8296 8329 7071 7326 8296 8282) (f7 0 0 8296 8107 8296 8329 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 107 0 35 (-262) 0 0) (f7 (-906) (-50) 106 96 106 18 106) (f7 19 107 0 (-176) 0 106 18) (f7 (-1) 87 (-176) 0 (-176) 79 (-9)) (f7 0 80 0 (-176) 0 80 4) (f7 0 (-77) 80 69 80 (-8) 0) (f7 0 0 0 (-19) (-326) 80 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-409) 8 19 (-13) 88 0) (f7 (-368) 8 (-124) (-230) (-80) 8 (-586)) (f7 (-4) (-80) (-518) (-790) 0 (-124) 0) (f7 9 (-241) (-790) 176 (-790) (-87) 1) (f7 (-18) (-150) (-18) (-790) (-518) (-150) (-19)) (f7 0 (-18) (-150) (-258) (-150) (-19) (-448)) (f7 0 0 (-18) (-35) (-19) (-427) 0)
private def a0 : Fin 7 → ℤ := f7 (-64) (-139) 31 0 (-1) (-136) (-20)
private def a1 : Fin 7 → ℤ := f7 (-260) (-111) (-111) (-142) (-143) (-162) (-162)
private def a2 : Fin 7 → ℤ := f7 (-97) (-113) (-129) (-144) (-160) (-146) (-151)
private def a3 : Fin 7 → ℤ := f7 160 144 (-160) (-432) (-672) (-880) (-1056)
private def b0 : Fin 7 → ℤ := f7 (-5) (-14) (-5) (-21) 0 (-21) 0
private def b1 : Fin 7 → ℤ := f7 0 (-9) 0 (-39) 5 (-16) 5
private def b2 : Fin 7 → ℤ := f7 0 (-30) (-40) (-24) (-40) (-24) 5
private def b3 : Fin 7 → ℤ := f7 40 16 (-288) (-560) (-800) (-1008) (-1184)
private def a4 : Fin 7 → ℤ := f7 31 80 0 (-16) (-32) (-8) (-24)
private def a5 : Fin 7 → ℤ := f7 6498 6486 6426 6451 6435 6459 6443
private def a6 : Fin 7 → ℤ := f7 (-6371) (-6347) (-6707) (-7019) (-7283) (-7499) (-7667)
private def b4 : Fin 7 → ℤ := f7 (-1) (-1) (-25) (-24) (-24) 0 4
private def b5 : Fin 7 → ℤ := f7 (-1) (-1) (-59) (-24) (-24) 0 4
private def b6 : Fin 7 → ℤ := f7 (-1055) (-935) (-767) (-551) (-287) 25 25
private def a7 : Fin 7 → ℤ := f7 772 469 214 38 (-16) 0 16
private def a8 : Fin 7 → ℤ := f7 (-16) 0 (-303) (-558) (-734) (-788) (-772)
private def a9 : Fin 7 → ℤ := f7 (-26) 16 0 (-31) (-46) (-62) (-78)
private def a10 : Fin 7 → ℤ := f7 78 62 (-274) (-578) (-850) (-1090) (-1298)
private def b7 : Fin 7 → ℤ := f7 9491 9197 8989 8832 8752 8736 8720
private def b8 : Fin 7 → ℤ := f7 64 48 (-246) (-454) (-611) (-691) (-707)
private def b9 : Fin 7 → ℤ := f7 6982 6985 7001 7017 7011 6987 7003
private def b10 : Fin 7 → ℤ := f7 (-8393) (-8185) (-7945) (-7673) (-7369) (-7033) (-7030)
private def a11 : Fin 7 → ℤ := f7 0 (-15) 179 127 456 881 1403
private def a12 : Fin 7 → ℤ := f7 6034 6028 6021 6015 6008 6002 5709
private def a13 : Fin 7 → ℤ := f7 33 26 20 13 7 0 (-7)
private def a14 : Fin 7 → ℤ := f7 (-7018) (-7024) (-7031) (-7037) (-7057) (-7050) (-7057)
private def a15 : Fin 7 → ℤ := f7 7011 7005 6998 6992 6985 6978 6972
private def a16 : Fin 7 → ℤ := f7 7 26 20 13 7 0 (-46)
private def b11 : Fin 7 → ℤ := f7 9474 8946 8514 8178 7938 7740 7746
private def b12 : Fin 7 → ℤ := f7 2 2 2 0 2 2 2
private def b13 : Fin 7 → ℤ := f7 (-119) 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 (-6049) (-6049) (-6061) (-6165) (-6061) (-6109) (-6049)
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 5993 5993 5993 5993 5993 5993 5993
private def a17 : Fin 7 → ℤ := f7 6896 6887 6891 6884 6874 6887 6883
private def a18 : Fin 7 → ℤ := f7 21363 21354 21346 21243 21341 21354 21350
private def a19 : Fin 7 → ℤ := f7 3 (-4) 3 (-4) (-10) (-4) (-10)
private def a20 : Fin 7 → ℤ := f7 (-81) (-88) (-81) (-88) (-127) (-120) (-114)
private def a21 : Fin 7 → ℤ := f7 68 0 68 62 55 49 55
private def a22 : Fin 7 → ℤ := f7 13 7 13 7 0 7 (-249)
private def b17 : Fin 7 → ℤ := f7 6 3 1 0 1 1 3
private def b18 : Fin 7 → ℤ := f7 (-36) 1 (-1) (-2) (-1) 1 1
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-278)
private def a23 : Fin 7 → ℤ := f7 28 15 1 14 0 (-14) (-27)
private def a24 : Fin 7 → ℤ := f7 42 28 15 1 (-13) 0 (-14)
private def a25 : Fin 7 → ℤ := f7 (-41) (-35) (-29) (-40) (-56) (-63) (-400)
private def a26 : Fin 7 → ℤ := f7 55 21 27 12 (-20) (-6) 0
private def b23 : Fin 7 → ℤ := f7 6616 6615 6628 6640 6653 6666 6678
private def b24 : Fin 7 → ℤ := f7 (-42) (-44) (-31) (-18) (-6) 7 19
private def b25 : Fin 7 → ℤ := f7 (-21) (-1) 0 5 0 (-7) (-319)
private def b26 : Fin 7 → ℤ := f7 (-6) (-14) (-21) (-25) (-21) (-19) (-1)
private def a27 : Fin 7 → ℤ := f7 1331 20 95 0 48 (-297) (-353)
private def a28 : Fin 7 → ℤ := f7 176 0 (-931) (-1155) (-1059) (-1283) (-1508)
private def a29 : Fin 7 → ℤ := f7 225 0 (-931) (-1106) (-1059) (-1283) (-1459)
private def a30 : Fin 7 → ℤ := f7 235 234 221 220 207 207 (-211)
private def a31 : Fin 7 → ℤ := f7 1 0 (-1) (-2) (-3) (-15) (-16)
private def a32 : Fin 7 → ℤ := f7 (-382) (-395) (-396) (-397) (-398) (-6) (-19)
private def a33 : Fin 7 → ℤ := f7 15 14 1 0 (-13) (-14) (-431)
private def a34 : Fin 7 → ℤ := f7 (-9) (-10) (-10) (-23) (-29) (-37) (-38)
private def a35 : Fin 7 → ℤ := f7 66 65 (-751) (-1535) (-2287) (-3007) (-3695)
private def b27 : Fin 7 → ℤ := f7 (-371) (-185) 0 (-49) 5 (-58) (-134)
private def b28 : Fin 7 → ℤ := f7 (-1143) (-1177) (-991) (-806) (-620) (-185) 0
private def b29 : Fin 7 → ℤ := f7 (-853) (-668) (-482) (-297) 36 471 656
private def b30 : Fin 7 → ℤ := f7 (-397) 6 (-3) 3 (-3) 0 (-3)
private def b31 : Fin 7 → ℤ := f7 4 (-1) 2 0 (-3) (-3) (-6)
private def b32 : Fin 7 → ℤ := f7 (-509) (-511) (-512) (-510) (-515) 6 4
private def b33 : Fin 7 → ℤ := f7 7 6 4 3 1 0 (-1)
private def b34 : Fin 7 → ℤ := f7 10 8 7 6 4 3 1
private def b35 : Fin 7 → ℤ := f7 (-17) (-18) (-834) (-1618) (-2370) (-3090) (-3778)
private def a36 : Fin 7 → ℤ := f7 5534 5925 5918 5912 5898 5897 5885
private def a37 : Fin 7 → ℤ := f7 6 0 (-36) (-15) (-26) (-27) (-41)
private def a38 : Fin 7 → ℤ := f7 54 40 25 27 (-23) 13 (-1)
private def b36 : Fin 7 → ℤ := f7 (-1) 5 (-3) 3 0 6 (-393)
private def b37 : Fin 7 → ℤ := f7 (-29) 0 (-8) (-2) (-5) 1 (-24)
private def b38 : Fin 7 → ℤ := f7 (-19) (-22) (-16) (-24) (-56) (-21) (-16)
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
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (if i.val == 19 then s.val == 41 || s.val == 47 else true) && (if i.val == 44 then s.val == 5 || s.val == 13 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 2 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 6809 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 5 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 355 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 6 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 33 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 8 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 8940 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -133 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-2), fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 80 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 8 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun s => 12 * s ^ 2), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun s => 1 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 5999 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 1 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 28248 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 1 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 10 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -3 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 8 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 4 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 12 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 5925 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 9 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 6 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 8 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 8736 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun s => 12 * s ^ 2), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 7692 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 7 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 1 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 10 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 6626 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 8 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 4 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 3 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 12 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -18 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 286907 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -137675 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (h29 : q 29 = 5 ∨ q 29 = 13) (h39 : q 39 = 1 ∨ q 39 = 7) (h19 : q 19 = 41 ∨ q 19 = 47) (h44 : q 44 = 5 ∨ q 44 = 13) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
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
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 149232 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 6809 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 5 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 355 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 6 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 33 := by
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
  have h2d_22 : (m10 (q 21) + m11 (q 43)) - 8 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 8940 := by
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
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ -133 := by
    convert chainVal_zero_le_dpList xq sx0 (-133) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (6 * Sx q 9 ^ 2) ≤ 80 := by
    convert chainVal_zero_le_dpList xq sx1 80 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_35, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (12 * Sx q 21 ^ 2 + 1 * Sx q 7 ^ 2) ≤ 5999 := by
    convert chainVal_zero_le_dpList xq sx3 5999 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (1 * Sx q 7 ^ 2) ≤ 28248 := by
    convert chainVal_zero_le_dpList xq sx4 28248 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (1 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ -3 := by
    convert chainVal_zero_le_dpList xq sx5 (-3) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ 5925 := by
    convert chainVal_zero_le_dpList xq sx7 5925 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 9 := by
    convert chainVal_zero_le_dpList yq sy0 9 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (6 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_35, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 8736 := by
    convert chainVal_zero_le_dpList yq sy2 8736 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 7692 := by
    convert chainVal_zero_le_dpList yq sy3 7692 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy4 7 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (1 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 6626 := by
    convert chainVal_zero_le_dpList yq sy5 6626 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy6 3 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ -18 := by
    convert chainVal_zero_le_dpList yq sy7 (-18) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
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
private def U : Fin 49 → ℤ := f49 (f7 (-1477) (-1285) (-1214) (-921) 0 0 (-1019)) (f7 (-183) (-738) 0 289 8372 0 1) (f7 0 1 (-1220) 8476 (-665) 8580 1) (f7 0 (-1051) 14472 (-1347) (-697) (-630) 0) (f7 (-1477) 10244 (-1477) 470 (-267) (-841) 1) (f7 14616 (-1477) (-1237) (-316) 9828 (-1477) 14760) (f7 (-1477) 1 8892 (-450) (-1477) 16200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 5104 4597 5101 0 0) (f7 0 4097 2861 2510 2891 4165 6998) (f7 5027 2861 1869 1673 1869 2905 5157) (f7 4545 2510 1673 1477 1673 2573 4662) (f7 5049 2877 1869 1673 1885 2926 5194) (f7 0 4134 2891 2542 2921 4195 0) (f7 0 0 5173 4698 5294 6985 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-165) (-221) (-261) 0 0) (f7 0 (-101) (-173) (-229) (-269) (-293) (-301)) (f7 (-5) (-93) (-165) (-221) (-261) (-285) (-293)) (f7 19 (-69) (-141) (-197) (-237) (-261) (-269)) (f7 59 (-29) (-101) (-157) (-197) (-221) (-229)) (f7 0 27 (-45) (-101) (-141) (-165) 0) (f7 0 0 27 (-29) (-69) (-93) 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 74 137 288 0 0) (f7 0 384 264 192 168 192 168) (f7 480 97 192 120 (-243) 120 96) (f7 189 4 133 (-739) 37 61 72) (f7 301 181 109 37 13 37 0) (f7 0 156 84 60 37 95 0) (f7 0 0 60 36 47 23 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 289 29 193 0 0) (f7 0 85 169 (-104) 73 49 60) (f7 43 217 97 25 (-351) (-23) (-12)) (f7 312 145 (-599) (-47) (-599) (-47) (-36)) (f7 240 120 1 (-599) (-95) (-71) (-61)) (f7 0 48 (-24) (-48) (-71) (-13) 0) (f7 0 0 (-48) (-72) (-96) (-72) 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-193) (-113) (-1) 0 0) (f7 0 (-449) (-401) (-321) (-209) (-65) 111) (f7 (-641) (-625) (-577) (-497) (-385) (-241) (-65)) (f7 (-785) (-769) (-721) (-641) (-529) (-385) (-209)) (f7 (-897) (-881) (-833) (-753) (-641) (-497) (-321)) (f7 0 (-961) (-913) (-833) (-721) (-577) 0) (f7 0 0 (-961) (-881) (-769) (-625) 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-941) 0 (-944) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-904) 0 (-923) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-124) (-205) 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 (-16) 0 0 0 (-1712) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 (-3) 0) (f7 0 0 (-73) (-105) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 2176 2080 2048 0 0) (f7 0 1856 1696 1600 1568 1600 1696) (f7 1664 1440 1280 1184 1152 1184 1280) (f7 1312 1088 928 832 800 832 928) (f7 1024 800 640 544 512 544 640) (f7 0 576 416 320 288 320 0) (f7 0 0 256 160 128 160 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 336 28 224 0 0) (f7 0 336 196 112 84 112 145) (f7 264 252 112 28 (-1228) 28 95) (f7 364 224 84 0 (-28) 0 67) (f7 280 140 56 28 0 28 95) (f7 0 112 28 0 28 81 0) (f7 0 0 56 28 56 109 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-4) 237 209 0 0) (f7 0 321 (-625) (-777) (-534) 97 151) (f7 433 237 97 13 (-15) 13 67) (f7 180 196 69 (-15) (-1599) (-15) 39) (f7 252 112 28 0 (-15) 13 67) (f7 0 84 0 (-28) 0 67 0) (f7 0 0 28 0 28 95 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-84) (-460) (-114) 0 0) (f7 0 (-84) (-20) 14 (-50) (-114) (-64)) (f7 (-567) (-20) 44 48 0 (-64) (-128)) (f7 (-36) 28 48 112 48 (-16) (-80)) (f7 (-100) (-36) 0 48 (-16) (-80) (-144)) (f7 0 (-100) (-50) (-16) (-80) (-383) 0) (f7 0 0 (-114) (-80) (-833) (-1552) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 144 80 114 0 0) (f7 0 144 80 16 50 100 164) (f7 144 80 (-188) (-48) 0 36 100) (f7 80 16 (-412) 16 (-48) (-28) 36) (f7 128 64 0 (-48) (-204) 20 84) (f7 0 114 50 (-21) 20 84 0) (f7 0 0 114 50 (-253) 148 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-454) (-526) (-454) 0 0) (f7 0 (-568) (-496) (-454) (-526) (-598) (-1913)) (f7 (-962) (-496) (-424) (-412) (-484) (-540) (-1092)) (f7 (-512) (-440) (-368) (-340) (-412) (-544) (-616)) (f7 (-584) (-512) (-454) (-668) (-484) (-561) (-633)) (f7 0 (-584) (-526) (-492) (-556) (-810) 0) (f7 0 0 (-1108) (-564) (-1229) (-1900) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 628 564 598 0 0) (f7 0 628 556 492 526 584 656) (f7 633 556 484 412 440 512 584) (f7 616 484 412 (-240) 0 440 512) (f7 548 540 484 0 224 496 568) (f7 0 598 526 439 496 568 0) (f7 0 0 454 526 303 526 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-1019) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-2198) (-1216) 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-2) 21 (-67) 0 0) (f7 0 (-2) 86 109 21 (-67) 7) (f7 64 86 174 161 73 7 (-385)) (f7 0 88 (-249) 174 161 (-33) (-262)) (f7 (-29) 59 109 86 73 (-15) (-103)) (f7 0 (-29) 21 (-2) (-9) (-97) 0) (f7 0 0 (-67) (-90) (-522) (-1097) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 97 90 67 0 0) (f7 0 97 9 2 (-21) 29 117) (f7 103 15 (-73) (-86) (-109) (-59) 29) (f7 121 (-73) (-161) (-73) (-86) (-88) 0) (f7 81 (-7) (-73) (-161) (-174) (-86) (-64)) (f7 0 67 (-21) (-220) (-86) 2 0) (f7 0 0 67 (-21) 2 90 0)
private def a0 : Fin 7 → ℤ := f7 69 (-115) 37 (-4) 0 (-36) (-32)
private def a1 : Fin 7 → ℤ := f7 105 69 73 32 36 0 4
private def a2 : Fin 7 → ℤ := f7 64 16 (-20) (-21) (-37) (-21) (-37)
private def b0 : Fin 7 → ℤ := f7 471 570 603 526 482 478 512
private def b1 : Fin 7 → ℤ := f7 (-7) (-48) 125 48 4 0 34
private def b2 : Fin 7 → ℤ := f7 16 (-57) (-105) (-121) (-105) (-60) (-101)
private def a3 : Fin 7 → ℤ := f7 (-48) 0 144 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 (-72) 0 0 0 (-97) 0
private def a6 : Fin 7 → ℤ := f7 1118 1118 1118 1022 1118 822 1118
private def a7 : Fin 7 → ℤ := f7 (-8) (-8) (-8) (-8) (-8) (-8) (-8)
private def a8 : Fin 7 → ℤ := f7 (-1110) (-1110) (-1110) (-1110) (-1110) (-1110) (-1110)
private def b3 : Fin 7 → ℤ := f7 2357 1829 1397 1061 821 536 629
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 (-3) (-3) 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 (-10) 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 (-96) 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 219 176 139 102 102 171 150
private def a10 : Fin 7 → ℤ := f7 61 24 (-18) (-56) (-56) 14 65
private def a11 : Fin 7 → ℤ := f7 13 0 (-13) (-26) (-29) (-32) (-56)
private def a12 : Fin 7 → ℤ := f7 5 2 (-22) (-46) (-86) (-99) (-112)
private def a13 : Fin 7 → ℤ := f7 43 19 6 3 0 (-13) (-26)
private def a14 : Fin 7 → ℤ := f7 69 56 43 30 27 24 (-48)
private def b9 : Fin 7 → ℤ := f7 169 55 (-3) (-28) 0 (-4) 24
private def b10 : Fin 7 → ℤ := f7 169 55 (-3) (-28) 0 (-4) 24
private def b11 : Fin 7 → ℤ := f7 (-23) (-8) (-20) (-35) (-46) (-49) (-43)
private def b12 : Fin 7 → ℤ := f7 14 (-1) (-13) (-14) 1 0 15
private def b13 : Fin 7 → ℤ := f7 5 (-10) (-21) (-32) (-29) (-30) (-15)
private def b14 : Fin 7 → ℤ := f7 (-19) 26 15 0 (-11) (-8) (-23)
private def a15 : Fin 7 → ℤ := f7 (-1278) (-1304) (-1258) (-1284) (-1280) (-1321) (-1347)
private def a16 : Fin 7 → ℤ := f7 1302 1276 1234 1208 1213 1187 1233
private def a17 : Fin 7 → ℤ := f7 56 47 45 25 24 15 0
private def a18 : Fin 7 → ℤ := f7 45 31 22 20 0 (-13) (-10)
private def b15 : Fin 7 → ℤ := f7 1551 1494 1494 1496 1497 1440 1421
private def b16 : Fin 7 → ℤ := f7 19 0 (-56) (-56) (-55) (-54) (-110)
private def b17 : Fin 7 → ℤ := f7 (-1499) (-1398) (-1415) (-1422) (-1440) (-1459) (-1499)
private def b18 : Fin 7 → ℤ := f7 59 19 0 (-19) (-39) (-43) (-59)
private def a19 : Fin 7 → ℤ := f7 (-1540) (-1253) 21 13 (-178) (-3) 187
private def a20 : Fin 7 → ℤ := f7 (-402) (-211) (-219) (-227) (-235) (-243) (-251)
private def a21 : Fin 7 → ℤ := f7 24 (-491) 8 0 (-8) (-16) (-24)
private def a22 : Fin 7 → ℤ := f7 16 8 0 (-8) (-16) (-24) (-32)
private def a23 : Fin 7 → ℤ := f7 96 80 80 72 64 56 48
private def b19 : Fin 7 → ℤ := f7 83 63 24 31 31 0 (-16)
private def b20 : Fin 7 → ℤ := f7 (-907) (-923) (-943) (-939) (-969) (-985) (-1016)
private def b21 : Fin 7 → ℤ := f7 856 843 812 796 499 398 719
private def b22 : Fin 7 → ℤ := f7 221 205 192 189 159 143 112
private def b23 : Fin 7 → ℤ := f7 (-31) (-61) (-77) (-108) (-124) (-137) (-140)
private def a24 : Fin 7 → ℤ := f7 (-1134) (-1150) (-1148) (-1170) (-1164) (-1180) (-1174)
private def a25 : Fin 7 → ℤ := f7 14 20 (-27) 0 (-16) (-10) (-32)
private def a26 : Fin 7 → ℤ := f7 0 6 (-29) (-14) (-30) (-24) (-72)
private def b24 : Fin 7 → ℤ := f7 34 26 8 0 (-40) (-42) (-83)
private def b25 : Fin 7 → ℤ := f7 77 68 34 26 2 0 (-40)
private def b26 : Fin 7 → ℤ := f7 (-2) (-42) (-51) (-68) (-77) (-111) (-119)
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
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 2 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -301 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 6 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 4 * ((-8 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -1041 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 0 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 8 * ((-10 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 7 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 67 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 12 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -48 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun s => 6 * s ^ 2), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 6 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 177 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 10 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 10 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, (-10), fun _ => 0), (4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 4 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 12 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -1174 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 2, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 512 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 12 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 629 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 6 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun s => 3 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 3 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun s => 10 * s ^ 2), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 10 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, (-2), fun _ => 0), (4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 4 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 12 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -42 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 90784 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 139104 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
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
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 229888 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -301 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_7, Yf_35, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -1041 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_1, Yf_41, Yf_5, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_7, Yf_5, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 67 := by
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
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (12 * Sx q 21 ^ 2) ≤ -48 := by
    convert chainVal_zero_le_dpList xq sx1 (-48) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2) ≤ 177 := by
    convert chainVal_zero_le_dpList xq sx2 177 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (4 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_1, Xf_7]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ -1174 := by
    convert chainVal_zero_le_dpList xq sx5 (-1174) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 512 := by
    convert chainVal_zero_le_dpList yq sy0 512 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 629 := by
    convert chainVal_zero_le_dpList yq sy1 629 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (6 * Sy q 14 ^ 2 + 3 * Sy q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy2 3 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (4 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_1, Yf_7]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ -42 := by
    convert chainVal_zero_le_dpList yq sy5 (-42) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_1, Yf_41, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (m6 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m13 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m15 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m10 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 12 * Sx q 21 ^ 2 + 6 * Sx q 14 ^ 2 + 6 * Sx q 7 ^ 2 + 10 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 12 * Sy q 21 ^ 2 + 6 * Sy q 14 ^ 2 + 3 * Sy q 7 ^ 2 + 10 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 104 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-4572) (-3804) (-3548) (-2374) 1 0 1) (f7 346 (-2519) 1 (-2716) 33488 (-3362) 1) (f7 0 1 (-5537) 33904 (-4897) 34320 1) (f7 (-3227) 0 57888 (-3522) (-1361) 0 2) (f7 (-4572) 40976 (-4572) 1 0 0 4729) (f7 58464 (-4572) 0 1 39312 (-4572) 59040) (f7 (-4572) 6089 35568 (-3297) (-4572) 64800 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 19083 16955 18987 26269 0) (f7 0 15078 10134 8732 10171 15115 0) (f7 18950 10134 6140 5356 6140 10171 19103) (f7 17048 8732 5356 4572 5356 8825 17125) (f7 19096 10246 6140 5356 6140 10284 19201) (f7 0 15190 10246 8809 10284 15228 0) (f7 0 0 19422 17363 19555 26291 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 629 469 373 341 0) (f7 0 885 661 501 405 373 0) (f7 1269 981 757 597 501 469 501) (f7 1429 1141 917 757 661 629 661) (f7 1653 1365 1141 981 885 853 885) (f7 0 1653 1429 1269 1173 1141 0) (f7 0 0 1781 1621 1525 1493 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 1196 2339 1292 2339 0) (f7 0 2627 1266 892 1228 1859 0) (f7 1330 1266 (-68) (-1060) 1404 1228 1177) (f7 1455 892 (-1060) (-2052) (-1060) 798 1379) (f7 2389 1884 1404 (-1060) (-68) 1116 1078) (f7 0 1537 1333 814 1116 1500 0) (f7 0 0 858 1141 1045 1141 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-1323) (-181) (-277) (-181) 0) (f7 0 (-870) (-1254) (-661) (-1291) (-661) 0) (f7 (-1190) (-252) (-2588) (-3580) (-1116) (-1020) (-1343)) (f7 (-1064) (-1628) (-3580) (-1308) (-3580) (-1308) (-1141)) (f7 (-1336) (-1366) (-1116) (-3580) (-1500) (-1404) (-1429)) (f7 0 (-899) (-1366) (-1705) (-1404) (-1020) 0) (f7 0 0 (-1662) (-1379) (-1795) (-1379) 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 2880 3328 3904 4608 0) (f7 0 1856 2176 2624 3200 3904 0) (f7 1088 1280 1600 2048 2624 3328 4160) (f7 640 832 1152 1600 2176 2880 3712) (f7 320 512 832 1280 1856 2560 3392) (f7 0 320 640 1088 1664 2368 0) (f7 0 0 576 1024 1600 2304 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 1985 1906 1985 2064 0) (f7 0 2144 470 1826 336 1948 0) (f7 2619 2223 (-1921) 1710 (-2017) 1710 1948) (f7 2820 47 1868 1630 (-3291) 1630 1868) (f7 2900 688 (-1823) (-3246) (-1919) 493 1948) (f7 0 2144 470 1948 1868 1948 0) (f7 0 0 2582 2344 2265 2344 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 37 (-42) 37 275 0) (f7 0 196 (-3503) (-122) (-42) (-1061) 0) (f7 581 275 37 (-79) (-7037) (-79) 0) (f7 910 (-2948) (-8215) (-159) (-8311) (-4261) (-79)) (f7 1110 (-2306) 159 (-8266) (-159) (-3563) 0) (f7 0 301 397 159 (-3531) (-956) 0) (f7 0 0 793 555 (-281) 502 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 587 925 816 925 0) (f7 0 1250 708 (-3139) 275 383 0) (f7 1683 (-2536) (-5475) (-6858) (-50) (-2386) 310) (f7 1191 (-3221) (-6778) (-50) (-6644) (-50) 201) (f7 173 (-2550) 0 (-108) (-5243) (-2400) 310) (f7 0 (-301) (-108) (-217) (-108) (-151) 0) (f7 0 0 0 (-108) 0 251 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-158) 723 615 (-223) 0) (f7 0 (-587) (-2576) 182 (-2480) 182 0) (f7 1482 (-2738) 182 (-143) (-251) (-143) 108) (f7 990 (-3422) (-6979) (-8426) (-360) (-3328) 0) (f7 665 (-2752) (-5578) (-310) (-251) (-143) 108) (f7 0 15 (-2491) (-3285) (-2395) (-352) 0) (f7 0 0 (-201) (-310) (-201) 50 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-586) 246 (-490) (-3883) 0) (f7 0 1788 1884 1990 1846 790 0) (f7 (-452) 1884 2140 2246 2102 1846 (-605)) (f7 153 1990 2283 3014 1478 1990 77) (f7 (-598) 1771 2027 1478 1990 1734 (-703)) (f7 0 1515 1771 1990 1734 678 0) (f7 0 0 (-924) (-161) (-1057) (-3905) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-1478) (-1734) (-1515) (-1259) 0) (f7 0 (-1478) (-1734) (-1990) (-1771) (-1515) 0) (f7 (-1478) (-1734) (-2502) (-3676) (-2780) (-1771) (-2303)) (f7 (-1734) (-1990) (-3676) (-4572) (-3676) (-2105) (-1734)) (f7 (-1590) (-1846) (-2780) (-3676) (-2780) (-1884) (-1628)) (f7 0 (-1750) (-1846) (-1990) (-1884) (-1788) 0) (f7 0 0 (-1590) (-2243) (-2755) (-4451) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 1606 182 1606 1526 0) (f7 0 700 1564 1606 1526 662 0) (f7 1717 1564 1478 1766 1512 1526 (-605)) (f7 1429 1717 1766 326 902 1512 1224) (f7 (-598) 1451 1739 902 1478 1414 (-703)) (f7 0 1163 1451 1529 1414 550 0) (f7 0 0 (-924) 1241 1529 1414 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-1529) (-1241) (-1163) (-3597) 0) (f7 0 (-1126) (-1414) (-1756) (-1451) (-1163) 0) (f7 (-1126) (-1414) (-2652) (-3612) (-2652) (-1451) (-1163)) (f7 (-1224) (-1756) (-1224) (-4572) (-3612) (-1849) (-1429)) (f7 (-1238) (-1526) (-2652) (-3612) (-1478) (-1564) (-1717)) (f7 0 (-1238) (-1526) (-1606) (-1564) (-1276) 0) (f7 0 0 (-1982) (-1318) (-1606) (-3619) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 5216 5259 5364 5877 0) (f7 0 5216 5374 5838 5877 5720 0) (f7 5524 5681 5838 (-40) 5487 3709 5444) (f7 5644 5524 (-52) 5487 0 2957 5287) (f7 5487 5644 1344 5644 1396 5547 5390) (f7 0 5172 3631 5487 5329 5390 0) (f7 0 0 5172 5329 5090 5547 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-517) 218 376 0) (f7 0 0 61 (-97) 61 (-97) 0) (f7 0 (-3734) (-7267) (-254) (-97) (-254) (-97)) (f7 103 0 61 (-134) (-291) (-134) (-254)) (f7 (-54) (-3785) (-7206) (-291) (-7174) (-291) (-134)) (f7 0 (-330) (-2913) (-3945) (-291) (-134) 0) (f7 0 0 (-330) (-740) (-432) 331 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-2463) (-2783) (-3083) (-6925) 0) (f7 0 (-3174) (-2694) (-2431) (-2731) (-3083) 0) (f7 (-2817) (-2694) (-2342) (-3868) (-3164) (-2731) (-3083)) (f7 (-3656) (-2780) (-3868) (-4572) (-3868) (-2873) (-3225)) (f7 (-3158) (-2806) (-3164) (-3868) (-2492) (-2844) (-3196)) (f7 0 (-3158) (-2806) (-2838) (-2844) (-3196) 0) (f7 0 0 (-4542) (-3190) (-4675) (-6947) 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 3196 3190 3158 3510 0) (f7 0 3196 2844 2838 2806 3158 0) (f7 3196 2524 902 (-186) 902 2806 3158) (f7 3225 2873 (-186) (-1274) 2694 2780 3021) (f7 3083 2731 902 (-186) 902 2694 2817) (f7 0 3083 2731 1977 2694 3046 0) (f7 0 0 3083 2783 2463 1343 0)
private def a0 : Fin 7 → ℤ := f7 (-347) (-37) 98 (-135) 0 (-233) (-98)
private def a1 : Fin 7 → ℤ := f7 430 197 332 98 233 0 135
private def a2 : Fin 7 → ℤ := f7 256 64 0 (-34) (-146) (-48) (-152)
private def b0 : Fin 7 → ℤ := f7 3931 3904 3877 3724 3743 3716 3689
private def b1 : Fin 7 → ℤ := f7 3899 3872 3845 3756 3711 3684 3657
private def b2 : Fin 7 → ℤ := f7 64 0 (-256) (-133) (-101) (-37) (-12)
private def a3 : Fin 7 → ℤ := f7 0 (-596) 658 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-2383) (-2522) (-2493) (-2547) (-2602) (-2657) (-2712)
private def a5 : Fin 7 → ℤ := f7 165 38 55 0 (-55) (-110) (-165)
private def a6 : Fin 7 → ℤ := f7 (-275) (-330) (-385) (-824) (-494) (-549) (-604)
private def a7 : Fin 7 → ℤ := f7 165 110 55 0 (-55) (-110) (-165)
private def a8 : Fin 7 → ℤ := f7 55 220 165 110 55 0 (-1264)
private def b3 : Fin 7 → ℤ := f7 10564 8491 6802 5636 4715 4317 4164
private def b4 : Fin 7 → ℤ := f7 (-410) (-372) (-333) (-294) (-256) (-217) (-1260)
private def b5 : Fin 7 → ℤ := f7 (-77) (-256) 0 39 77 (-72) 155
private def b6 : Fin 7 → ℤ := f7 6062 5151 6279 6318 6357 6395 6434
private def b7 : Fin 7 → ℤ := f7 (-3456) (-3418) (-3379) (-3340) (-3302) (-3263) (-3224)
private def b8 : Fin 7 → ℤ := f7 (-3132) (-3016) (-2978) (-2939) (-2901) (-2862) (-3210)
private def a9 : Fin 7 → ℤ := f7 66 17 1 (-14) 13 52 146
private def a10 : Fin 7 → ℤ := f7 15 0 (-49) (-64) (-37) 2 96
private def a11 : Fin 7 → ℤ := f7 0 1 11 13 14 24 14
private def a12 : Fin 7 → ℤ := f7 (-10) (-21) (-10) (-39) (-37) (-39) (-37)
private def a13 : Fin 7 → ℤ := f7 (-27) (-37) (-27) (-25) (-24) (-14) (-13)
private def a14 : Fin 7 → ℤ := f7 (-42) (-11) (-1) 0 1 11 1
private def b9 : Fin 7 → ℤ := f7 (-37) 3 (-19) 22 0 (-22) 19
private def b10 : Fin 7 → ℤ := f7 (-39) 1 (-21) (-364) (-2) (-24) 17
private def b11 : Fin 7 → ℤ := f7 (-125) (-1) 0 (-57) (-115) (-153) (-225)
private def b12 : Fin 7 → ℤ := f7 (-1856) (-1895) (-1952) (-2010) (-172) 0 (-57)
private def b13 : Fin 7 → ℤ := f7 115 57 0 (-39) (-37) (-36) 21
private def b14 : Fin 7 → ℤ := f7 (-288) (-1) 0 (-57) (-115) (-153) (-921)
private def a15 : Fin 7 → ℤ := f7 208 114 83 52 0 (-10) (-86)
private def a16 : Fin 7 → ℤ := f7 125 115 63 32 1 (-862) (-60)
private def a17 : Fin 7 → ℤ := f7 156 78 100 22 (-13) (-34) (-130)
private def a18 : Fin 7 → ℤ := f7 96 0 (-22) (-56) (-134) (-112) (-312)
private def b15 : Fin 7 → ℤ := f7 (-49) (-37) 0 (-43) (-52) (-95) (-83)
private def b16 : Fin 7 → ℤ := f7 52 9 0 (-43) (-31) 6 (-37)
private def b17 : Fin 7 → ℤ := f7 (-376) (-341) (-376) (-362) (-413) (-435) (-1614)
private def b18 : Fin 7 → ℤ := f7 432 410 250 373 338 373 376
private def a19 : Fin 7 → ℤ := f7 9256 7574 2499 4976 4066 3401 3010
private def a20 : Fin 7 → ℤ := f7 (-2812) (-2819) (-2844) (-2858) (-2882) (-2896) (-2914)
private def a21 : Fin 7 → ℤ := f7 126 101 88 63 56 31 14
private def a22 : Fin 7 → ℤ := f7 10 (-4) (-28) (-42) (-67) (-81) (-98)
private def a23 : Fin 7 → ℤ := f7 39 18 0 (-21) (-39) (-53) (-77)
private def b19 : Fin 7 → ℤ := f7 1186 481 128 (-69) (-5) 27 958
private def b20 : Fin 7 → ℤ := f7 (-427) (-434) (-504) (-473) (-537) (-528) (-597)
private def b21 : Fin 7 → ℤ := f7 528 458 394 403 334 (-1627) (-2649)
private def b22 : Fin 7 → ℤ := f7 280 289 225 234 170 179 110
private def b23 : Fin 7 → ℤ := f7 (-46) (-115) (-179) (-170) (-234) (-225) (-289)
private def a24 : Fin 7 → ℤ := f7 161 101 50 0 (-60) (-12) (-62)
private def a25 : Fin 7 → ℤ := f7 220 170 120 59 9 58 (-306)
private def a26 : Fin 7 → ℤ := f7 (-9) (-69) (-120) (-170) (-346) (-182) (-232)
private def b24 : Fin 7 → ℤ := f7 40 70 37 5 2 (-23) 0
private def b25 : Fin 7 → ℤ := f7 68 66 (-222) 0 (-260) 28 (-5)
private def b26 : Fin 7 → ℤ := f7 (-31) (-33) (-66) (-98) (-258) (-70) (-103)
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
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 8 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 341 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 24 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 16 * ((-6 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 19 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1883 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 27 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -103 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 39 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 5396 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 4 * s ^ 2), (7, a2, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 149 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 48 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun s => 13 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -2873 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun s => 4 * s ^ 2), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 8 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun _ => 0), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 40 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 136 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, (-8), fun s => 32 * s ^ 2), (4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 16 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 48 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -11 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 4 * s ^ 2), (7, b2, 2, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 7407 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 48 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun s => 9 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3951 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 4 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun s => 14 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 7 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun _ => 0), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 40 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 24 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 0, fun s => 32 * s ^ 2), (4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 16 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 48 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 396767 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 502383 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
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
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 899150 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 341 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_7, Yf_35, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_13, Xf_1, Yf_41, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 19 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 1883 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 27 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -103 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 39 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 5396 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (4 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 149 := by
    convert chainVal_zero_le_dpList xq sx0 149 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (48 * Sx q 21 ^ 2 + 13 * Sx q 7 ^ 2) ≤ -2873 := by
    convert chainVal_zero_le_dpList xq sx1 (-2873) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (4 * Sx q 14 ^ 2 + 2 * Sx q 7 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList xq sx2 8 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (40 * Sx q 11 ^ 2) ≤ 136 := by
    convert chainVal_zero_le_dpList xq sx3 136 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_13, Xf_1, Xf_7]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -11 := by
    convert chainVal_zero_le_dpList xq sx5 (-11) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (4 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 7407 := by
    convert chainVal_zero_le_dpList yq sy0 7407 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (48 * Sy q 21 ^ 2 + 9 * Sy q 7 ^ 2) ≤ 3951 := by
    convert chainVal_zero_le_dpList yq sy1 3951 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (4 * Sy q 14 ^ 2 + 14 * Sy q 7 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy2 7 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (40 * Sy q 11 ^ 2) ≤ 24 := by
    convert chainVal_zero_le_dpList yq sy3 24 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_13, Yf_1, Yf_7]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_1, Yf_41, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (a19 (xq 14) + b19 (yq 14)) + (m6 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m12 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m14 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m9 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m13 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m15 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 19 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 27 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 39 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 48 * Sx q 21 ^ 2 + 13 * Sx q 7 ^ 2 + 4 * Sx q 14 ^ 2 + 2 * Sx q 7 ^ 2 + 40 * Sx q 11 ^ 2 + 32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 4 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 48 * Sy q 21 ^ 2 + 9 * Sy q 7 ^ 2 + 4 * Sy q 14 ^ 2 + 14 * Sy q 7 ^ 2 + 40 * Sy q 11 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 416 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-8152) (-7384) (-7091) (-5950) (-7176) 0 1) (f7 (-2986) (-4820) 1 (-6621) 33488 1 (-1775)) (f7 0 1 (-7383) 33904 (-6679) 34320 1) (f7 (-3166) (-6482) 57888 (-9474) 0 (-4984) 1) (f7 (-8152) 40976 (-8152) (-2700) (-3073) (-5310) 1) (f7 58464 (-8152) (-5374) (-8819) 39312 (-8152) 59040) (f7 (-8152) 2353 35568 (-3508) (-8152) 64800 (-6570))
private def V : Fin 49 → ℤ := f49 (f7 0 0 22525 20653 22580 0 0) (f7 0 18654 13710 12275 13768 18836 30152) (f7 22398 13710 9720 8936 9720 13823 22816) (f7 20468 12275 8936 8152 8936 12447 20850) (f7 22444 13752 9720 8936 9720 13864 22914) (f7 0 18751 13807 12374 13864 18933 30182) (f7 0 0 22872 20923 23371 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-2836) (-3060) (-3220) 0 0) (f7 0 (-2580) (-2868) (-3092) (-3252) (-3348) (-3380)) (f7 (-2196) (-2548) (-2836) (-3060) (-3220) (-3316) (-3348)) (f7 (-2100) (-2452) (-2740) (-2964) (-3124) (-3220) (-3252)) (f7 (-1940) (-2292) (-2580) (-2804) (-2964) (-3060) (-3092)) (f7 0 (-2068) (-2356) (-2580) (-2740) (-2836) (-2868)) (f7 0 0 (-2068) (-2292) (-2452) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 1514 151 0 0 0) (f7 0 374 842 701 413 317 339) (f7 182 (-10) (-1347) (-2339) 125 (-122) 51) (f7 337 (-350) (-2339) (-3331) (-2339) (-67) (-45)) (f7 746 266 (-1347) (-163) (-1347) (-163) (-141)) (f7 0 362 74 (-67) (-163) 96 (-45)) (f7 0 0 (-22) (-118) (-288) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 219 1536 1248 0 0) (f7 0 538 154 (-187) 768 598 502) (f7 346 813 (-1184) 384 288 310 214) (f7 500 525 237 (-3168) 0 96 118) (f7 909 429 (-1184) (-2176) (-96) 0 22) (f7 0 525 237 (-286) 0 259 118) (f7 0 0 141 45 67 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-195) (-3) 317 0 0) (f7 0 (-963) (-899) (-707) (-387) 61 637) (f7 (-1475) (-1539) (-1475) (-1283) (-963) (-515) 61) (f7 (-1923) (-1987) (-1923) (-1731) (-1411) (-963) (-387)) (f7 (-2243) (-2307) (-2243) (-2051) (-1731) (-1283) (-707)) (f7 0 (-2499) (-2435) (-2243) (-1923) (-1475) (-899)) (f7 0 0 (-2499) (-2307) (-1987) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 318 229 318 0 0) (f7 0 318 52 (-37) 52 177 (-89)) (f7 672 229 (-3804) (-125) (-3749) 52 177) (f7 760 318 (-5074) (-6290) 52 0 89) (f7 1026 583 318 (-4922) (-3652) 89 177) (f7 0 1026 760 672 443 354 443) (f7 0 0 193 1151 (-250) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-89) 0 0 0) (f7 0 177 (-89) (-4530) (-89) 37 125) (f7 708 266 0 (-8793) (-177) (-2552) (-140)) (f7 974 531 266 0 (-8798) (-3620) (-229)) (f7 1240 797 531 125 (-7041) (-2496) (-140)) (f7 0 (-983) (-3648) 391 125 (-30) 125) (f7 0 0 1277 834 568 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 8704 8320 8192 0 0) (f7 0 7424 6784 6400 6272 6400 6784) (f7 6656 5760 5120 4736 4608 4736 5120) (f7 5248 4352 3712 3328 3200 3328 3712) (f7 4096 3200 2560 2176 2048 2176 2560) (f7 0 2304 1664 1280 1152 1280 1664) (f7 0 0 1024 640 512 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 1495 1388 521 0 0) (f7 0 1068 747 641 (-2019) (-149) 650) (f7 1068 534 214 (-6864) 214 223 329) (f7 747 214 (-107) (-214) (-107) (-2953) 223) (f7 384 107 (-5494) (-6766) (-214) 9 329) (f7 0 214 (-107) (-214) (-107) 214 436) (f7 0 0 0 (-107) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 3695 3588 2721 0 0) (f7 0 1777 (-260) 2841 181 2052 2315) (f7 2532 (-401) (-3391) 2307 (-2892) (-56) 2530) (f7 2948 (-1038) (-4680) 1987 (-4181) 2316 2423) (f7 2584 (-344) 1987 1880 1987 0 2530) (f7 0 2032 2094 1987 2094 2414 2636) (f7 0 0 2200 2094 2200 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-2182) (-1606) (-2237) 0 0) (f7 0 (-903) 153 297 96 0 (-5920)) (f7 (-2055) 153 409 553 297 41 (-2472)) (f7 112 368 624 (-768) (-256) 244 (-1802)) (f7 368 112 313 (-256) 256 0 (-2570)) (f7 0 (-144) 57 244 0 (-256) (-5950)) (f7 0 0 (-2528) 57 (-3027) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 199 (-57) 199 0 0) (f7 0 256 0 (-244) (-57) 144 (-112)) (f7 256 0 (-256) (-1945) (-368) (-112) (-368)) (f7 (-38) (-244) (-1945) (-2841) (-1945) (-368) (-112)) (f7 215 (-41) (-297) (-1945) (-1049) (-153) (-803)) (f7 0 0 (-96) (-297) (-153) 103 (-3031)) (f7 0 0 (-761) (-41) 103 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-519) (-231) 0 0 0) (f7 0 (-519) (-231) 0 (-288) (-1277) (-5792)) (f7 (-519) (-231) 57 288 (-55) (-343) (-2536)) (f7 (-1548) 16 (-896) (-1472) (-896) (-314) (-1930)) (f7 (-2164) (-272) (-39) (-896) (-96) (-384) (-2634)) (f7 0 (-560) (-327) (-254) (-384) (-1373) (-5822)) (f7 0 0 (-254) (-2003) (-3091) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 672 542 254 0 0) (f7 0 672 384 254 327 560 (-2106)) (f7 416 384 96 (-1817) 39 272 (-1)) (f7 602 76 (-1817) (-2777) (-1817) (-16) 272) (f7 371 343 0 (-1817) (-857) 231 519) (f7 0 576 288 0 231 519 (-2135)) (f7 0 0 0 231 519 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 2117 2201 2117 0 0) (f7 0 1783 2034 1950 96 1950 1867) (f7 1783 57 1950 1867 1783 1867 1783) (f7 1867 (-573) (-3656) 1783 1867 1783 1700) (f7 1783 1700 1783 (-3608) 1783 1700 1616) (f7 0 1783 0 1616 1700 1783 1700) (f7 0 0 1783 1700 1616 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 167 84 0 0 0) (f7 0 (-1085) 84 167 (-3685) 0 84) (f7 167 84 0 84 (-7112) 84 0) (f7 84 0 (-8974) 0 (-84) (-4766) (-647)) (f7 0 (-84) 0 (-84) (-7097) (-3609) 0) (f7 0 (-167) (-3782) (-334) (-3752) (-167) 84) (f7 0 0 (-334) (-418) (-334) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-140) 103 (-1218) 0 0) (f7 0 (-112) 212 455 154 (-198) 99) (f7 (-1036) 240 (-262) (-966) (-262) 99 (-253)) (f7 30 382 944 0 803 0 (-352)) (f7 (-1081) 240 592 0 (-262) 58 (-294)) (f7 0 (-112) 240 61 58 (-294) 58) (f7 0 0 (-1510) (-1048) (-2008) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-297) (-172) (-352) 0 0) (f7 0 (-170) (-842) (-1279) (-704) (-352) 0) (f7 (-170) (-842) (-2468) (-704) (-2468) (-704) (-588)) (f7 (-112) (-1279) (-3556) (-4644) (-3556) (-1451) (-494)) (f7 (-211) (-563) (-2468) (-3556) (-2468) (-704) (-352)) (f7 0 (-266) (-618) (-1377) (-676) (-352) 0) (f7 0 0 (-266) (-566) (-324) 0 0)
private def a0 : Fin 7 → ℤ := f7 333 86 247 0 150 (-265) 64
private def a1 : Fin 7 → ℤ := f7 599 351 513 265 415 0 329
private def a2 : Fin 7 → ℤ := f7 256 63 0 (-58) (-97) (-33) (-13)
private def b0 : Fin 7 → ℤ := f7 222 243 264 0 (-235) (-214) (-193)
private def b1 : Fin 7 → ℤ := f7 457 478 499 235 0 21 42
private def b2 : Fin 7 → ℤ := f7 0 (-243) (-435) (-499) (-435) (-425) (-382)
private def a3 : Fin 7 → ℤ := f7 (-167) 0 551 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-2586) (-2611) (-2636) (-2661) (-2686) (-2711) (-2736)
private def a5 : Fin 7 → ℤ := f7 257 0 207 177 157 (-248) 107
private def a6 : Fin 7 → ℤ := f7 2379 2259 2329 2304 2279 2254 2229
private def a7 : Fin 7 → ℤ := f7 225 200 175 150 125 100 75
private def a8 : Fin 7 → ℤ := f7 (-1038) 25 0 (-25) (-50) (-75) (-200)
private def b3 : Fin 7 → ℤ := f7 3376 1295 (-397) (-1704) (-2622) (-3173) (-3323)
private def b4 : Fin 7 → ℤ := f7 112 154 179 216 241 277 (-846)
private def b5 : Fin 7 → ℤ := f7 (-154) (-135) (-87) (-62) (-25) 0 36
private def b6 : Fin 7 → ℤ := f7 (-367) (-331) (-294) (-269) (-233) (-1289) (-171)
private def b7 : Fin 7 → ℤ := f7 (-87) (-62) (-25) 0 36 62 98
private def b8 : Fin 7 → ℤ := f7 (-135) (-25) 0 36 62 98 (-11)
private def a9 : Fin 7 → ℤ := f7 43 0 (-4) (-47) (-52) (-25) (-30)
private def a10 : Fin 7 → ℤ := f7 91 47 43 0 (-4) 22 (-1118)
private def a11 : Fin 7 → ℤ := f7 6 12 0 4 9 13 (-23)
private def a12 : Fin 7 → ℤ := f7 29 33 (-2) (-1806) (-1817) (-1837) (-1849)
private def a13 : Fin 7 → ℤ := f7 1 (-35) (-46) (-42) (-38) (-34) (-45)
private def a14 : Fin 7 → ℤ := f7 (-37) (-1) (-13) (-9) (-4) 0 (-36)
private def b9 : Fin 7 → ℤ := f7 (-63) (-37) 0 (-154) (-117) (-213) (-176)
private def b10 : Fin 7 → ℤ := f7 8 382 419 265 303 206 243
private def b11 : Fin 7 → ℤ := f7 (-4820) (-3949) (-4008) (-4068) (-4127) (-4184) (-4244)
private def b12 : Fin 7 → ℤ := f7 3832 3773 3713 3654 3713 3119 3713
private def b13 : Fin 7 → ℤ := f7 117 57 (-2) (-62) (-119) (-179) (-119)
private def b14 : Fin 7 → ℤ := f7 0 179 119 60 0 (-57) (-236)
private def a15 : Fin 7 → ℤ := f7 (-17) 30 77 15 62 0 (-208)
private def a16 : Fin 7 → ℤ := f7 92 30 (-32) 15 (-47) 0 47
private def a17 : Fin 7 → ℤ := f7 0 14 (-15) (-44) (-53) (-84) (-114)
private def a18 : Fin 7 → ℤ := f7 99 67 35 29 0 (-29) (-15)
private def b15 : Fin 7 → ℤ := f7 188 (-38) 0 (-95) (-87) (-183) (-145)
private def b16 : Fin 7 → ℤ := f7 371 145 183 87 95 0 38
private def b17 : Fin 7 → ℤ := f7 107 116 19 28 (-38) (-66) (-226)
private def b18 : Fin 7 → ℤ := f7 0 (-160) (-188) (-255) (-246) (-342) (-382)
private def a19 : Fin 7 → ℤ := f7 51 67 10 25 (-32) (-16) 0
private def a20 : Fin 7 → ℤ := f7 0 16 (-41) (-25) (-83) (-83) (-140)
private def a21 : Fin 7 → ℤ := f7 207 (-1300) 166 108 124 140 83
private def a22 : Fin 7 → ℤ := f7 2493 2509 2452 2467 2410 2410 2353
private def a23 : Fin 7 → ℤ := f7 (-2467) (-2626) (-2537) (-2582) (-2566) (-2623) (-2618)
private def b19 : Fin 7 → ℤ := f7 (-1305) (-1413) (-1336) (-1259) (-1323) (-1390) (-1454)
private def b20 : Fin 7 → ℤ := f7 290 367 259 326 259 195 (-1408)
private def b21 : Fin 7 → ℤ := f7 (-326) (-392) (-456) (-523) (-587) (-1598) (-718)
private def b22 : Fin 7 → ℤ := f7 326 262 195 131 64 0 (-67)
private def b23 : Fin 7 → ℤ := f7 326 259 64 128 64 (-3) (-67)
private def a24 : Fin 7 → ℤ := f7 (-1504) 75 117 0 42 (-22) (-139)
private def a25 : Fin 7 → ℤ := f7 (-4979) (-4884) (-5103) (-4959) (-5023) (-4981) (-5098)
private def a26 : Fin 7 → ℤ := f7 4917 4959 4826 4884 4781 4863 4647
private def b24 : Fin 7 → ℤ := f7 (-8228) (-6825) (-6985) (-6910) (-7043) (-7007) (-7140)
private def b25 : Fin 7 → ℤ := f7 187 182 (-106) 85 (-48) 0 (-133)
private def b26 : Fin 7 → ℤ := f7 315 182 97 97 42 0 (-5)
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
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 8 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -3380 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 24 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 16 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ -2563 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 22 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 11 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 32 * ((-10 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 26 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2363 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 20 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1801 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -463 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 5 * s ^ 2), (7, a2, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 470 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 48 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -216 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun s => 1 * s ^ 2), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 106 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 19 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 40 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 16 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, (-10), fun _ => 0), (4, a20, 0, fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 16 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 48 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -21 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 5 * s ^ 2), (7, b2, 2, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -183 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 48 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun s => 9 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -3389 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 1 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun s => 14 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 35 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun _ => 0), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 40 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, (-2), fun _ => 0), (4, b20, 0, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 16 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -1258 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 48 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -6728 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 285731 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 642767 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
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
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 928498 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -3380 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_7, Yf_35, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -2563 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_5, Xf_1, Yf_47, Yf_5, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 22 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 11 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_7, Yf_5, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 2363 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 20 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 1801 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -463 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 470 := by
    convert chainVal_zero_le_dpList xq sx0 470 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (48 * Sx q 21 ^ 2 + 6 * Sx q 7 ^ 2) ≤ -216 := by
    convert chainVal_zero_le_dpList xq sx1 (-216) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (1 * Sx q 14 ^ 2 + 2 * Sx q 7 ^ 2) ≤ 106 := by
    convert chainVal_zero_le_dpList xq sx2 106 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (19 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx3 16 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_5, Xf_1, Xf_7]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -21 := by
    convert chainVal_zero_le_dpList xq sx5 (-21) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ -183 := by
    convert chainVal_zero_le_dpList yq sy0 (-183) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (48 * Sy q 21 ^ 2 + 9 * Sy q 7 ^ 2) ≤ -3389 := by
    convert chainVal_zero_le_dpList yq sy1 (-3389) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (1 * Sy q 14 ^ 2 + 14 * Sy q 7 ^ 2) ≤ 35 := by
    convert chainVal_zero_le_dpList yq sy2 35 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (40 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -1258 := by
    convert chainVal_zero_le_dpList yq sy4 (-1258) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_5, Yf_1, Yf_7]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -6728 := by
    convert chainVal_zero_le_dpList yq sy5 (-6728) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (m6 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m13 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m15 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m10 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 22 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 20 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 48 * Sx q 21 ^ 2 + 6 * Sx q 7 ^ 2 + 1 * Sx q 14 ^ 2 + 2 * Sx q 7 ^ 2 + 19 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 48 * Sy q 21 ^ 2 + 9 * Sy q 7 ^ 2 + 1 * Sy q 14 ^ 2 + 14 * Sy q 7 ^ 2 + 40 * Sy q 11 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 160 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-9296) (-6224) (-5200) (-475) (-4197) 0 699) (f7 9635 4720 0 (-1144) 133952 (-4175) 0) (f7 1 23437 (-6661) 135616 (-4357) 137280 1) (f7 15721 (-3162) 231552 0 1 3910 49647) (f7 (-9296) 163904 (-9296) 22912 9819 3110 20428) (f7 233856 (-9296) 3366 11446 157248 (-9296) 236160) (f7 (-9296) 33412 142272 7750 (-9296) 259200 (-2211))
private def V : Fin 49 → ℤ := f49 (f7 0 0 67088 59600 67088 0 0) (f7 95888 52112 31515 26032 31515 52112 97413) (f7 67653 31515 15568 12432 15568 31515 68197) (f7 59643 25936 12432 9296 12432 25936 59685) (f7 67643 31557 15568 12432 15568 31557 68290) (f7 0 52155 31557 25968 31557 52155 0) (f7 0 0 67952 59685 68431 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 11888 10992 10352 0 0) (f7 14320 12912 11760 10864 10224 9840 9712) (f7 14448 13040 11888 10992 10352 9968 9840) (f7 14832 13424 12272 11376 10736 10352 10224) (f7 15472 14064 12912 12016 11376 10992 10864) (f7 0 14960 13808 12912 12272 11888 0) (f7 0 0 14960 14064 13424 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-384) 0 0 0) (f7 (-8256) 1536 384 0 (-384) 0 (-9781)) (f7 (-1333) 384 (-6080) (-10048) (-768) (-384) (-1877)) (f7 (-427) (-43) (-10048) (-14016) (-1152) (-2240) 1152) (f7 (-811) (-427) (-6080) (-10048) (-6080) (-757) (-1970)) (f7 0 (-43) (-384) 0 (-757) 1536 0) (f7 0 0 768 (-469) 2304 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 768 427 811 0 0) (f7 384 1536 384 (-1525) 384 811 (-8971)) (f7 768 384 (-5269) (-9237) (-768) 384 2304) (f7 384 (-1429) (-1152) (-13205) (-9237) (-1429) 1920) (f7 0 53 (-5269) (-9237) (-768) 53 (-1160)) (f7 0 768 53 (-1461) 53 1536 0) (f7 0 0 1536 1920 (-1300) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 13568 14848 16640 0 0) (f7 9216 9472 10240 11520 13312 15616 18432) (f7 6400 6656 7424 8704 10496 12800 15616) (f7 4096 4352 5120 6400 8192 10496 13312) (f7 2304 2560 3328 4608 6400 8704 11520) (f7 0 1280 2048 3328 5120 7424 0) (f7 0 0 1280 2560 4352 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 719 479 719 0 0) (f7 1916 719 0 (-240) 0 630 391) (f7 1677 479 (-15315) (-479) (-240) (-4439) 151) (f7 1916 719 (-20931) (-240) (-88) (-7612) (-88)) (f7 799 (-5296) (-15222) (-19814) 151 (-4389) 151) (f7 0 (-277) (-5595) (-7733) (-5595) 630 0) (f7 0 0 3593 2786 2067 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 479 240 479 0 0) (f7 2156 958 240 0 (-240) 391 630) (f7 1916 719 0 (-240) (-27843) (-328) (-88)) (f7 2156 (-17887) 240 (-41439) (-34906) (-567) (-328)) (f7 2874 (-13216) (-27750) (-34283) (-88) (-328) (-88)) (f7 0 2874 2156 1349 630 391 0) (f7 0 0 3744 2546 1828 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 9216 12800 17408 0 0) (f7 2560 4096 6656 10240 14848 20480 27136) (f7 1024 2560 5120 8704 13312 18944 25600) (f7 512 2048 4608 8192 12800 18432 25088) (f7 1024 2560 5120 8704 13312 18944 25600) (f7 0 4096 6656 10240 14848 20480 0) (f7 0 0 9216 12800 17408 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 1567 394 2045 0 0) (f7 3779 (-1781) 4334 (-12104) (-8447) 788 1182) (f7 7092 4334 2364 (-26682) (-20679) (-394) 0) (f7 2941 3152 (-26927) 0 (-26449) (-12015) (-394)) (f7 3940 (-9311) 788 (-394) (-20586) (-394) 0) (f7 0 1576 (-8879) 0 (-394) 0 0) (f7 0 0 788 394 788 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 3461 2289 3940 0 0) (f7 4555 7880 5122 (-9421) (-5765) 1576 1970) (f7 2717 (-7111) 3940 (-25894) (-19891) 394 788) (f7 5910 3940 2758 (-31664) 394 0 394) (f7 4728 2758 (-20276) (-25801) 788 394 788) (f7 0 2364 1182 788 1182 1576 0) (f7 0 0 1576 1182 1576 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 2091 2315 (-8587) 0 0) (f7 (-21835) (-3979) 1067 2048 1067 (-3979) (-23360)) (f7 (-9152) 1067 1461 (-587) 2091 1067 (-9696)) (f7 (-6325) 1461 (-587) 6144 3072 2048 (-6368)) (f7 1461 1024 2048 (-587) 2048 1024 0) (f7 0 1461 1024 2048 1024 (-4021) 0) (f7 0 0 (-9451) (-6368) 2048 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-2048) (-1024) 0 0 0) (f7 (-11637) 0 (-1024) (-2261) (-1024) (-1461) (-437)) (f7 0 (-1024) (-4096) (-8821) (-5237) (-1024) (-4107)) (f7 (-2272) (-2048) (-8821) (-12405) (-5120) (-2048) (-2315)) (f7 (-43) (-1067) (-5237) (-8821) (-5237) (-1067) (-43)) (f7 0 (-1504) (-1067) (-2048) (-1067) (-1504) 0) (f7 0 0 (-3861) (-2315) (-2091) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-1109) (-6283) (-1109) 0 0) (f7 43 (-1109) 43 1195 43 (-4235) (-22336)) (f7 (-8896) 43 1195 43 1195 43 (-9440)) (f7 (-6325) 181 (-2635) 1195 43 1152 (-6368)) (f7 (-8885) 0 1152 (-2635) 1152 0 (-9533)) (f7 0 (-1152) 0 1152 0 (-4277) 0) (f7 0 0 (-9195) 0 (-9673) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1152 0 0) (f7 2304 331 0 (-1152) 0 1152 (-10091)) (f7 (-1259) 0 (-4981) (-8821) (-4981) 0 1152) (f7 (-224) (-1152) (-8821) 1109 (-43) (-1397) 971) (f7 (-1248) (-43) (-1195) (-8821) (-1195) (-43) (-1896)) (f7 0 1109 (-43) (-1195) (-43) 1109 0) (f7 0 0 1109 (-43) 1109 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-142) (-118) (-142) 0 0) (f7 (-71) (-95) (-118) (-95) (-118) (-95) (-71)) (f7 (-95) (-71) (-95) (-71) (-47) (-71) (-95)) (f7 (-71) (-47) (-24) (-47) (-24) (-8919) (-71)) (f7 0 24 47 (-24) (-47) (-118) (-142)) (f7 0 0 24 0 (-71) (-142) 0) (f7 0 0 47 24 (-47) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-118) (-142) (-166) 0 0) (f7 47 (-24) (-15348) (-118) (-142) (-118) (-95)) (f7 (-24) (-47) (-71) (-35534) (-28460) (-14041) (-118)) (f7 (-3069) (-19149) (-35627) (-118) (-35243) (-18381) (-95)) (f7 (-24) (-14805) (-28798) (-47) (-28414) (-14037) (-24)) (f7 0 (-24) (-47) (-24) 0 (-24) 0) (f7 0 0 24 0 24 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-4405) (-2869) (-4405) 0 0) (f7 (-15349) (-1333) 1408 1451 1408 0 1408) (f7 (-4971) 1408 (-501) (-3317) 2816 1408 (-5515)) (f7 43 1035 1408 2816 (-3317) 1408 (-2955)) (f7 (-4960) 1365 2773 4181 (-501) 1365 (-43)) (f7 0 (-43) 1365 1365 1365 (-43) 0) (f7 0 0 (-5269) (-43) (-5748) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 43 43 43 0 0) (f7 1451 43 (-1365) (-3829) (-1365) 43 1451) (f7 43 (-1365) (-8341) (-12693) (-8341) (-1365) 43) (f7 0 (-1408) (-12693) (-17045) (-1408) (-1035) (-43)) (f7 0 (-1408) (-2816) (-1408) 0 (-1867) 0) (f7 0 0 (-1867) (-3765) (-1867) 0 0) (f7 0 0 (-821) (-43) 0 0 0)
private def a0 : Fin 7 → ℤ := f7 89 (-245) 93 (-281) 0 (-334) 4
private def a1 : Fin 7 → ℤ := f7 (-1237) (-2359) (-127) (-501) (-220) (-2402) (-216)
private def a2 : Fin 7 → ℤ := f7 940 256 0 163 (-93) 163 855
private def b0 : Fin 7 → ℤ := f7 (-2219) 717 619 0 141 43 1073
private def b1 : Fin 7 → ℤ := f7 (-355) (-788) 577 (-43) 98 0 1030
private def b2 : Fin 7 → ℤ := f7 256 0 (-223) (-479) (-223) 33 801
private def a3 : Fin 7 → ℤ := f7 (-727) 0 2135 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 176 134 93 41 0 (-41) (-4395)
private def a5 : Fin 7 → ℤ := f7 16859 16379 16678 16725 16585 16544 16374
private def a6 : Fin 7 → ℤ := f7 (-17070) (-17210) (-17251) (-17292) (-17344) (-21365) (-17426)
private def a7 : Fin 7 → ℤ := f7 439 299 258 217 165 6 82
private def a8 : Fin 7 → ℤ := f7 (-2009) 93 52 0 (-41) (-82) (-223)
private def b3 : Fin 7 → ℤ := f7 49829 41147 34469 28859 25253 22715 22181
private def b4 : Fin 7 → ℤ := f7 0 (-235) 0 (-235) 0 (-235) 0
private def b5 : Fin 7 → ℤ := f7 235 0 235 (-405) 235 (-908) 235
private def b6 : Fin 7 → ℤ := f7 0 (-235) 0 (-235) 0 (-235) 0
private def b7 : Fin 7 → ℤ := f7 0 (-235) 0 (-235) 0 (-235) 0
private def b8 : Fin 7 → ℤ := f7 (-469) (-235) 0 (-235) 0 (-235) (-2347)
private def a9 : Fin 7 → ℤ := f7 220 27 (-141) 51 (-141) (-180) (-1688)
private def a10 : Fin 7 → ℤ := f7 192 0 (-168) 24 (-168) (-208) (-144)
private def a11 : Fin 7 → ℤ := f7 (-331) (-345) (-101) (-294) (-50) (-244) (-488)
private def a12 : Fin 7 → ℤ := f7 193 437 193 (-6196) (-6440) (-6196) (-6390)
private def a13 : Fin 7 → ℤ := f7 (-50) (-294) (-488) (-681) (-437) (-631) (-387)
private def a14 : Fin 7 → ℤ := f7 (-976) (-244) 0 (-193) 50 (-143) (-875)
private def b9 : Fin 7 → ℤ := f7 0 (-144) 0 (-144) 0 (-144) 0
private def b10 : Fin 7 → ℤ := f7 144 0 144 0 144 0 144
private def b11 : Fin 7 → ℤ := f7 (-2850) (-2850) (-2850) (-2850) (-2850) (-2850) (-2850)
private def b12 : Fin 7 → ℤ := f7 2272 2272 2272 2272 2272 0 2272
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 2502 2382 1681 1764 1635 816 1016
private def a16 : Fin 7 → ℤ := f7 619 702 0 (-129) (-46) (-747) (-867)
private def a17 : Fin 7 → ℤ := f7 (-1784) (-1699) (-1678) (-1635) (-1720) (-1635) (-6872)
private def a18 : Fin 7 → ℤ := f7 533 0 (-651) 0 (-85) (-43) (-21)
private def b15 : Fin 7 → ℤ := f7 768 546 384 162 0 (-453) (-384)
private def b16 : Fin 7 → ℤ := f7 576 123 (-40) (-261) (-424) (-645) (-807)
private def b17 : Fin 7 → ℤ := f7 (-384) (-213) (-192) (-405) (-192) (-213) (-811)
private def b18 : Fin 7 → ℤ := f7 619 21 0 213 0 21 192
private def a19 : Fin 7 → ℤ := f7 (-7563) (-2699) 0 (-501) 11 (-5579) (-8427)
private def a20 : Fin 7 → ℤ := f7 (-149) (-53) (-139) 0 (-128) 11 (-2837)
private def a21 : Fin 7 → ℤ := f7 (-7205) (-4048) 3952 4091 4005 4101 4219
private def a22 : Fin 7 → ℤ := f7 (-4304) (-4229) (-4293) (-4176) (-4283) (-4165) (-4229)
private def a23 : Fin 7 → ℤ := f7 (-53) (-299) (-43) 75 11 85 64
private def b19 : Fin 7 → ℤ := f7 21563 21520 21499 17157 21541 21520 21520
private def b20 : Fin 7 → ℤ := f7 (-6485) 21 (-21) (-21) (-64) 21 0
private def b21 : Fin 7 → ℤ := f7 6485 6464 6549 6507 6485 6464 6549
private def b22 : Fin 7 → ℤ := f7 (-6507) 0 (-43) (-43) (-85) 0 (-21)
private def b23 : Fin 7 → ℤ := f7 (-6528) (-6784) (-6571) (-6485) (-6528) (-6528) (-6571)
private def a24 : Fin 7 → ℤ := f7 53 192 (-139) 0 (-181) 149 (-32)
private def a25 : Fin 7 → ℤ := f7 53 192 (-139) 0 (-181) 149 (-32)
private def a26 : Fin 7 → ℤ := f7 (-149) (-331) (-1045) (-523) (-1035) (-373) (-235)
private def b24 : Fin 7 → ℤ := f7 (-331) 0 (-288) (-181) (-331) 0 (-149)
private def b25 : Fin 7 → ℤ := f7 3173 3504 3216 3323 3173 3504 3355
private def b26 : Fin 7 → ℤ := f7 (-3173) (-3323) (-3355) (-3504) (-3173) (-3323) (-3216)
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
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 9712 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 96 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 64 * ((-8 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 59 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 215 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 128 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 98 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 828 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 5 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -100 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 29 * s ^ 2), (7, a2, 0, fun s => 64 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -316 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 192 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun s => 35 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -936 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun s => 12 * s ^ 2), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 60 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 31 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 154 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 160 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, 0, fun _ => 0), (4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 64 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 192 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -181 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 29 * s ^ 2), (7, b2, 2, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 1060 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 192 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun s => 58 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 22184 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 36 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -578 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun s => 35 * s ^ 2), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 160 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 16 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 8, fun _ => 0), (4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 64 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 21564 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 192 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1948177 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1660246 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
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
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3608423 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 9712 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_1, Yf_41, Yf_5, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 59 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 215 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 98 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 828 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 5 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -100 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (29 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ -316 := by
    convert chainVal_zero_le_dpList xq sx0 (-316) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (192 * Sx q 21 ^ 2 + 35 * Sx q 7 ^ 2) ≤ -936 := by
    convert chainVal_zero_le_dpList xq sx1 (-936) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (12 * Sx q 14 ^ 2 + 60 * Sx q 7 ^ 2) ≤ 31 := by
    convert chainVal_zero_le_dpList xq sx2 31 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (154 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_1, Xf_47]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -181 := by
    convert chainVal_zero_le_dpList xq sx5 (-181) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (29 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 1060 := by
    convert chainVal_zero_le_dpList yq sy0 1060 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (192 * Sy q 21 ^ 2 + 58 * Sy q 7 ^ 2) ≤ 22184 := by
    convert chainVal_zero_le_dpList yq sy1 22184 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (36 * Sy q 14 ^ 2) ≤ -578 := by
    convert chainVal_zero_le_dpList yq sy2 (-578) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (35 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy3 16 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 21564 := by
    convert chainVal_zero_le_dpList yq sy4 21564 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_1, Yf_47]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_1, Yf_41, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (m6 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m13 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m15 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m10 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 59 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 98 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 5 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 29 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 192 * Sx q 21 ^ 2 + 35 * Sx q 7 ^ 2 + 12 * Sx q 14 ^ 2 + 60 * Sx q 7 ^ 2 + 154 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 29 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 192 * Sy q 21 ^ 2 + 58 * Sy q 7 ^ 2 + 36 * Sy q 14 ^ 2 + 35 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1664 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-2436) (-2052) (-1924) (-1364) (-1656) 0 (-1)) (f7 (-4) (-564) 0 (-1652) 16744 (-1844) 0) (f7 0 1527 (-1924) 16952 (-1956) 17160 0) (f7 0 (-1540) 28944 0 (-388) (-836) 0) (f7 (-2436) 20488 (-2436) 437 12 (-1124) (-1368)) (f7 29232 (-2436) (-772) (-628) 19656 (-2436) 29520) (f7 (-2436) 3136 17784 (-388) (-2436) 32400 (-1604))
private def V : Fin 49 → ℤ := f49 (f7 0 0 9636 8652 9652 13468 0) (f7 13086 7716 5244 4532 5244 7716 0) (f7 9670 5244 3220 2828 3220 5244 9748) (f7 8732 4516 2828 2436 2828 4516 8732) (f7 9732 5244 3220 2828 3220 5244 9828) (f7 0 7796 5244 4516 5244 7716 0) (f7 0 0 9652 8684 9652 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 156 76 28 12 0) (f7 428 284 172 92 44 28 0) (f7 476 332 220 140 92 76 92) (f7 556 412 300 220 172 156 172) (f7 668 524 412 332 284 268 284) (f7 0 668 556 476 428 412 0) (f7 0 0 732 652 604 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-144) (-96) (-48) 0 0) (f7 (-192) (-48) (-240) (-128) (-96) (-48) 0) (f7 (-128) (-176) (-224) (-1376) (-128) 0 (-304)) (f7 (-176) (-400) (-272) (-224) (-1376) (-400) 0) (f7 (-224) (-176) (-880) (-176) (-128) (-240) (-384)) (f7 0 (-128) (-80) (-32) 16 160 0) (f7 0 0 64 (-128) (-208) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 128 176 224 (-1088) 0) (f7 (-706) 224 272 (-144) 32 224 0) (f7 46 176 (-608) (-1104) (-608) 32 320) (f7 96 (-128) (-1104) (-1600) (-1104) (-128) 96) (f7 48 96 144 (-1104) (-608) 288 (-112)) (f7 0 144 192 (-128) 32 224 0) (f7 0 0 64 144 528 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 1440 1664 1952 2304 0) (f7 832 928 1088 1312 1600 1952 0) (f7 544 640 800 1024 1312 1664 2080) (f7 320 416 576 800 1088 1440 1856) (f7 160 256 416 640 928 1280 1696) (f7 0 160 320 544 832 1184 0) (f7 0 0 288 512 800 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 135 90 135 (-112) 0) (f7 450 225 90 45 0 23 0) (f7 101 270 59 (-76) (-121) (-76) 23) (f7 554 239 14 (-121) (-166) (-121) (-22)) (f7 63 (-462) 59 (-76) (-1897) (-76) 23) (f7 0 419 (-742) (-1043) (-726) 59 0) (f7 0 0 419 284 239 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 2184 2139 2184 2283 0) (f7 2499 2274 2139 0 2139 2162 0) (f7 2544 340 2184 (-2061) 2072 2027 2072) (f7 1841 (-179) (-2279) (-2916) (-2263) 1982 2027) (f7 2112 2679 (-1400) 2207 2072 2027 2072) (f7 0 1939 703 2342 2207 2162 0) (f7 0 0 2792 2567 2432 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 546 689 530 477 0) (f7 295 1060 (-1143) 424 265 212 0) (f7 184 (-1051) (-2646) (-3275) (-2646) 53 106) (f7 53 576 (-3323) (-3952) 0 0 53) (f7 202 (-971) 258 (-3195) 106 0 106) (f7 0 364 (-1087) 152 205 106 0) (f7 0 0 258 205 258 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 2334 2069 1910 1455 0) (f7 2317 1930 2069 90 1645 1592 0) (f7 2486 713 (-1266) 1645 (-1266) 375 1486) (f7 1913 372 (-1943) 1592 (-1943) 1380 1433) (f7 2062 1797 1638 (-1815) 1486 1433 1486) (f7 0 1744 293 0 1585 1486 0) (f7 0 0 1638 1585 1638 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-208) (-896) 0 (-3120) 0) (f7 (-2738) (-208) (-80) 0 (-80) (-208) 0) (f7 (-1266) (-80) 0 128 0 (-80) (-1344)) (f7 (-80) 0 128 256 0 0 (-976)) (f7 48 (-80) 0 (-256) 48 (-80) (-208)) (f7 0 (-208) (-80) 48 (-80) (-208) 0) (f7 0 0 (-1248) (-80) (-208) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 208 80 208 336 0) (f7 (-1042) 208 80 (-48) 80 208 0) (f7 208 80 (-48) (-864) (-416) 80 (-48)) (f7 128 (-32) (-128) (-1312) (-128) 0 80) (f7 (-208) 80 0 (-864) 0 80 208) (f7 0 208 80 0 80 208 0) (f7 0 0 0 0 208 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-880) 0 (-896) (-2672) 0) (f7 (-2290) (-32) 112 144 112 (-320) 0) (f7 (-914) 112 96 (-192) 96 112 (-992)) (f7 (-656) 160 240 (-480) (-192) 160 (-656)) (f7 160 112 96 (-192) 256 112 (-1072)) (f7 0 (-400) 112 160 112 (-320) 0) (f7 0 0 (-896) (-608) (-896) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 32 (-16) 32 (-1360) 0) (f7 (-978) 32 (-112) (-160) (-112) 32 0) (f7 (-178) (-112) (-256) (-1184) (-704) (-112) (-160)) (f7 (-16) (-160) (-1184) (-1664) (-1184) (-160) (-16)) (f7 (-240) (-112) (-96) (-1184) (-96) (-112) 32) (f7 0 32 (-112) (-144) (-112) 32 0) (f7 0 0 32 0 32 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 80 5 80 (-528) 0) (f7 155 80 5 (-1168) (-805) (-69) 0) (f7 80 5 80 (-2635) 80 224 53) (f7 5 (-1131) 5 80 (-2597) 149 224) (f7 80 (-795) 80 5 0 75 0) (f7 0 229 155 80 75 0 0) (f7 0 0 206 96 217 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-211) (-137) (-201) (-149) 0) (f7 80 (-62) (-2099) (-75) (-149) (-771) 0) (f7 (-144) (-69) 5 0 (-75) (-149) (-75)) (f7 (-219) (-2267) (-4336) 75 0 75 0) (f7 (-144) (-2035) (-3769) (-4622) (-75) 0 (-75)) (f7 0 (-144) (-2025) 75 0 (-75) 0) (f7 0 0 (-75) 0 (-75) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-656) (-416) (-96) (-2256) 0) (f7 (-1874) (-160) 16 (-16) 16 (-224) 0) (f7 0 16 192 0 (-80) 96 (-768)) (f7 (-176) 0 368 192 96 0 (-80)) (f7 0 16 192 (-544) (-192) 16 (-160)) (f7 0 (-160) 16 0 16 (-160) 0) (f7 0 0 (-672) (-176) (-160) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 160 176 96 (-912) 0) (f7 (-530) 160 (-176) 0 (-16) 160 0) (f7 160 (-176) (-960) (-16) (-960) (-16) 0) (f7 80 (-384) (-96) (-2048) (-1504) (-384) 176) (f7 80 (-176) 80 (-1504) (-192) (-16) (-80)) (f7 0 80 (-16) (-384) (-176) 160 0) (f7 0 0 96 128 160 0 0)
private def a0 : Fin 7 → ℤ := f7 (-248) 33 80 (-11) 0 (-23) 24
private def a1 : Fin 7 → ℤ := f7 79 (-106) 103 12 23 0 47
private def a2 : Fin 7 → ℤ := f7 64 32 0 (-48) (-80) (-48) 32
private def b0 : Fin 7 → ℤ := f7 139 0 139 0 139 (-46) 139
private def b1 : Fin 7 → ℤ := f7 (-654) (-697) (-174) (-313) (-174) (-359) (-174)
private def b2 : Fin 7 → ℤ := f7 32 0 32 0 0 88 120
private def a3 : Fin 7 → ℤ := f7 0 (-104) 384 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 5180 4124 3260 2588 2108 1820 1724
private def b4 : Fin 7 → ℤ := f7 (-1588) (-1588) (-1588) (-1588) (-1588) (-1588) (-1588)
private def b5 : Fin 7 → ℤ := f7 871 607 871 871 870 785 871
private def b6 : Fin 7 → ℤ := f7 718 718 718 526 717 550 718
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 0 (-15) (-24) (-27) (-48) (-51) (-60)
private def a10 : Fin 7 → ℤ := f7 27 6 3 (-6) (-21) (-380) (-33)
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-24)
private def a12 : Fin 7 → ℤ := f7 0 (-24) (-32) (-56) (-56) (-56) (-56)
private def a13 : Fin 7 → ℤ := f7 32 8 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 (-496) 0 0 0 0 0 (-40)
private def b9 : Fin 7 → ℤ := f7 23 (-21) (-1) (-36) (-17) 3 23
private def b10 : Fin 7 → ℤ := f7 20 (-24) (-4) (-39) (-20) 0 20
private def b11 : Fin 7 → ℤ := f7 (-15) (-15) (-15) (-15) (-15) (-15) (-591)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 75 48 27 0 0 (-21) (-48)
private def a16 : Fin 7 → ℤ := f7 0 0 (-27) (-371) (-75) (-75) (-96)
private def a17 : Fin 7 → ℤ := f7 (-27) (-11) (-11) 5 5 5 (-27)
private def a18 : Fin 7 → ℤ := f7 48 16 0 0 0 16 16
private def b15 : Fin 7 → ℤ := f7 876 871 855 844 834 818 812
private def b16 : Fin 7 → ℤ := f7 27 11 0 (-11) (-27) (-32) (-48)
private def b17 : Fin 7 → ℤ := f7 (-677) (-21) (-21) (-21) (-21) (-21) (-48)
private def b18 : Fin 7 → ℤ := f7 21 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 16 0 32 (-158) (-30) 0 32
private def a20 : Fin 7 → ℤ := f7 (-778) (-746) (-762) (-730) (-762) (-730) (-762)
private def a21 : Fin 7 → ℤ := f7 666 (-22) 682 666 698 666 698
private def a22 : Fin 7 → ℤ := f7 (-48) (-16) (-32) 0 (-32) 0 (-32)
private def a23 : Fin 7 → ℤ := f7 32 (-24) 32 0 32 16 48
private def b19 : Fin 7 → ℤ := f7 1578 1308 1628 1484 1612 3868 4860
private def b20 : Fin 7 → ℤ := f7 558 590 558 590 558 590 0
private def b21 : Fin 7 → ℤ := f7 (-590) (-622) (-590) (-622) (-590) (-622) (-2222)
private def b22 : Fin 7 → ℤ := f7 (-1828) (-1796) (-1828) (-1796) (-1828) (-1796) (-1828)
private def b23 : Fin 7 → ℤ := f7 1828 1796 1828 1796 1828 1796 1828
private def a24 : Fin 7 → ℤ := f7 32 32 (-16) 0 (-48) 48 (-720)
private def a25 : Fin 7 → ℤ := f7 (-352) (-336) (-384) (-384) (-432) (-336) (-384)
private def a26 : Fin 7 → ℤ := f7 416 368 318 320 336 368 384
private def b24 : Fin 7 → ℤ := f7 16 48 32 0 32 48 32
private def b25 : Fin 7 → ℤ := f7 (-48) (-16) (-48) (-64) (-48) (-16) (-48)
private def b26 : Fin 7 → ℤ := f7 0 32 (-48) (-16) 0 32 0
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
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 12 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 12 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-6 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 11 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2135 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 13 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1658 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 16 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 2 * s ^ 2), (7, a2, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 63 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 24 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun _ => 0), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 27 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 1 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 20 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 12 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, 2, fun _ => 0), (4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 8 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 24 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 32 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 2 * s ^ 2), (7, b2, 2, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -19 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 24 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1725 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun _ => 0), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 28 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun s => 1 * s ^ 2), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 20 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 824 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 10, fun s => 16 * s ^ 2), (4, b20, 2, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 8 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1322 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 24 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 16 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 193351 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 256528 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 449879 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 12 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_13, Xf_1, Yf_41, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 11 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 2135 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 1658 := by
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
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 18 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 16 := by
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
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ 63 := by
    convert chainVal_zero_le_dpList xq sx0 63 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (24 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (2 * Sx q 7 ^ 2) ≤ 27 := by
    convert chainVal_zero_le_dpList xq sx2 27 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (1 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx3 12 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_13, Xf_1, Xf_47]; ring
  have hcx_5 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 32 := by
    convert chainVal_zero_le_dpList xq sx5 32 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ -19 := by
    convert chainVal_zero_le_dpList yq sy0 (-19) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (24 * Sy q 21 ^ 2) ≤ 1725 := by
    convert chainVal_zero_le_dpList yq sy1 1725 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 28 := by
    convert chainVal_zero_le_dpList yq sy2 28 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (1 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 824 := by
    convert chainVal_zero_le_dpList yq sy3 824 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 1322 := by
    convert chainVal_zero_le_dpList yq sy4 1322 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_13, Yf_1, Yf_47]; ring
  have hcy_5 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy5 16 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_1, Yf_41, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a21 (xq 9) + b21 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (a19 (xq 14) + b19 (yq 14)) + (m6 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m12 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m14 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m2 (q 26)) + (m5 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m9 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a23 (xq 34) + b7 (yq 34) + b13 (yq 34) + b23 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a26 (xq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + (m13 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m15 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 11 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 18 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 24 * Sx q 21 ^ 2 + 2 * Sx q 7 ^ 2 + 1 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 24 * Sy q 21 ^ 2 + 1 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 208 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-6614) (-5078) (-4566) (-2216) (-4063) 0 0) (f7 3032 (-226) 1 (-3310) 66976 (-4273) 1) (f7 1 1 (-4514) 67808 (-4566) 18378 1) (f7 0 (-3158) 115776 (-3608) 730 (-226) 1) (f7 (-6614) 30010 (-6614) 5260 3947 (-1499) 4675) (f7 116928 (-6614) (-923) 417 78624 (-6614) 118080) (f7 (-6614) 1 71136 1432 (-6614) 129600 (-3399))
private def V : Fin 49 → ℤ := f49 (f7 0 0 35816 31560 35612 50146 0) (f7 0 27816 17736 14934 17736 27868 50407) (f7 35357 17736 9750 8182 9750 17788 35612) (f7 31555 14960 8182 6614 8182 15121 31663) (f7 35661 17987 9750 8182 9750 18038 35862) (f7 0 28118 18038 15148 18038 28242 50755) (f7 0 0 36468 32246 36468 50328 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 2904 3288 3108 3044 0) (f7 0 3160 1624 554 1624 3108 (-71)) (f7 3363 1624 (-2006) (-4310) (-2006) 1572 3108) (f7 3293 528 (-4310) (-6614) (-4310) 367 3185) (f7 3059 1373 (-2006) (-4310) (-2006) 1322 2858) (f7 0 2858 1322 340 1322 2734 (-419)) (f7 0 0 2252 2602 2252 8 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 576 256 64 (-636) 0) (f7 0 1216 768 448 256 64 0) (f7 2112 1536 1088 640 320 128 64) (f7 2560 1856 1280 832 512 320 256) (f7 2880 2176 1600 1152 832 640 576) (f7 0 2624 2048 1600 1280 1088 1024) (f7 0 0 2624 2176 1856 1664 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-69) 4048 3472 (-3743) 0) (f7 0 3597 3021 (-499) 2128 775 (-4005)) (f7 390 251 (-2419) 1485 (-2419) 976 1168) (f7 640 1293 0 0 592 400 592) (f7 86 0 0 (-51) 141 208 16) (f7 0 525 (-51) (-713) (-51) 400 (-176)) (f7 0 0 (-243) (-51) 141 208 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-69) 635 135 (-3743) 0) (f7 0 827 251 1677 1744 1936 (-4005)) (f7 390 251 (-2419) (-4403) (-2419) 976 135) (f7 640 (-525) 333 (-6387) (-4403) (-686) 592) (f7 1293 0 141 (-4403) (-2419) 208 16) (f7 0 525 (-51) (-243) (-51) 400 (-176)) (f7 0 0 (-721) (-51) (-721) (-3925) 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 786 620 786 953 0) (f7 0 1119 620 453 333 832 (-1210)) (f7 1785 (-1554) 453 287 (-7150) (-1841) 832) (f7 1472 (-2893) (-9492) (-12347) 0 166 666) (f7 1732 1618 832 333 166 333 832) (f7 0 2163 (-2105) (-3637) (-2310) 832 1331) (f7 0 0 2163 1664 1498 167 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 20045 19878 20045 20544 0) (f7 0 18176 19878 19712 12941 20378 20257) (f7 21376 20544 6170 19878 5965 12961 20091) (f7 21875 11955 3622 0 3418 19758 19924) (f7 22420 21256 6420 19924 6215 19924 20091) (f7 0 18554 13524 11224 13319 18149 20590) (f7 0 0 21755 21256 21089 21256 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 (-6539) (-6505) (-6334) 8472 0) (f7 0 (-3490) (-7126) (-8546) (-7126) (-3901) 8472) (f7 7755 2790 (-2940) (-5594) (-2940) 2379 7702) (f7 8379 2388 (-4551) (-7205) (-4551) 1867 8472) (f7 8472 3560 (-1919) (-4573) (-1919) 3149 8472) (f7 0 8321 4685 3354 4685 7837 8472) (f7 0 0 8472 8472 8472 7968 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 2880 2304 2112 2304 0) (f7 0 883 (-4335) (-5947) 1152 1344 114) (f7 1781 (-2893) (-10205) 768 576 768 1054) (f7 1443 960 384 192 384 576 862) (f7 1728 768 192 0 (-9954) 768 1054) (f7 0 960 384 192 384 960 146) (f7 0 0 576 384 576 1152 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 5713 6110 5918 6110 0) (f7 0 3827 (-239) (-1851) 4958 5150 5726) (f7 5404 6110 (-6109) 4574 4382 4574 5150) (f7 6784 (-1313) 4958 (-11527) (-8681) 4382 4958) (f7 6208 51 (-5858) 4480 (-5858) 0 5150) (f7 0 3904 (-162) 4288 4480 4766 5342) (f7 0 0 4672 4480 4672 4958 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 251 507 (-5177) (-11935) 0) (f7 0 (-773) (-261) 208 (-261) (-2617) (-313)) (f7 (-4922) (-261) 251 (-1075) 199 (-313) (-5177)) (f7 (-3712) 0 512 (-2099) (-1075) (-51) (-3820)) (f7 (-5226) (-512) (-51) 461 (-51) (-563) (-51)) (f7 0 (-2867) (-563) (-51) (-563) (-2992) (-563)) (f7 0 0 (-6033) (-179) (-51) (-563) 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-717) 179 (-512) (-4966) 0) (f7 0 1075 563 51 563 1024 (-5228)) (f7 (-258) 563 51 (-3323) (-1531) 512 1024) (f7 563 51 313 0 (-3323) 0 512) (f7 825 313 (-1531) (-3323) (-251) 261 (-763)) (f7 0 773 261 (-208) 261 773 (-5575)) (f7 0 0 (-1369) (-507) (-1369) (-5149) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-4050) (-2514) 755 (-10220) 0) (f7 0 (-1490) 430 1006 430 (-146) (-10481)) (f7 (-146) 430 256 755 256 379 (-3845)) (f7 (-2509) 487 1331 (-2048) (-896) 571 (-2617)) (f7 (-3895) 179 704 (-896) 256 128 (-4096)) (f7 0 (-448) 128 299 128 (-1916) (-10828)) (f7 0 0 (-4702) 0 (-4702) (-10402) 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 1203 755 192 1779 0) (f7 0 1203 627 457 627 1152 1728) (f7 446 627 (-1851) 576 0 576 1152) (f7 761 0 0 (-5691) (-576) (-245) 845) (f7 953 377 0 0 0 325 (-59)) (f7 0 901 325 (-272) 325 585 1477) (f7 0 0 0 325 (-665) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 6144 3456 1536 384 0) (f7 0 9984 6528 3840 1920 768 384) (f7 15360 11136 7680 4992 3072 1920 1536) (f7 17280 13056 9600 6912 4992 3840 3456) (f7 19968 15744 12288 9600 7680 6528 6144) (f7 0 19200 15744 13056 11136 9984 9600) (f7 0 0 19968 17280 15360 14208 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 205 205 205 205 0) (f7 0 205 205 205 205 205 205) (f7 205 205 205 205 205 205 205) (f7 205 205 205 (-13627) (-11091) 205 205) (f7 205 205 (-8054) 205 205 (-3292) 205) (f7 0 205 205 (-4208) 205 205 205) (f7 0 0 205 205 0 205 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 14152 14152 14152 14152 0) (f7 0 14152 14152 14152 14152 14152 14152) (f7 14152 14152 0 14152 (-205) 14152 14152) (f7 14152 5036 (-3312) 14152 (-3517) 14152 14152) (f7 14152 14152 14152 (-3221) 14152 14152 14152) (f7 0 14152 6987 14152 14152 14152 14152) (f7 0 0 14152 14152 14152 14152 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 460 (-18) (-402) 302 0) (f7 0 (-850) 302 128 302 (-901) (-8561)) (f7 (-2439) 302 0 (-2048) (-58) 302 (-402)) (f7 (-1613) 103 704 (-3456) (-762) (-58) (-1721)) (f7 (-653) 51 (-640) (-2048) (-640) 0 (-704)) (f7 0 (-1152) 51 0 0 (-1276) (-8908)) (f7 0 0 (-3550) (-2304) (-3550) (-8482) 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 192 704 397 (-2906) 0) (f7 0 704 0 (-1390) (-448) 653 (-3167)) (f7 704 0 (-3694) 704 0 (-499) 653) (f7 762 (-1415) 762 0 (-5870) (-103) 601) (f7 402 (-302) (-3694) 0 0 (-302) 146) (f7 0 402 (-750) (-128) (-302) 402 0) (f7 0 0 402 18 (-460) (-3088) 0)
private def a0 : Fin 7 → ℤ := f7 10020 9572 9508 9009 9258 9194 9130
private def a1 : Fin 7 → ℤ := f7 (-389) 443 379 (-121) 128 64 0
private def a2 : Fin 7 → ℤ := f7 128 0 (-181) (-251) (-123) (-251) (-558)
private def b0 : Fin 7 → ℤ := f7 (-247) (-1152) 226 0 226 0 226
private def b1 : Fin 7 → ℤ := f7 0 (-226) 0 (-226) 0 (-226) 0
private def b2 : Fin 7 → ℤ := f7 512 128 0 128 0 128 512
private def a3 : Fin 7 → ℤ := f7 6563 4131 2211 861 (-35) (-128) 0
private def a4 : Fin 7 → ℤ := f7 3927 3799 3961 3817 3764 3636 3508
private def a5 : Fin 7 → ℤ := f7 0 (-128) (-2560) (-4736) (-6656) (-8320) (-9728)
private def b3 : Fin 7 → ℤ := f7 6881 4193 2273 865 225 353 0
private def b4 : Fin 7 → ℤ := f7 138 41 0 553 937 298 2473
private def b5 : Fin 7 → ℤ := f7 (-1823) (-1920) (-1792) (-1408) (-768) 128 512
private def a6 : Fin 7 → ℤ := f7 10691 10691 10691 10691 10691 10691 10691
private def a7 : Fin 7 → ℤ := f7 (-3436) (-3436) (-3436) (-3436) (-3436) (-3436) (-3436)
private def a8 : Fin 7 → ℤ := f7 95 0 95 95 95 95 95
private def a9 : Fin 7 → ℤ := f7 (-5404) (-5404) (-5404) (-6172) (-5404) (-5404) (-5404)
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 (-856) (-856) (-750) (-644) (-538) 0 0
private def b7 : Fin 7 → ℤ := f7 (-106) 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 5425 5067 5637 5637 5637 5021 5637
private def b9 : Fin 7 → ℤ := f7 (-106) 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 391 251 141 0 (-110) (-219) (-360)
private def a13 : Fin 7 → ℤ := f7 0 (-141) (-251) (-391) (-501) (-821) (-894)
private def a14 : Fin 7 → ℤ := f7 (-1916) 260 291 156 41 (-42) (-2602)
private def a15 : Fin 7 → ℤ := f7 135 0 (-115) (-251) (-366) (-501) (-584)
private def a16 : Fin 7 → ℤ := f7 104 (-31) (-113) (-229) (-311) (-446) (-562)
private def a17 : Fin 7 → ℤ := f7 135 0 31 (-104) (-220) (-302) (-2862)
private def b12 : Fin 7 → ℤ := f7 (-243) (-205) (-166) 0 38 77 243
private def b13 : Fin 7 → ℤ := f7 (-294) (-256) (-217) (-51) (-13) 26 192
private def b14 : Fin 7 → ℤ := f7 (-223) (-31) 0 0 0 13 0
private def b15 : Fin 7 → ℤ := f7 (-472) (-472) (-468) (-428) (-397) (-205) (-205)
private def b16 : Fin 7 → ℤ := f7 (-223) (-223) (-223) (-210) (-179) (-148) 44
private def b17 : Fin 7 → ℤ := f7 0 192 223 223 223 236 267
private def a18 : Fin 7 → ℤ := f7 (-565) (-479) 0 (-144) (-288) (-1073) (-1217)
private def a19 : Fin 7 → ℤ := f7 1217 433 288 144 0 85 565
private def a20 : Fin 7 → ℤ := f7 186 362 538 304 235 0 (-235)
private def a21 : Fin 7 → ℤ := f7 (-838) (-1134) (-1307) (-1377) (-1611) (-1508) (-1259)
private def b18 : Fin 7 → ℤ := f7 6998 7051 7104 7157 7309 6823 6876
private def b19 : Fin 7 → ℤ := f7 442 (-44) 9 62 214 267 320
private def b20 : Fin 7 → ℤ := f7 (-935) (-562) (-267) (-446) (-456) (-723) (-990)
private def b21 : Fin 7 → ℤ := f7 723 420 189 179 0 295 615
private def a22 : Fin 7 → ℤ := f7 15663 11770 2034 701 1013 (-343) 0
private def a23 : Fin 7 → ℤ := f7 2304 971 (-8765) (-12658) (-9157) (-11514) (-13359)
private def a24 : Fin 7 → ℤ := f7 235 266 213 161 93 53 0
private def a25 : Fin 7 → ℤ := f7 178 210 157 104 51 (-2) (-55)
private def a26 : Fin 7 → ℤ := f7 (-223) (-276) (-328) (-381) (-350) (-318) (-371)
private def a27 : Fin 7 → ℤ := f7 (-53) (-106) (-159) (-212) (-280) (-318) (-371)
private def a28 : Fin 7 → ℤ := f7 582 454 477 424 371 318 265
private def b22 : Fin 7 → ℤ := f7 (-26) 0 180 (-110) 180 360 (-228)
private def b23 : Fin 7 → ℤ := f7 341 (-206) (-180) 0 (-180) 0 180
private def b24 : Fin 7 → ℤ := f7 (-433) (-176) (-339) (-257) (-339) (-337) (-594)
private def b25 : Fin 7 → ℤ := f7 386 207 79 80 (-176) (-174) (-2057)
private def b26 : Fin 7 → ℤ := f7 (-369) (-208) (-256) (-256) (-305) (-48) (-47)
private def b27 : Fin 7 → ℤ := f7 (-421) (-259) (-422) (-339) (-422) (-420) (-3362)
private def b28 : Fin 7 → ℤ := f7 468 289 161 163 (-27) (-128) 0
private def a29 : Fin 7 → ℤ := f7 188 151 37 0 (-37) (-151) (-3649)
private def a30 : Fin 7 → ℤ := f7 686 649 535 498 384 347 0
private def a31 : Fin 7 → ℤ := f7 376 339 130 188 74 37 0
private def b29 : Fin 7 → ℤ := f7 74 193 0 156 0 119 (-2910)
private def b30 : Fin 7 → ℤ := f7 (-1391) (-1291) (-1428) (-1584) (-1462) (-1343) (-1499)
private def b31 : Fin 7 → ℤ := f7 1536 1380 831 1343 1035 1328 1428
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a24 (xIdx s) + b24 (yIdx s)
  | 5 => m0 s
  | 6 => a7 (xIdx s) + a14 (xIdx s) + b7 (yIdx s) + b14 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => a4 (xIdx s) + a25 (xIdx s) + b4 (yIdx s) + b25 (yIdx s)
  | 10 => a20 (xIdx s) + b20 (yIdx s)
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 13 => m4 s + a8 (xIdx s) + a12 (xIdx s) + b8 (yIdx s) + b12 (yIdx s)
  | 14 => m6 s + a22 (xIdx s) + b22 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 19 => a3 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b26 (yIdx s)
  | 20 => m14 s + a6 (xIdx s) + a15 (xIdx s) + b6 (yIdx s) + b15 (yIdx s)
  | 21 => m15 s + a18 (xIdx s) + b18 (yIdx s)
  | 22 => m17 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m3 s
  | 27 => m5 s + a9 (xIdx s) + a13 (xIdx s) + b9 (yIdx s) + b13 (yIdx s)
  | 29 => m1 s + m7 s + a5 (xIdx s) + a23 (xIdx s) + b5 (yIdx s) + b23 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a21 (xIdx s) + b21 (yIdx s)
  | 33 => m11 s
  | 34 => a10 (xIdx s) + a16 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b16 (yIdx s) + b28 (yIdx s)
  | 37 => m13 s
  | 38 => a31 (xIdx s) + b31 (yIdx s)
  | 43 => m16 s + a19 (xIdx s) + b19 (yIdx s)
  | 45 => m18 s
  | 48 => a11 (xIdx s) + a17 (xIdx s) + b11 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 48 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 19 then s.val == 41 || s.val == 47 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 3044 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 48 * ((-8 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 157 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 41 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 20585 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 8472 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 48 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 5342 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 756 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 96 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 14357 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 16 * s ^ 2), (7, a2, 2, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 9194 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a3, (-4), fun s => 64 * s ^ 2), (9, a4, 0, fun _ => 0), (29, a5, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3380 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a6, 6, fun _ => 0), (6, a7, 0, fun _ => 0), (13, a8, 0, fun _ => 0), (27, a9, 0, fun _ => 0), (34, a10, 0, fun _ => 0), (48, a11, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1946 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a12, 6, fun _ => 0), (27, a13, 0, fun s => 6 * s ^ 2), (6, a14, 0, fun _ => 0), (20, a15, 0, fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun s => 33 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -319 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a18, 0, fun _ => 0), (43, a19, 0, fun s => 80 * s ^ 2), (10, a20, 0, fun _ => 0), (32, a21, 0, fun s => 80 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -1072 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a22, (-6), fun _ => 0), (29, a23, 0, fun s => 64 * s ^ 2), (4, a24, (-4), fun _ => 0), (9, a25, 0, fun _ => 0), (19, a26, 0, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 32 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 96 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 686 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 16 * s ^ 2), (7, b2, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 162 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b3, (-6), fun s => 64 * s ^ 2), (9, b4, 0, fun _ => 0), (29, b5, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 650 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b6, (-6), fun _ => 0), (6, b7, 0, fun _ => 0), (13, b8, 0, fun _ => 0), (27, b9, 0, fun _ => 0), (34, b10, 0, fun _ => 0), (48, b11, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 5637 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b12, (-6), fun _ => 0), (27, b13, 0, fun s => 6 * s ^ 2), (6, b14, 0, fun _ => 0), (20, b15, 0, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 48 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 14 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b18, 0, fun _ => 0), (43, b19, 0, fun s => 80 * s ^ 2), (10, b20, 0, fun _ => 0), (32, b21, 0, fun s => 80 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 7051 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b22, (-4), fun _ => 0), (29, b23, 0, fun s => 19 * s ^ 2), (4, b24, (-6), fun _ => 0), (9, b25, 0, fun _ => 0), (19, b26, 0, fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 32 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 106 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 96 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 193 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 740893 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1009162 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 1) (hq47 : q 47 = 0) (h29 : q 29 = 5 ∨ q 29 = 13) (h19 : q 19 = 41 ∨ q 19 = 47) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h2 : (if i.val == 19 then (q i).val == 41 || (q i).val == 47 else true) = true := by
      by_cases hi : i = 19
      · subst hi; rcases h19 with h | h <;> simp [h]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have h3 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [h1, h2, h3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1750055 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 3044 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 157 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-8 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_1, Yf_35, Yf_6, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 41 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 20585 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 8472 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (-6 + X (q 14) + X (q 29)) ^ 2 + (-4 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_1, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 48 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 5342 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 756 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m14 (q 20) - 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 14357 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (16 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 9194 := by
    convert chainVal_zero_le_dpList xq sx0 9194 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_7, Xf_0]; ring
  have hcx_1 : (a3 (xq 19) + a4 (xq 9) + a5 (xq 29)) - (64 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2) ≤ 3380 := by
    convert chainVal_zero_le_dpList xq sx1 3380 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10, hq39, Xf_7]; ring
  have hcx_2 : (a6 (xq 20) + a7 (xq 6) + a8 (xq 13) + a9 (xq 27) + a10 (xq 34) + a11 (xq 48)) - (0) ≤ 1946 := by
    convert chainVal_zero_le_dpList xq sx2 1946 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq]; ring
  have hcx_3 : (a12 (xq 13) + a13 (xq 27) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48)) - (6 * Sx q 14 ^ 2 + 33 * Sx q 7 ^ 2) ≤ -319 := by
    convert chainVal_zero_le_dpList xq sx3 (-319) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a18 (xq 21) + a19 (xq 43) + a20 (xq 10) + a21 (xq 32)) - (80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ -1072 := by
    convert chainVal_zero_le_dpList xq sx4 (-1072) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_5 : (a22 (xq 14) + a23 (xq 29) + a24 (xq 4) + a25 (xq 9) + a26 (xq 19) + a27 (xq 24) + a28 (xq 34)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq39, hq44, Xf_7, Xf_1]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 686 := by
    convert chainVal_zero_le_dpList xq sx6 686 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (16 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 162 := by
    convert chainVal_zero_le_dpList yq sy0 162 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_7, Yf_0]; ring
  have hcy_1 : (b3 (yq 19) + b4 (yq 9) + b5 (yq 29)) - (64 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2) ≤ 650 := by
    convert chainVal_zero_le_dpList yq sy1 650 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10, hq39, Yf_7]; ring
  have hcy_2 : (b6 (yq 20) + b7 (yq 6) + b8 (yq 13) + b9 (yq 27) + b10 (yq 34) + b11 (yq 48)) - (0) ≤ 5637 := by
    convert chainVal_zero_le_dpList yq sy2 5637 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b12 (yq 13) + b13 (yq 27) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48)) - (6 * Sy q 14 ^ 2 + 48 * Sy q 7 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList yq sy3 14 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_4 : (b18 (yq 21) + b19 (yq 43) + b20 (yq 10) + b21 (yq 32)) - (80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 7051 := by
    convert chainVal_zero_le_dpList yq sy4 7051 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_5 : (b22 (yq 14) + b23 (yq 29) + b24 (yq 4) + b25 (yq 9) + b26 (yq 19) + b27 (yq 24) + b28 (yq 34)) - (19 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 106 := by
    convert chainVal_zero_le_dpList yq sy5 106 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq39, hq44, Yf_7, Yf_1]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 193 := by
    convert chainVal_zero_le_dpList yq sy6 193 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 20)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 19) + a4 (xq 9) + a5 (xq 29)) + (a6 (xq 20) + a7 (xq 6) + a8 (xq 13) + a9 (xq 27) + a10 (xq 34) + a11 (xq 48)) + (a12 (xq 13) + a13 (xq 27) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 21) + a19 (xq 43) + a20 (xq 10) + a21 (xq 32)) + (a22 (xq 14) + a23 (xq 29) + a24 (xq 4) + a25 (xq 9) + a26 (xq 19) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 19) + b4 (yq 9) + b5 (yq 29)) + (b6 (yq 20) + b7 (yq 6) + b8 (yq 13) + b9 (yq 27) + b10 (yq 34) + b11 (yq 48)) + (b12 (yq 13) + b13 (yq 27) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 21) + b19 (yq 43) + b20 (yq 10) + b21 (yq 32)) + (b22 (yq 14) + b23 (yq 29) + b24 (yq 4) + b25 (yq 9) + b26 (yq 19) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a24 (xq 4) + b24 (yq 4)) + (m0 (q 5)) + (a7 (xq 6) + a14 (xq 6) + b7 (yq 6) + b14 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (a4 (xq 9) + a25 (xq 9) + b4 (yq 9) + b25 (yq 9)) + (a20 (xq 10) + b20 (yq 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + (m4 (q 13) + a8 (xq 13) + a12 (xq 13) + b8 (yq 13) + b12 (yq 13)) + (m6 (q 14) + a22 (xq 14) + b22 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + (a3 (xq 19) + a26 (xq 19) + b3 (yq 19) + b26 (yq 19)) + (m14 (q 20) + a6 (xq 20) + a15 (xq 20) + b6 (yq 20) + b15 (yq 20)) + (m15 (q 21) + a18 (xq 21) + b18 (yq 21)) + (m17 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m3 (q 26)) + (m5 (q 27) + a9 (xq 27) + a13 (xq 27) + b9 (yq 27) + b13 (yq 27)) + 0 + (m1 (q 29) + m7 (q 29) + a5 (xq 29) + a23 (xq 29) + b5 (yq 29) + b23 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a21 (xq 32) + b21 (yq 32)) + (m11 (q 33)) + (a10 (xq 34) + a16 (xq 34) + a28 (xq 34) + b10 (yq 34) + b16 (yq 34) + b28 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a31 (xq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a19 (xq 43) + b19 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a11 (xq 48) + a17 (xq 48) + b11 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 41 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 48 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 64 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2 + 6 * Sx q 14 ^ 2 + 33 * Sx q 7 ^ 2 + 80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 64 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2 + 6 * Sy q 14 ^ 2 + 48 * Sy q 7 ^ 2 + 80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 19 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sy q 15)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L7


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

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

/-- Subcase g 44 = (5, 6). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (6, 1) → g 17 = (5, 0) →
  (g 29 = (0, 5) ∨ g 29 = (1, 6)) →
  (g 39 = (0, 1) ∨ g 39 = (1, 0)) →
  (g 19 = (5, 6) ∨ g 19 = (6, 5)) →
  g 44 = (5, 6) →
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
  g 11 = (6, 1) → g 17 = (5, 0) →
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
  g 11 = (6, 1) → g 17 = (5, 0) →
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
  g 11 = (6, 1) → g 17 = (5, 0) →
  g 44 = (6, 5) → g 19 = (5, 6) → g 29 = (1, 6) → g 39 = (1, 0) →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 g hinj h47 h23 h35 h41 h11 h17 h29 h39 hR19 hR44 h20
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
  have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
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
  · have hq44 : q 44 = 1 := Fin.ext (by simp [hq, h44_01])
    have h39_7 : g 39 = (1, 0) := by
      rcases h39 with h | h
      · exact absurd (hinj (h.trans h44_01.symm)) (by decide)
      · exact h
    have hq39_7 : q 39 = 7 := Fin.ext (by simp [hq, h39_7])
    dsimp only; rw [obj_eq_grid g q hq]
    exact L7.bound q hq11 hq17 hq23 hq35 hq39_7 hq41 hq44 hq47 hq29 hq19 hq20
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
  · exact absurd (hinj (h44_50.trans (h17).symm)) (by decide)
  · exact h1 g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 h44_56 h20
  · exact absurd (hinj (h44_61.trans (h11).symm)) (by decide)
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

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
