import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1: pins g 20 = (0, 5), g 43 = (5, 6), splits g 7 = (1, 1) vs g 7 = (3, 0). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-1627) (-1243) (-1122) 804 (-1076) 1 1) (f7 886 (-29) 0 (-856) 16744 (-1068) 1) (f7 0 1 (-1370) 16952 (-938) 17160 0) (f7 1674 (-770) 28944 1 255 1 3800) (f7 (-1627) 20488 (-1627) 2586 950 (-51) 1275) (f7 29232 (-1627) (-163) 471 19656 (-1627) 29520) (f7 (-1627) 1 17784 470 (-1627) 32400 (-868))
private def V : Fin 49 → ℤ := f49 (f7 0 0 8729 7777 8795 12014 0) (f7 0 6865 4379 3674 4379 6876 0) (f7 8796 4405 2411 2019 2411 4404 8881) (f7 7838 3703 2019 1627 2019 3733 7891) (f7 8891 4457 2411 2019 2411 4468 8933) (f7 0 6955 4483 3755 4483 6965 12267) (f7 0 0 9067 8029 9088 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 144 64 16 0 0) (f7 0 272 160 80 32 16 0) (f7 464 320 208 128 80 64 80) (f7 544 400 288 208 160 144 160) (f7 656 512 400 320 272 256 272) (f7 0 656 544 464 416 400 416) (f7 0 0 720 640 592 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 106 163 547 (-537) 0) (f7 0 243 93 (-98) 315 311 0) (f7 748 44 275 (-1101) 118 157 154) (f7 630 354 (-1088) (-1592) 0 (-160) 114) (f7 472 5 (-585) (-1088) (-39) 0 75) (f7 0 217 99 39 0 174 114) (f7 0 0 60 20 17 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 650 590 472 (-558) 0) (f7 0 279 91 315 275 236 0) (f7 493 296 178 118 79 118 114) (f7 375 (-138) (-1128) 0 (-39) (-199) 75) (f7 335 139 20 (-39) (-639) (-39) (-72)) (f7 0 178 60 0 (-39) 135 (-734)) (f7 0 0 20 (-19) (-58) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 928 1088 1312 1600 0) (f7 0 544 640 800 1024 1312 0) (f7 288 320 416 576 800 1088 1440) (f7 128 160 256 416 640 928 1280) (f7 32 64 160 320 544 832 1184) (f7 0 32 128 288 512 800 1152) (f7 0 0 160 320 544 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 261 213 261 405 0) (f7 0 357 213 144 96 144 0) (f7 645 (-482) (-1880) 0 (-48) 0 144) (f7 672 336 96 (-48) (-2527) (-48) 96) (f7 720 384 144 (-2501) (-1829) 0 144) (f7 0 357 288 144 96 144 146) (f7 0 0 79 384 336 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-48) 0 144 0) (f7 0 96 (-48) (-117) (-2077) (-117) 0) (f7 384 123 (-3634) (-261) (-309) (-261) (-117)) (f7 411 (-1671) (-4446) (-309) (-357) (-309) (-165)) (f7 459 123 (-117) (-261) (-309) (-261) (-117)) (f7 0 267 (-1812) (-117) (-165) (-117) 27) (f7 0 0 267 123 75 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 3200 3136 3200 3392 0) (f7 0 2560 2368 2304 2368 2560 0) (f7 2176 1856 1664 1600 1664 1856 2176) (f7 1600 1280 1088 1024 1088 1280 1600) (f7 1152 832 640 576 640 832 1152) (f7 0 512 320 256 320 512 832) (f7 0 0 128 64 128 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 4789 4137 4644 4588 0) (f7 0 4566 4398 4342 4365 4309 0) (f7 4566 2950 1420 718 4119 4141 4197) (f7 4398 4119 3951 0 3951 4086 4141) (f7 4324 4063 1472 3839 3895 4063 4197) (f7 0 3954 3951 3895 2922 4119 4365) (f7 0 0 4119 4063 4119 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 671 615 116 470 0) (f7 0 233 (-805) 224 246 190 0) (f7 447 (-1169) 0 (-56) 0 23 79) (f7 97 0 (-3416) (-4119) (-3395) (-33) 23) (f7 206 (-56) (-224) (-3349) (-2626) (-56) 79) (f7 0 0 (-168) (-224) (-168) 0 246) (f7 0 0 0 (-56) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-879) 232 360 312 0) (f7 0 (-311) 232 288 232 (-322) 0) (f7 (-945) 205 259 387 334 206 (-1031)) (f7 280 259 0 (-256) 0 270 (-689)) (f7 (-1040) 153 256 384 256 142 270) (f7 0 105 128 256 128 14 (-2473)) (f7 0 0 (-1216) (-826) (-1238) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-128) 0 23 0) (f7 0 (-14) (-128) (-256) (-128) (-105) 0) (f7 (-270) (-142) (-256) (-1128) (-680) (-153) (-152)) (f7 (-142) (-270) (-1128) (-1576) (-131) (-259) (-280)) (f7 (-78) (-206) (-334) (-1128) (-680) (-205) (-152)) (f7 0 (-184) (-232) (-288) (-232) (-104) 51) (f7 0 0 (-360) (-418) (-104) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 104 (-40) (-184) (-40) 0) (f7 0 (-199) (-40) (-16) (-40) (-184) 0) (f7 (-199) (-55) 89 144 0 (-66) (-210)) (f7 (-146) (-2) (-400) (-688) (-144) (-74) (-218)) (f7 (-2) (-119) (-112) 0 0 (-130) (-87)) (f7 0 (-576) (-144) (-90) (-144) (-274) (-130)) (f7 0 0 (-288) (-234) (-154) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 154 234 288 432 0) (f7 0 274 144 (-23) 144 263 0) (f7 87 130 (-504) (-984) 112 119 2) (f7 218 74 144 (-1464) (-984) 2 146) (f7 210 66 0 (-984) (-504) 55 199) (f7 0 184 40 0 40 184 343) (f7 0 0 184 40 (-104) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 384 0 0) (f7 0 0 0 0 0 192 0) (f7 0 0 0 0 0 0 384) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 159 110 62 110 0) (f7 0 100 (-786) 95 47 62 0) (f7 100 (-816) (-2019) 47 (-2050) 47 (-2)) (f7 58 100 47 (-3236) 47 (-2) 47) (f7 100 (-814) 0 (-48) 0 (-849) 0) (f7 0 (-94) (-48) 0 48 0 48) (f7 0 0 (-94) 48 (-147) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 2735 2686 2735 2877 0) (f7 0 2735 2686 2735 2783 2732 0) (f7 2735 2783 2735 2783 (-929) 2683 2169) (f7 2688 2737 2688 2737 (-1702) 0 2677) (f7 2737 2688 2737 2688 2732 2683 2635) (f7 0 2673 2688 616 2625 2635 2683) (f7 0 0 2673 2625 2576 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-518) 0 176 112 0) (f7 0 (-64) 112 176 112 (-64) 0) (f7 (-585) 112 (-64) 112 (-152) 86 (-90)) (f7 (-63) 113 (-504) 184 8 59 (-117)) (f7 (-142) 34 (-152) 360 184 23 (-153)) (f7 0 (-142) 34 (-2) 8 (-153) (-1824)) (f7 0 0 (-142) (-178) (-168) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 168 178 142 318 0) (f7 0 153 (-8) (-184) (-34) 142 0) (f7 153 (-23) (-184) (-360) (-184) (-34) 142) (f7 117 (-59) (-8) (-184) (-8) (-113) 63) (f7 90 (-86) 64 (-112) 64 (-112) 64) (f7 0 64 (-112) (-176) (-112) 64 240) (f7 0 0 (-176) 0 64 0 0)
private def a0 : Fin 7 → ℤ := f7 (-37) (-44) (-150) (-208) (-66) (-74) (-81)
private def a1 : Fin 7 → ℤ := f7 42 37 29 22 15 7 0
private def a2 : Fin 7 → ℤ := f7 33 25 20 15 7 0 (-7)
private def a3 : Fin 7 → ℤ := f7 8 3 (-4) (-9) (-15) (-20) (-25)
private def a4 : Fin 7 → ℤ := f7 73 65 58 46 43 36 28
private def a5 : Fin 7 → ℤ := f7 12 (-16) 4 12 4 (-3) (-11)
private def a6 : Fin 7 → ℤ := f7 0 (-7) (-15) (-22) (-29) (-37) (-44)
private def a7 : Fin 7 → ℤ := f7 0 (-7) (-15) (-22) (-29) (-37) (-74)
private def b0 : Fin 7 → ℤ := f7 5 3 2 0 (-2) (-3) (-5)
private def b1 : Fin 7 → ℤ := f7 8 6 2 3 2 0 (-2)
private def b2 : Fin 7 → ℤ := f7 2 0 (-2) (-3) (-5) (-6) (-8)
private def b3 : Fin 7 → ℤ := f7 2131 2129 2128 2126 2125 2123 2122
private def b4 : Fin 7 → ℤ := f7 (-2117) (-2119) (-2120) (-2122) (-2123) (-2125) (-2126)
private def b5 : Fin 7 → ℤ := f7 6 5 3 2 0 (-2) (-3)
private def b6 : Fin 7 → ℤ := f7 5 3 2 0 (-2) (-3) (-5)
private def b7 : Fin 7 → ℤ := f7 2 0 (-2) (-3) (-5) (-6) (-11)
private def a8 : Fin 7 → ℤ := f7 69 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 69 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 (-868) 0 (-9) (-17) (-9) (-17) (-17)
private def a11 : Fin 7 → ℤ := f7 890 882 873 873 545 856 856
private def a12 : Fin 7 → ℤ := f7 0 3 0 (-9) (-12) (-14) 0
private def a13 : Fin 7 → ℤ := f7 (-873) (-882) (-890) (-899) (-902) (-905) (-908)
private def a14 : Fin 7 → ℤ := f7 0 (-9) (-17) (-9) (-17) (-9) (-17)
private def a15 : Fin 7 → ℤ := f7 9 0 (-9) 0 (-9) 0 (-9)
private def b8 : Fin 7 → ℤ := f7 (-462) 0 (-26) (-17) (-9) 0 9
private def b9 : Fin 7 → ℤ := f7 0 (-30) (-17) (-9) 0 9 17
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 (-17) (-35)
private def b11 : Fin 7 → ℤ := f7 17 17 17 17 17 17 0
private def b12 : Fin 7 → ℤ := f7 (-17) (-17) (-17) (-17) (-17) (-17) (-17)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 102 (-382) 0 (-50) (-52) (-73) (-75)
private def a17 : Fin 7 → ℤ := f7 112 (-372) 10 (-41) (-42) (-64) (-65)
private def a18 : Fin 7 → ℤ := f7 88 42 0 (-10) (-52) (-47) (-163)
private def a19 : Fin 7 → ℤ := f7 (-227) (-239) (-250) (-282) (-292) (-325) (-463)
private def a20 : Fin 7 → ℤ := f7 344 318 302 275 262 252 114
private def a21 : Fin 7 → ℤ := f7 39 16 0 (-27) (-43) (-53) (-65)
private def b16 : Fin 7 → ℤ := f7 (-1563) (-1555) (-1510) (-1576) (-1532) (-1523) (-1479)
private def b17 : Fin 7 → ℤ := f7 (-40) (-32) 13 (-53) (-8) 0 45
private def b18 : Fin 7 → ℤ := f7 (-1) (-49) (-22) (-38) 11 80 (-55)
private def b19 : Fin 7 → ℤ := f7 (-1375) (-1079) (-1063) (-1129) (-935) (-887) (-839)
private def b20 : Fin 7 → ℤ := f7 (-378) (-362) (-322) (-234) (-122) 0 86
private def b21 : Fin 7 → ℤ := f7 1026 563 1046 803 1021 1368 1491
private def a22 : Fin 7 → ℤ := f7 712 686 660 26 0 (-26) (-52)
private def a23 : Fin 7 → ℤ := f7 (-26) (-52) (-78) (-104) (-130) (-156) (-790)
private def a24 : Fin 7 → ℤ := f7 52 (-107) 0 (-26) (-52) (-196) (-104)
private def a25 : Fin 7 → ℤ := f7 26 0 (-26) (-52) (-78) (-104) (-130)
private def a26 : Fin 7 → ℤ := f7 156 130 104 78 52 26 0
private def a27 : Fin 7 → ℤ := f7 0 130 104 78 52 26 (-608)
private def b22 : Fin 7 → ℤ := f7 4521 4521 4521 4521 4521 4323 4521
private def b23 : Fin 7 → ℤ := f7 (-399) (-399) (-399) (-399) (-399) (-399) (-949)
private def b24 : Fin 7 → ℤ := f7 201 0 201 201 201 201 201
private def b25 : Fin 7 → ℤ := f7 0 (-651) 0 (-344) 0 0 0
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 (-446) 0 0 0 0 0 0
private def a28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a30 : Fin 7 → ℤ := f7 (-287) (-287) (-287) (-287) (-287) (-287) (-287)
private def a31 : Fin 7 → ℤ := f7 287 287 287 287 287 287 287
private def a32 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a33 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 998 1396 1397 1397 1397 1397 1413
private def b29 : Fin 7 → ℤ := f7 (-317) (-17) (-17) (-17) (-16) 0 0
private def b30 : Fin 7 → ℤ := f7 (-17) (-1) (-1) (-1) 0 0 0
private def b31 : Fin 7 → ℤ := f7 (-32) (-31) (-31) (-31) (-15) (-14) (-14)
private def b32 : Fin 7 → ℤ := f7 (-1) 0 0 0 0 16 17
private def b33 : Fin 7 → ℤ := f7 (-49) 0 0 0 0 0 (-80)
private def a34 : Fin 7 → ℤ := f7 16 (-10) 0 (-64) (-54) (-79) (-69)
private def a35 : Fin 7 → ℤ := f7 26 0 10 (-54) (-44) (-69) (-59)
private def a36 : Fin 7 → ℤ := f7 7 38 79 39 16 (-64) (-149)
private def a37 : Fin 7 → ℤ := f7 80 0 (-57) (-80) (-138) (-79) (-110)
private def b34 : Fin 7 → ℤ := f7 71 58 64 0 95 82 87
private def b35 : Fin 7 → ℤ := f7 (-7) (-20) (-14) (-28) 0 4 9
private def b36 : Fin 7 → ℤ := f7 (-75) (-37) 0 14 0 (-67) (-134)
private def b37 : Fin 7 → ℤ := f7 31 (-38) (-80) (-95) (-80) (-43) (-13)
private def a38 : Fin 7 → ℤ := f7 121 89 80 49 (-839) 8 0
private def a39 : Fin 7 → ℤ := f7 80 72 40 32 0 (-8) (-255)
private def a40 : Fin 7 → ℤ := f7 161 (-374) 121 89 80 49 (-198)
private def a41 : Fin 7 → ℤ := f7 (-703) 0 (-32) (-40) (-72) (-80) (-112)
private def a42 : Fin 7 → ℤ := f7 0 (-32) (-40) (-72) (-80) (-112) (-121)
private def b38 : Fin 7 → ℤ := f7 (-11) (-529) 0 (-24) (-18) (-533) (-44)
private def b39 : Fin 7 → ℤ := f7 62 68 44 50 26 32 0
private def b40 : Fin 7 → ℤ := f7 997 965 971 947 953 928 934
private def b41 : Fin 7 → ℤ := f7 (-942) (-943) (-960) (-954) (-979) (-973) (-1005)
private def b42 : Fin 7 → ℤ := f7 26 (-6) 0 (-39) (-18) (-42) (-36)
private def a43 : Fin 7 → ℤ := f7 140 127 41 52 38 38 0
private def a44 : Fin 7 → ℤ := f7 (-38) (-51) (-88) (-126) (-259) (-140) (-177)
private def a45 : Fin 7 → ℤ := f7 102 59 51 13 0 (-1) (-59)
private def b43 : Fin 7 → ℤ := f7 48 34 11 (-3) (-20) 23 0
private def b44 : Fin 7 → ℤ := f7 (-79) (-93) (-116) (-130) (-147) (-104) (-127)
private def b45 : Fin 7 → ℤ := f7 123 107 93 69 0 96 82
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
  | 14 => m6 s + a3 (xIdx s) + a12 (xIdx s) + a38 (xIdx s) + b3 (yIdx s) + b12 (yIdx s) + b38 (yIdx s)
  | 15 => m7 s + a16 (xIdx s) + b16 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => m13 s + a4 (xIdx s) + a13 (xIdx s) + a22 (xIdx s) + a31 (xIdx s) + b4 (yIdx s) + b13 (yIdx s) + b22 (yIdx s) + b31 (yIdx s)
  | 21 => m14 s + a34 (xIdx s) + b34 (yIdx s)
  | 22 => m16 s
  | 24 => a41 (xIdx s) + b41 (yIdx s)
  | 25 => a44 (xIdx s) + b44 (yIdx s)
  | 26 => m2 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 27 => m5 s + a20 (xIdx s) + a25 (xIdx s) + a29 (xIdx s) + b20 (yIdx s) + b25 (yIdx s) + b29 (yIdx s)
  | 31 => m8 s + a17 (xIdx s) + b17 (yIdx s)
  | 32 => a6 (xIdx s) + a14 (xIdx s) + a37 (xIdx s) + b6 (yIdx s) + b14 (yIdx s) + b37 (yIdx s)
  | 33 => m10 s
  | 34 => a26 (xIdx s) + a32 (xIdx s) + a42 (xIdx s) + b26 (yIdx s) + b32 (yIdx s) + b42 (yIdx s)
  | 37 => m12 s
  | 38 => a7 (xIdx s) + a15 (xIdx s) + a45 (xIdx s) + b7 (yIdx s) + b15 (yIdx s) + b45 (yIdx s)
  | 43 => m15 s + a21 (xIdx s) + a35 (xIdx s) + b21 (yIdx s) + b35 (yIdx s)
  | 45 => m17 s
  | 48 => a27 (xIdx s) + a33 (xIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (!(i.val == 20 && s.val == 5))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 9 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 163 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 48 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 16 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 13 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 4152 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 24 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 12 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 2737 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (20, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (32, a6, 0, fun _ => 0), (38, a7, 0, fun s => 1 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 6 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a8, (-6), fun _ => 0), (26, a9, 0, fun s => 2 * s ^ 2), (2, a10, 8, fun _ => 0), (5, a11, 0, fun _ => 0), (14, a12, 0, fun _ => 0), (20, a13, 0, fun _ => 0), (32, a14, 0, fun _ => 0), (38, a15, 0, fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 5 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a16, (-6), fun _ => 0), (31, a17, 0, fun s => 2 * s ^ 2), (7, a18, 0, fun s => 8 * s ^ 2), (3, a19, 6, fun _ => 0), (27, a20, 0, fun _ => 0), (43, a21, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -72 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a22, 6, fun _ => 0), (6, a23, 0, fun _ => 0), (13, a24, 0, fun _ => 0), (27, a25, 0, fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun s => 6 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 688 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a28, 6, fun _ => 0), (27, a29, 0, fun _ => 0), (6, a30, 0, fun _ => 0), (20, a31, 0, fun _ => 0), (34, a32, 0, fun _ => 0), (48, a33, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a34, 0, fun _ => 0), (43, a35, 0, fun s => 7 * s ^ 2), (10, a36, 0, fun _ => 0), (32, a37, 0, fun s => 20 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -75 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a38, (-8), fun _ => 0), (4, a39, 0, fun _ => 0), (9, a40, 0, fun _ => 0), (24, a41, 0, fun _ => 0), (34, a42, 0, fun s => 8 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 2 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a43, 0, fun _ => 0), (25, a44, 0, fun _ => 0), (38, a45, 0, fun s => 24 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-6), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (20, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (32, b6, 0, fun _ => 0), (38, b7, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 42 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b8, (-6), fun _ => 0), (26, b9, 0, fun s => 2 * s ^ 2), (2, b10, (-4), fun _ => 0), (5, b11, 0, fun _ => 0), (14, b12, 0, fun _ => 0), (20, b13, 0, fun _ => 0), (32, b14, 0, fun _ => 0), (38, b15, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b16, (-6), fun _ => 0), (31, b17, 0, fun s => 2 * s ^ 2), (7, b18, 2, fun s => 8 * s ^ 2), (3, b19, 6, fun _ => 0), (27, b20, 0, fun _ => 0), (43, b21, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -1492 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b22, (-6), fun _ => 0), (6, b23, 0, fun _ => 0), (13, b24, 0, fun _ => 0), (27, b25, 0, fun _ => 0), (34, b26, 0, fun _ => 0), (48, b27, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 4323 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b28, (-6), fun _ => 0), (27, b29, 0, fun _ => 0), (6, b30, 0, fun _ => 0), (20, b31, 0, fun _ => 0), (34, b32, 0, fun _ => 0), (48, b33, 0, fun s => 4 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1399 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b34, 0, fun _ => 0), (43, b35, 0, fun s => 7 * s ^ 2), (10, b36, 0, fun _ => 0), (32, b37, 0, fun s => 20 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 14 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b38, 0, fun _ => 0), (4, b39, 0, fun _ => 0), (9, b40, 0, fun _ => 0), (24, b41, 0, fun _ => 0), (34, b42, 0, fun s => 8 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 33 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b43, 0, fun _ => 0), (25, b44, 0, fun _ => 0), (38, b45, 0, fun s => 24 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 221115 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 224327 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hne_20_5 : q 20 ≠ 5) : obj q ≤ 228768 := by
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 445442 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 9 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 163 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_7, Yf_35, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 48 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 4152 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m13 (q 20) - 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 12 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 2737 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) - (1 * Sx q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx0 6 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) - (2 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx1 5 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) - (2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ -72 := by
    convert chainVal_zero_le_dpList xq sx2 (-72) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_43, Xf_47, Xf_48, Xf_6, Xf_1, Xf_0]; ring
  have hcx_3 : (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) - (6 * Sx q 7 ^ 2) ≤ 688 := by
    convert chainVal_zero_le_dpList xq sx3 688 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) - (7 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ -75 := by
    convert chainVal_zero_le_dpList xq sx5 (-75) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx6 2 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) - (0) ≤ 42 := by
    convert chainVal_zero_le_dpList yq sy0 42 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) - (2 * Sy q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_35, Yf_6, Yf_7]; ring
  have hcy_2 : (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) - (2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ -1492 := by
    convert chainVal_zero_le_dpList yq sy2 (-1492) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_43, Yf_47, Yf_48, Yf_6, Yf_1, Yf_0]; ring
  have hcy_3 : (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) - (0) ≤ 4323 := by
    convert chainVal_zero_le_dpList yq sy3 4323 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) - (4 * Sy q 7 ^ 2) ≤ 1399 := by
    convert chainVal_zero_le_dpList yq sy4 1399 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq41, Yf_42]; ring
  have hcy_5 : (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) - (7 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList yq sy5 14 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 33 := by
    convert chainVal_zero_le_dpList yq sy6 33 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 20)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) + (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) + (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) + (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) + (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) + (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) + (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) + (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) + (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) + (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) + (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) + (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) + (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) + (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a10 (xq 2) + b1 (yq 2) + b10 (yq 2)) + (a19 (xq 3) + b19 (yq 3)) + (a39 (xq 4) + b39 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a11 (xq 5) + b0 (yq 5) + b11 (yq 5)) + (a23 (xq 6) + a30 (xq 6) + b23 (yq 6) + b30 (yq 6)) + (a18 (xq 7) + b18 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a8 (xq 8) + b2 (yq 8) + b8 (yq 8)) + (m3 (q 9) + a40 (xq 9) + b40 (yq 9)) + (a36 (xq 10) + b36 (yq 10)) + 0 + (a43 (xq 12) + b43 (yq 12)) + (m4 (q 13) + a24 (xq 13) + a28 (xq 13) + b24 (yq 13) + b28 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a12 (xq 14) + a38 (xq 14) + b3 (yq 14) + b12 (yq 14) + b38 (yq 14)) + (m7 (q 15) + a16 (xq 15) + b16 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (m13 (q 20) + a4 (xq 20) + a13 (xq 20) + a22 (xq 20) + a31 (xq 20) + b4 (yq 20) + b13 (yq 20) + b22 (yq 20) + b31 (yq 20)) + (m14 (q 21) + a34 (xq 21) + b34 (yq 21)) + (m16 (q 22)) + 0 + (a41 (xq 24) + b41 (yq 24)) + (a44 (xq 25) + b44 (yq 25)) + (m2 (q 26) + a5 (xq 26) + a9 (xq 26) + b5 (yq 26) + b9 (yq 26)) + (m5 (q 27) + a20 (xq 27) + a25 (xq 27) + a29 (xq 27) + b20 (yq 27) + b25 (yq 27) + b29 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a17 (xq 31) + b17 (yq 31)) + (a6 (xq 32) + a14 (xq 32) + a37 (xq 32) + b6 (yq 32) + b14 (yq 32) + b37 (yq 32)) + (m10 (q 33)) + (a26 (xq 34) + a32 (xq 34) + a42 (xq 34) + b26 (yq 34) + b32 (yq 34) + b42 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a7 (xq 38) + a15 (xq 38) + a45 (xq 38) + b7 (yq 38) + b15 (yq 38) + b45 (yq 38)) + 0 + 0 + 0 + 0 + (m15 (q 43) + a21 (xq 43) + a35 (xq 43) + b21 (yq 43) + b35 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a27 (xq 48) + a33 (xq 48) + b27 (yq 48) + b33 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 9 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 12 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 3 ^ 2 + 2 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2 + 2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 6 * Sx q 7 ^ 2 + 7 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 2 * Sy q 9 ^ 2 + 2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 4 * Sy q 7 ^ 2 + 7 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 80 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-100736) (-76160) (-63871) 0 (-60159) 0 1) (f7 41683 6400 0 (-51541) 1071616 (-62009) 1) (f7 1 92278 (-73216) 1084928 (-64725) 1098240 978432) (f7 116353 (-42496) 1852416 (-26026) 0 0 1) (f7 (-100736) 1311232 (-100736) 156070 54529 (-13525) 48279) (f7 1870848 (-100736) (-1536) (-10012) 1257984 (-100736) 1889280) (f7 (-100736) 311340 1138176 40704 (-100736) 2073600 (-48789))
private def V : Fin 49 → ℤ := f49 (f7 0 0 561152 499200 561493 0 0) (f7 0 438784 280576 233515 279381 438528 0) (f7 562901 280576 150912 125824 150912 280320 567253) (f7 504704 234795 125824 100736 125824 234837 505088) (f7 565632 282581 150912 125824 150912 282325 571947) (f7 0 441728 283520 236459 282325 441472 787200) (f7 0 0 571008 505301 574293 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 9216 4096 1024 0 0) (f7 0 17408 10240 5120 2048 1024 0) (f7 29696 20480 13312 8192 5120 4096 5120) (f7 34816 25600 18432 13312 10240 9216 10240) (f7 41984 32768 25600 20480 17408 16384 17408) (f7 0 41984 34816 29696 26624 25600 26624) (f7 0 0 46080 40960 37888 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 41643 34048 26752 0 0) (f7 0 36267 24619 17323 14592 12160 0) (f7 36267 24107 12459 (-67968) 2731 4864 2432) (f7 28971 16811 5163 (-2133) (-4565) (-2133) 0) (f7 21675 9515 (-38101) (-4565) (-43648) (-4565) (-2432)) (f7 0 7083 (-213) (-15531) (-4565) 6784 (-512)) (f7 0 0 2219 (-213) 1920 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 47403 35243 27947 0 0) (f7 0 37675 811 (-8960) 15787 13355 0) (f7 37675 25515 18219 10923 (-35029) 6059 8192) (f7 30379 18219 10923 (-101376) 1195 3627 5760) (f7 27947 15787 8491 1195 (-1237) 1195 8192) (f7 0 17707 0 3627 1195 12544 896) (f7 0 0 7979 5547 3115 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 130176 140416 154752 0 0) (f7 0 105600 111744 121984 136320 154752 0) (f7 89216 91264 97408 107648 121984 140416 162944) (f7 78976 81024 87168 97408 111744 130176 152704) (f7 72832 74880 81024 91264 105600 124032 146560) (f7 0 72832 78976 89216 103552 121984 144512) (f7 0 0 81024 91264 105600 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 45325 42272 45325 0 0) (f7 0 57539 (-13861) 39219 (-12325) 45325 0) (f7 75859 12213 (-87731) (-129728) (-87389) 0 39992) (f7 85019 63645 (-127861) 39219 (-127520) 33885 36939) (f7 94179 72805 57539 (-127723) 39992 36939 39992) (f7 0 58312 (-13088) 58312 (-11552) 46099 49152) (f7 0 0 88845 38976 64419 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 230384 227331 230384 0 0) (f7 0 236491 227331 129813 221997 231157 0) (f7 254811 116936 (-341) 221997 0 221997 218944) (f7 263971 248704 (-34365) (-74283) (-34024) 218944 221997) (f7 279237 125731 10459 234211 10800 120397 225051) (f7 0 190997 102264 243371 234211 231157 234211) (f7 0 0 273904 253123 249477 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 204800 200704 204800 0 0) (f7 0 163840 151552 147456 151552 163840 0) (f7 139264 118784 106496 102400 106496 118784 139264) (f7 102400 81920 69632 65536 69632 81920 102400) (f7 73728 53248 40960 36864 40960 53248 73728) (f7 0 32768 20480 16384 20480 32768 53248) (f7 0 0 8192 4096 8192 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 84125 74784 109341 0 0) (f7 0 85891 19467 (-4765) 90795 87085 0) (f7 110045 (-3883) 80371 76661 79667 (-2688) 79667) (f7 98917 (-28200) (-143861) 65533 (-140576) 72248 75957) (f7 95208 76661 65533 61824 65533 0 79667) (f7 0 80371 69243 65533 4096 67235 90795) (f7 0 0 80371 76661 80371 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 14883 51227 40099 0 0) (f7 0 40803 (-72080) 25965 21552 17843 0) (f7 40803 22256 11128 (-212421) (-164808) (-71931) 10424) (f7 29675 11128 0 (-3709) (-209819) 3005 6715) (f7 25965 7419 (-3709) (-7419) (-160115) 6715 10424) (f7 0 11128 0 (-3709) 0 11128 21552) (f7 0 0 11128 7419 11128 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 8192 7936 (-73557) 0 0) (f7 0 (-8192) 0 5589 1195 (-1877) 0) (f7 (-74965) 0 8192 0 5248 256 5248) (f7 (-3883) 4309 13440 8192 13440 5248 (-58624)) (f7 4309 (-2005) 5248 13141 6443 (-1749) 5248) (f7 0 (-5077) (-2944) 2645 (-1749) (-9941) (-1749)) (f7 0 0 (-11136) (-5547) 2645 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-2645) 5547 11136 0 0) (f7 0 9941 1749 (-4949) 2944 5077 0) (f7 (-11776) 1749 (-6443) (-13141) (-5248) 2005 (-4309)) (f7 2944 (-5248) (-13440) (-5248) (-13440) (-5248) 3883) (f7 (-5248) (-256) (-5248) 0 (-29867) 0 8192) (f7 0 1877 (-1195) (-5589) 0 8192 0) (f7 0 0 0 (-7936) (-8192) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-61227) 1493 0 0 0) (f7 0 (-7467) 1749 10709 2944 (-6272) 0) (f7 (-62976) 1749 10965 1749 853 2005 0) (f7 (-1579) 7637 0 0 0 9216 0) (f7 7637 (-256) 8021 11563 853 0 3285) (f7 0 (-9472) (-1195) 2347 0 (-9216) 0) (f7 0 0 (-10411) (-6869) (-9216) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 9216 6869 10411 0 0) (f7 0 9216 0 (-2347) 1195 9472 0) (f7 (-3285) 0 (-37760) (-68480) (-37760) 256 (-7637)) (f7 0 (-9216) 0 (-99200) (-68480) (-7637) 1579) (f7 0 (-2005) (-37760) (-1749) (-37760) (-1749) (-12331)) (f7 0 6272 (-2944) (-10709) (-1749) 7467 16683) (f7 0 0 0 (-1493) 7467 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 2603 0 0 0) (f7 0 (-2475) (-2603) (-75051) 128 (-2475) 0) (f7 (-2475) (-5077) (-2475) (-174080) (-2688) (-55253) (-4011)) (f7 128 (-2475) (-5077) (-2475) (-173141) (-7893) (-5291)) (f7 (-2475) (-5077) (-2475) 128 (-2688) (-5291) (-7893)) (f7 0 (-2816) (-5419) (-76373) (-7168) (-4565) (-5291)) (f7 0 0 (-8021) (-7168) (-9771) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 4693 2091 2944 0 0) (f7 0 (-512) 0 (-145835) 0 (-2261) 0) (f7 2816 213 (-2603) (-5205) (-2603) 0 (-2603)) (f7 213 2816 0 (-337792) 0 (-2603) (-5205)) (f7 (-1067) 0 (-2603) 0 (-2603) 0 (-2603)) (f7 0 (-2603) (-5205) (-146176) (-2475) (-2603) 0) (f7 0 0 (-5077) (-7680) (-5077) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-42496) (-6400) (-42837) 0 0) (f7 0 (-11264) 0 4864 1195 (-10069) 0) (f7 (-44245) 0 (-13184) (-35712) (-13184) 256 (-11008)) (f7 (-13099) (-1835) 0 11264 (-35712) 4267 (-34048)) (f7 (-46976) (-2005) (-11264) (-35712) 9515 (-1749) (-8704)) (f7 0 (-13269) (-2005) (-1237) (-1749) (-13013) (-125696)) (f7 0 0 (-10112) (-34261) (-13013) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-256) (-768) (-3157) 0 0) (f7 0 (-256) (-11520) (-12032) (-11264) 0 0) (f7 (-4565) (-11520) (-22784) (-13269) (-2005) (-11264) 0) (f7 (-6272) (-17536) (-13269) (-2005) (-13269) (-11435) (-171)) (f7 (-2261) (-13525) (-3200) (-13269) (-2005) (-13269) (-2005)) (f7 0 (-3200) (-14464) (-18133) (-13269) (-2005) 9259) (f7 0 0 (-3200) (-6869) (-2005) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 (-7936) (-12203) (-23637) 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 (-4565) (-7424) 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 (-31189) 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-2859) 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 56064 39424 56064 53632 56064 56064 56064
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 (-5547) 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 2133 2133 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 2773 2773 640 640 640 640 640
private def a9 : Fin 7 → ℤ := f7 (-2560) (-3115) (-3755) (-4395) (-3755) (-4395) (-5035)
private def a10 : Fin 7 → ℤ := f7 640 0 (-640) (-1280) (-1920) (-2560) (-3200)
private def a11 : Fin 7 → ℤ := f7 1195 1835 1195 (-37973) 0 (-640) 0
private def a12 : Fin 7 → ℤ := f7 1835 1195 555 0 (-640) 0 (-640)
private def a13 : Fin 7 → ℤ := f7 3115 2475 1835 1280 640 1280 640
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 (-24235) 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 (-63189) (-640) (-341) (-640) (-341) (-683) (-981)
private def b10 : Fin 7 → ℤ := f7 299 0 299 0 299 0 (-341)
private def b11 : Fin 7 → ℤ := f7 (-61141) 43 341 0 (-299) (-597) (-896)
private def b12 : Fin 7 → ℤ := f7 (-299) 0 (-299) 0 (-341) (-640) (-341)
private def b13 : Fin 7 → ℤ := f7 0 (-341) (-683) (-341) (-683) (-341) (-640)
private def a14 : Fin 7 → ℤ := f7 4845 (-21120) 4141 0 (-552) (-4213) (-1256)
private def a15 : Fin 7 → ℤ := f7 6624 2963 5920 1779 1227 (-2435) 523
private def a16 : Fin 7 → ℤ := f7 5803 981 43 (-3712) (-2688) (-1323) (-299)
private def a17 : Fin 7 → ℤ := f7 74283 77355 78677 79659 80640 74411 67627
private def a18 : Fin 7 → ℤ := f7 (-981) 0 981 (-11776) (-10795) 6400 (-27989)
private def a19 : Fin 7 → ℤ := f7 (-89856) (-88533) (-85461) (-84523) (-83499) (-89515) (-87509)
private def b14 : Fin 7 → ℤ := f7 (-2347) (-1912) 0 (-2947) (-3285) (-2851) (-939)
private def b15 : Fin 7 → ℤ := f7 1325 1760 3672 (-1152) 387 821 2733
private def b16 : Fin 7 → ℤ := f7 14893 14168 11608 10883 13955 15235 14509
private def b17 : Fin 7 → ℤ := f7 (-114005) (-110933) (-109611) (-108587) (-107264) (-105941) (-133291)
private def b18 : Fin 7 → ℤ := f7 79613 78888 84008 69640 86355 83773 90749
private def b19 : Fin 7 → ℤ := f7 7040 (-15787) 11435 12459 13781 (-13653) 18176
private def a20 : Fin 7 → ℤ := f7 (-31915) 661 0 (-661) (-1707) (-1984) (-37717)
private def a21 : Fin 7 → ℤ := f7 73920 73259 72597 69888 70891 70613 69333
private def a22 : Fin 7 → ℤ := f7 (-70613) (-110144) (-74384) (-82805) (-73259) (-73920) (-75200)
private def a23 : Fin 7 → ℤ := f7 2645 1984 1323 661 0 (-661) (-1323)
private def a24 : Fin 7 → ℤ := f7 (-7936) 1984 1323 661 0 (-661) (-2645)
private def b20 : Fin 7 → ℤ := f7 (-83435) (-47307) (-47840) (-47392) (-46944) (-46795) (-47029)
private def b21 : Fin 7 → ℤ := f7 (-30576) (-25013) 85 (-448) 0 (-12437) 896
private def b22 : Fin 7 → ℤ := f7 (-1280) (-832) (-384) (-917) (-2816) (-21) 427
private def b23 : Fin 7 → ℤ := f7 (-747) (-299) (-832) (-384) 64 512 (-21)
private def b24 : Fin 7 → ℤ := f7 (-1579) 21 (-512) (-64) 384 533 (-1067)
private def a25 : Fin 7 → ℤ := f7 149 93 0 (-168) (-299) (-979) (-149)
private def a26 : Fin 7 → ℤ := f7 19 (-149) (-280) (-373) (-429) (-224) (-280)
private def a27 : Fin 7 → ℤ := f7 149 299 149 0 (-149) 0 (-149)
private def a28 : Fin 7 → ℤ := f7 448 299 448 299 149 299 149
private def a29 : Fin 7 → ℤ := f7 (-448) 0 (-149) (-299) (-832) (-299) (-34197)
private def b25 : Fin 7 → ℤ := f7 179 107 328 (-149) 72 0 221
private def b26 : Fin 7 → ℤ := f7 107 35 256 (-221) 0 (-72) 149
private def b27 : Fin 7 → ℤ := f7 (-1280) (-459) (-736) (-715) (-437) (-715) (-693)
private def b28 : Fin 7 → ℤ := f7 (-21) 256 277 0 277 299 21
private def b29 : Fin 7 → ℤ := f7 (-853) (-21) (-299) (-277) 0 (-277) (-555)
private def a30 : Fin 7 → ℤ := f7 811 (-2432) 0 (-3243) (-811) (-4053) (-1621)
private def a31 : Fin 7 → ℤ := f7 1621 (-1621) 811 (-2432) 0 (-3243) (-811)
private def a32 : Fin 7 → ℤ := f7 (-4437) 0 4821 5035 2816 (-2944) (-8704)
private def a33 : Fin 7 → ℤ := f7 8064 1835 (-3285) (-6272) (-4821) 0 4437
private def b30 : Fin 7 → ℤ := f7 4181 939 3243 0 2304 (-939) 1365
private def b31 : Fin 7 → ℤ := f7 4395 1152 3456 213 2517 (-725) 1579
private def b32 : Fin 7 → ℤ := f7 (-48085) (-6016) (-1195) 299 0 (-5760) (-10880)
private def b33 : Fin 7 → ℤ := f7 5120 (-640) (-5760) (-6059) (-4565) 256 4565
private def a34 : Fin 7 → ℤ := f7 140160 138112 140075 138027 139989 137941 139904
private def a35 : Fin 7 → ℤ := f7 0 1963 (-85) 1877 (-427) (-981) (-3029)
private def a36 : Fin 7 → ℤ := f7 2133 85 2048 0 1963 (-85) (-896)
private def a37 : Fin 7 → ℤ := f7 (-3840) (-1877) (-3925) (-1963) (-4011) (-4821) (-6869)
private def a38 : Fin 7 → ℤ := f7 3029 981 171 (-1877) 85 (-1963) 0
private def b34 : Fin 7 → ℤ := f7 3712 (-3115) 2475 427 (-171) (-2219) (-7168)
private def b35 : Fin 7 → ℤ := f7 597 0 (-2048) (-1237) (-3285) (-2475) (-4523)
private def b36 : Fin 7 → ℤ := f7 (-427) (-2475) (-3072) (-5120) (-5013) (-6357) (-6955)
private def b37 : Fin 7 → ℤ := f7 (-31104) (-30293) (-32341) (-31531) (-33579) (-32768) (-34816)
private def b38 : Fin 7 → ℤ := f7 37888 35840 35243 33195 34005 31957 32768
private def a39 : Fin 7 → ℤ := f7 3044 4124 (-1180) (-683) (-1863) 1180 0
private def a40 : Fin 7 → ℤ := f7 (-20850) (-19769) (-28985) (-24576) (-30990) (-22713) (-26951)
private def a41 : Fin 7 → ℤ := f7 24576 22201 19769 18588 19669 20452 20949
private def b39 : Fin 7 → ℤ := f7 (-50332) 1977 0 (-1550) 0 2233 683
private def b40 : Fin 7 → ℤ := f7 25899 27449 25472 23922 25472 27705 26155
private def b41 : Fin 7 → ℤ := f7 24576 26126 24149 22599 20551 26382 24832
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a35 (xIdx s) + b35 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a20 (xIdx s) + a27 (xIdx s) + b20 (yIdx s) + b27 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a36 (xIdx s) + b36 (yIdx s)
  | 10 => a32 (xIdx s) + b32 (yIdx s)
  | 12 => a39 (xIdx s) + b39 (yIdx s)
  | 13 => m4 s + a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a11 (xIdx s) + a34 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b34 (yIdx s)
  | 15 => m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 21 => m13 s + a30 (xIdx s) + b30 (yIdx s)
  | 22 => m15 s
  | 24 => a37 (xIdx s) + b37 (yIdx s)
  | 25 => a40 (xIdx s) + b40 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m5 s + a18 (xIdx s) + a22 (xIdx s) + a26 (xIdx s) + b18 (yIdx s) + b22 (yIdx s) + b26 (yIdx s)
  | 31 => m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a33 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b33 (yIdx s)
  | 33 => m10 s
  | 34 => a23 (xIdx s) + a28 (xIdx s) + a38 (xIdx s) + b23 (yIdx s) + b28 (yIdx s) + b38 (yIdx s)
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a41 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b41 (yIdx s)
  | 43 => m14 s + a19 (xIdx s) + a31 (xIdx s) + b19 (yIdx s) + b31 (yIdx s)
  | 45 => m16 s
  | 48 => a24 (xIdx s) + a29 (xIdx s) + b24 (yIdx s) + b29 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 41))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 256 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 608 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 5547 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 512 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 70784 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 763 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 264296 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 1024 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 927 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 83394 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 650 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -5072 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -13269 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-6), fun _ => 0), (26, a8, 0, fun s => 160 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 160 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 96 * s ^ 2), (7, a16, 0, fun s => 512 * s ^ 2), (3, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (43, a19, 0, fun s => 256 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -4188 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, 0, fun _ => 0), (13, a21, 0, fun _ => 0), (27, a22, 0, fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun s => 165 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a25, 6, fun _ => 0), (27, a26, 0, fun s => 4 * s ^ 2), (6, a27, (-6), fun _ => 0), (34, a28, 0, fun _ => 0), (48, a29, 0, fun s => 37 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 27 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a30, 0, fun _ => 0), (43, a31, 0, fun s => 629 * s ^ 2), (10, a32, 0, fun _ => 0), (32, a33, 0, fun s => 1280 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 6 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a34, (-8), fun _ => 0), (4, a35, 0, fun _ => 0), (9, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun s => 512 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 139905 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a39, 0, fun _ => 0), (25, a40, 0, fun _ => 0), (38, a41, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 56064 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-6), fun _ => 0), (26, b8, 0, fun s => 85 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 85 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -340 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 96 * s ^ 2), (7, b16, 2, fun s => 512 * s ^ 2), (3, b17, 6, fun _ => 0), (27, b18, 0, fun _ => 0), (43, b19, 0, fun s => 256 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -927 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, (-2), fun _ => 0), (13, b21, 0, fun _ => 0), (27, b22, 0, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 133 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -46794 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b25, (-6), fun _ => 0), (27, b26, 0, fun s => 4 * s ^ 2), (6, b27, 4, fun _ => 0), (34, b28, 0, fun _ => 0), (48, b29, 0, fun s => 69 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 25 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b30, 0, fun _ => 0), (43, b31, 0, fun s => 629 * s ^ 2), (10, b32, 0, fun _ => 0), (32, b33, 0, fun s => 1280 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 5 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b34, 0, fun _ => 0), (4, b35, 0, fun _ => 0), (9, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun s => 512 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b39, 0, fun _ => 0), (25, b40, 0, fun _ => 0), (38, b41, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 52281 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 15195175 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 13496574 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_43_41 : q 43 ≠ 41) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 43 && (q i).val == 41)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 41) = false := beq_false_of_ne (fun e => hne_43_41 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 128 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 28691749 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 608 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 5547 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_7, Yf_35, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 70784 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 763 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 264296 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 927 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 83394 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 650 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -5072 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -13269 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (160 * Sx q 9 ^ 2 + 160 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) - (96 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2) ≤ -4188 := by
    convert chainVal_zero_le_dpList xq sx2 (-4188) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_43, Xf_47, Xf_48, Xf_6, Xf_1, Xf_0]; ring
  have hcx_3 : (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (165 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_4 : (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) - (4 * Sx q 14 ^ 2 + 37 * Sx q 7 ^ 2) ≤ 27 := by
    convert chainVal_zero_le_dpList xq sx4 27 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_5 : (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) - (629 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx5 6 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) - (512 * Sx q 5 ^ 2) ≤ 139905 := by
    convert chainVal_zero_le_dpList xq sx6 139905 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 56064 := by
    convert chainVal_zero_le_dpList yq sy0 56064 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (85 * Sy q 9 ^ 2 + 85 * Sy q 3 ^ 2) ≤ -340 := by
    convert chainVal_zero_le_dpList yq sy1 (-340) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) - (96 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2) ≤ -927 := by
    convert chainVal_zero_le_dpList yq sy2 (-927) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_43, Yf_47, Yf_48, Yf_6, Yf_1, Yf_0]; ring
  have hcy_3 : (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (133 * Sy q 7 ^ 2) ≤ -46794 := by
    convert chainVal_zero_le_dpList yq sy3 (-46794) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_4 : (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) - (4 * Sy q 14 ^ 2 + 69 * Sy q 7 ^ 2) ≤ 25 := by
    convert chainVal_zero_le_dpList yq sy4 25 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_5 : (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) - (629 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy5 5 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) - (512 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ 52281 := by
    convert chainVal_zero_le_dpList yq sy7 52281 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) + (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) + (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) + (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) + (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) + (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) + (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) + (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) + (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a35 (xq 4) + b35 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a20 (xq 6) + a27 (xq 6) + b20 (yq 6) + b27 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a36 (xq 9) + b36 (yq 9)) + (a32 (xq 10) + b32 (yq 10)) + 0 + (a39 (xq 12) + b39 (yq 12)) + (m4 (q 13) + a21 (xq 13) + a25 (xq 13) + b21 (yq 13) + b25 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a34 (xq 14) + b3 (yq 14) + b11 (yq 14) + b34 (yq 14)) + (m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (m13 (q 21) + a30 (xq 21) + b30 (yq 21)) + (m15 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a40 (xq 25) + b40 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m5 (q 27) + a18 (xq 27) + a22 (xq 27) + a26 (xq 27) + b18 (yq 27) + b22 (yq 27) + b26 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a33 (xq 32) + b5 (yq 32) + b12 (yq 32) + b33 (yq 32)) + (m10 (q 33)) + (a23 (xq 34) + a28 (xq 34) + a38 (xq 34) + b23 (yq 34) + b28 (yq 34) + b38 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a41 (xq 38) + b6 (yq 38) + b13 (yq 38) + b41 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a19 (xq 43) + a31 (xq 43) + b19 (yq 43) + b31 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a24 (xq 48) + a29 (xq 48) + b24 (yq 48) + b29 (yq 48)) = _; abel
  have hbud : (256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 608 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 763 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 927 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 650 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 160 * Sx q 9 ^ 2 + 160 * Sx q 3 ^ 2 + 96 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2 + 165 * Sx q 7 ^ 2 + 4 * Sx q 14 ^ 2 + 37 * Sx q 7 ^ 2 + 629 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 85 * Sy q 9 ^ 2 + 85 * Sy q 3 ^ 2 + 96 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2 + 133 * Sy q 7 ^ 2 + 4 * Sy q 14 ^ 2 + 69 * Sy q 7 ^ 2 + 629 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 11264 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-79243) (-66955) (-61144) 1 (-53934) 1 0) (f7 (-53386) 1 1 0 535808 1 1) (f7 1 1 (-66955) 542464 (-61160) 549120 489216) (f7 0 (-48967) 926208 (-58130) (-24683) 1 1) (f7 (-79243) 655616 (-79243) 45441 (-103267) (-32234) 2) (f7 935424 (-79243) (-30440) (-10951) 628992 (-79243) 944640) (f7 (-79243) 522496 569088 (-14382) (-79243) 1036800 (-54059))
private def V : Fin 49 → ℤ := f49 (f7 0 0 311397 276012 307048 0 0) (f7 0 246520 166634 144358 166730 246413 0) (f7 311641 168007 104331 91787 104331 167309 311963) (f7 278107 145688 91787 79243 91787 145688 280428) (f7 313594 169960 104331 91787 104331 169854 313916) (f7 0 249898 170540 147736 170635 249791 0) (f7 0 0 316245 282822 317224 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-1957) 13234 (-1536) 0 0) (f7 0 16299 10284 6674 3609 2406 0) (f7 18706 (-1260) (-20551) 659 (-544) (-1203) 0) (f7 14308 6674 659 (-2951) (-4154) (-2951) (-1203)) (f7 7698 4683 (-544) (-4154) (-5357) (-4154) (-2406)) (f7 0 3479 (-130) (-2951) (-4154) 1617 0) (f7 0 0 (-1333) (-2536) (-1333) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 21236 15764 12155 0 0) (f7 0 6798 (-853) 9204 (-308) 4936 0) (f7 21236 1270 6798 3189 (-21949) 0 2530) (f7 16838 9204 3189 (-421) (-37361) (-421) 1327) (f7 13228 7213 1986 (-1624) (-21028) (-1624) 124) (f7 0 6009 (-2169) (-421) (-1624) 4148 0) (f7 0 0 1197 (-6) 1197 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 29696 34816 41984 0 0) (f7 0 17408 20480 25600 32768 41984 0) (f7 9216 10240 13312 18432 25600 34816 46080) (f7 4096 5120 8192 13312 20480 29696 40960) (f7 1024 2048 5120 10240 17408 26624 37888) (f7 0 1024 4096 9216 16384 25600 0) (f7 0 0 5120 10240 17408 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 42784 41248 42784 0 0) (f7 0 45856 41248 39712 20036 39712 0) (f7 55072 17002 42784 (-44959) 36640 35104 36640) (f7 55534 52000 (-41109) 39712 (-45459) 0 35104) (f7 55072 17002 48928 (-43006) (-22978) 10858 36640) (f7 0 64288 23953 9836 41248 39712 0) (f7 0 0 61216 53536 44136 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 134527 132991 134527 0 0) (f7 0 137599 79818 131455 129919 131455 0) (f7 144342 98867 134527 129919 20528 93315 128383) (f7 144804 88115 4350 (-20028) 0 81865 126847) (f7 159103 98867 26830 2452 22480 92723 128383) (f7 0 137599 145279 137599 132991 131455 0) (f7 0 0 152959 138680 140671 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 102400 100352 102400 0 0) (f7 0 81920 75776 73728 75776 81920 0) (f7 69632 59392 53248 51200 53248 59392 69632) (f7 51200 40960 34816 32768 34816 40960 51200) (f7 36864 26624 20480 18432 20480 26624 36864) (f7 0 16384 10240 8192 10240 16384 0) (f7 0 0 4096 2048 4096 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 29376 20736 15552 0 0) (f7 0 5251 20116 (-40136) 6912 5184 0) (f7 28756 20116 (-87426) (-110496) (-86448) 0 1728) (f7 3646 11476 (-108146) (-131215) (-620) (-1728) 0) (f7 3375 (-39167) 1108 (-620) (-2348) (-620) 1728) (f7 0 4564 (-620) (-2348) (-620) (-1728) 0) (f7 0 0 1108 (-620) 1108 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 29376 20736 15552 0 0) (f7 0 5251 (-26800) 12096 6912 5184 0) (f7 3375 (-39167) (-87426) 6912 1728 0 1728) (f7 3646 11476 (-108146) (-131215) (-107168) (-50284) 0) (f7 3375 6292 (-85474) (-620) 1108 0 1728) (f7 0 1795 (-30783) (-2348) (-29900) 1728 0) (f7 0 0 1108 (-620) 1108 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-95) (-22433) 8001 0 0) (f7 0 2517 4001 7981 3905 (-191) 0) (f7 (-1468) 2628 4877 8973 4096 3326 (-37648)) (f7 675 4771 (-4096) (-12288) 8973 4877 781) (f7 (-39279) 675 4191 6259 4096 781 (-39601)) (f7 0 (-3421) 95 2163 0 (-3315) 0) (f7 0 0 2163 (-1933) 2163 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-2163) 1933 (-2163) 0 0) (f7 0 3315 0 (-2163) (-95) 3421 0) (f7 (-10607) (-781) (-18337) (-6259) (-18337) (-675) 3421) (f7 (-781) (-4877) (-32673) (-4877) (-781) (-4771) (-675)) (f7 770 (-3326) (-4877) (-32673) (-4877) (-2628) 1468) (f7 0 191 (-3905) (-7981) (-4001) (-2517) 0) (f7 0 0 (-8001) (-3905) 95 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 7838 3230 (-1378) 0 0) (f7 0 (-11279) 3326 7838 3230 (-1378) 0) (f7 (-32881) 1953 3933 (-8867) 3933 2651 (-33203)) (f7 0 4608 (-8867) 20126 (-675) 2512 (-2096)) (f7 (-4608) 0 3933 (-675) 3933 106 (-35156)) (f7 0 (-4608) (-580) 1694 (-675) (-4502) 0) (f7 0 0 (-37485) (-2914) (-5283) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 7934 5564 7838 0 0) (f7 0 7153 3326 956 3230 7259 0) (f7 (-2161) 2545 (-8260) (-12868) (-18083) 2651 7259) (f7 4746 138 (-33443) 7934 (-33443) (-3632) 2651) (f7 4608 0 (-18083) (-33443) (-18083) 698 5306) (f7 0 4028 (-580) (-5188) (-675) 3933 0) (f7 0 0 4028 (-580) (-5188) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 25765 25765 25765 0 0) (f7 0 25765 25765 25765 25765 25765 0) (f7 25765 25765 25765 25765 25765 25765 25765) (f7 25765 25765 25765 25765 25765 25765 25765) (f7 25765 25765 25765 25765 25765 25765 25765) (f7 0 25765 25765 25765 25765 25765 0) (f7 0 0 25765 25765 25765 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1129) (-20000) 0 0) (f7 0 (-4259) 1373 4503 1278 (-4354) 0) (f7 (-5632) 0 7005 (-19012) (-4354) 1278 (-308)) (f7 (-7120) (-1488) 12637 0 (-19012) (-1488) (-5940)) (f7 (-7585) (-1953) 3679 2096 3785 (-1847) (-26868)) (f7 0 (-7585) (-1953) (-3536) (-1847) (-7479) 0) (f7 0 0 (-7585) (-9168) (-30176) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 7479 9168 7585 0 0) (f7 0 7479 (-2492) 3536 1953 7585 0) (f7 7479 1847 (-3785) (-47453) (-30045) (-1373) 7585) (f7 5940 1488 (-47453) (-7005) (-47453) (-11498) 7120) (f7 308 (-1278) 4354 (-1373) (-7005) (-1373) 5632) (f7 0 4354 (-1278) (-4503) (-1373) 4259 0) (f7 0 0 4354 1129 (-3322) 0 0)
private def a0 : Fin 7 → ℤ := f7 959 640 (-3266) 0 (-5218) (-640) (-959)
private def a1 : Fin 7 → ℤ := f7 320 0 (-320) (-640) (-959) (-1279) (-1599)
private def a2 : Fin 7 → ℤ := f7 1919 1599 1279 959 640 320 0
private def a3 : Fin 7 → ℤ := f7 1919 1599 1279 959 640 320 0
private def a4 : Fin 7 → ℤ := f7 (-50399) (-50719) (-51039) (-51358) (-51678) (-51998) (-52318)
private def a5 : Fin 7 → ℤ := f7 51998 51678 51358 51039 50719 50399 50079
private def a6 : Fin 7 → ℤ := f7 1279 959 640 320 0 (-320) (-640)
private def b0 : Fin 7 → ℤ := f7 12800 8192 4608 2048 512 0 512
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 (-25054) (-28329) (-29624) (-25054) (-25054) (-25054) (-25054)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 25054 25054 25054 25054 25054 25054 25054
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 (-2070) 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 1784 1643 755 614 474 333 192
private def a8 : Fin 7 → ℤ := f7 (-9710) 1310 422 281 141 0 (-141)
private def a9 : Fin 7 → ℤ := f7 (-474) (-281) (-1395) (-947) (-755) (-2380) (-1036)
private def a10 : Fin 7 → ℤ := f7 1228 755 563 755 563 371 281
private def a11 : Fin 7 → ℤ := f7 (-1139) (-947) (-1421) (-1613) (-1421) (-1613) (-1421)
private def a12 : Fin 7 → ℤ := f7 474 0 (-192) 0 (-192) 0 (-474)
private def a13 : Fin 7 → ℤ := f7 666 (-1087) (-2544) 192 0 192 (-281)
private def b7 : Fin 7 → ℤ := f7 (-13191) 1627 641 321 0 321 0
private def b8 : Fin 7 → ℤ := f7 1960 (-1635) 653 333 12 333 12
private def b9 : Fin 7 → ℤ := f7 (-28752) (-12) 0 12 0 (-12) (-25)
private def b10 : Fin 7 → ℤ := f7 12 (-8298) (-12) (-1464) 12 0 (-12)
private def b11 : Fin 7 → ℤ := f7 (-25) (-12) 0 (-12) (-25) (-37) (-49)
private def b12 : Fin 7 → ℤ := f7 (-37) (-49) (-37) (-25) (-37) (-49) (-62)
private def b13 : Fin 7 → ℤ := f7 25 12 0 (-12) 0 12 0
private def a14 : Fin 7 → ℤ := f7 9572 (-3534) 8036 4180 6083 0 4547
private def a15 : Fin 7 → ℤ := f7 13028 (-78) 11492 7636 9539 0 8003
private def a16 : Fin 7 → ℤ := f7 (-9686) (-13270) (-13782) (-19555) (-15735) (-14199) (-16496)
private def a17 : Fin 7 → ℤ := f7 (-1024) (-512) 0 (-1009) (-497) (-745) (-993)
private def a18 : Fin 7 → ℤ := f7 527 15 (-497) (-8484) 31 543 (-6113)
private def b14 : Fin 7 → ℤ := f7 48147 48723 49299 47792 48321 48897 49473
private def b15 : Fin 7 → ℤ := f7 (-749) (-173) 403 (-1104) (-576) 0 576
private def b16 : Fin 7 → ℤ := f7 65288 65496 63397 65845 66853 68051 71298
private def b17 : Fin 7 → ℤ := f7 (-53611) (-43847) (-41962) (-39740) (-37517) (-35632) (-45698)
private def b18 : Fin 7 → ℤ := f7 (-22813) (-35061) (-18368) (-21147) (-13923) (-29509) (-7779)
private def a19 : Fin 7 → ℤ := f7 2929 1953 976 0 (-976) (-1953) (-8599)
private def a20 : Fin 7 → ℤ := f7 32998 25824 31045 30069 29093 22446 21469
private def a21 : Fin 7 → ℤ := f7 (-26164) (-27140) (-29960) (-29093) (-32440) (-31045) (-32022)
private def a22 : Fin 7 → ℤ := f7 0 (-976) (-1953) (-2929) (-3905) (-4882) (-5858)
private def a23 : Fin 7 → ℤ := f7 2929 3905 2929 1953 976 0 (-2929)
private def b19 : Fin 7 → ℤ := f7 (-36328) (-35931) (-35535) (-36027) (-35630) (-35233) (-35725)
private def b20 : Fin 7 → ℤ := f7 4054 (-1990) (-2874) 0 1476 4261 4657
private def b21 : Fin 7 → ℤ := f7 (-793) (-397) 0 (-492) (-95) 301 (-191)
private def b22 : Fin 7 → ℤ := f7 (-111) (-603) (-206) 191 (-301) 95 492
private def b23 : Fin 7 → ℤ := f7 (-3841) (-397) 0 (-492) (-95) 301 (-5111)
private def a24 : Fin 7 → ℤ := f7 (-43825) (-43825) (-43825) (-43825) (-43825) (-43825) (-43825)
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 (-33250) (-16572) (-16572) (-16572) (-16572) (-16572) (-16572)
private def a27 : Fin 7 → ℤ := f7 16572 16572 16572 16572 16572 16572 16572
private def a28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-15677)
private def b24 : Fin 7 → ℤ := f7 (-17507) 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 (-15543) 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 68 (-1225) 514 0 11076 (-4603) 48655
private def a30 : Fin 7 → ℤ := f7 3123 3838 5105 4284 2560 0 (-821)
private def a31 : Fin 7 → ℤ := f7 (-446) (-3006) (-4729) (-5551) (-6372) (-5105) (-4390)
private def b29 : Fin 7 → ℤ := f7 2560 1325 3250 4587 7599 29124 45743
private def b30 : Fin 7 → ℤ := f7 (-61160) (-58600) (-56552) (-56600) (-56445) (-58494) (-61054)
private def b31 : Fin 7 → ℤ := f7 58494 55934 51604 54040 53992 56040 58600
private def a32 : Fin 7 → ℤ := f7 43422 43283 42869 42730 42316 42178 42039
private def a33 : Fin 7 → ℤ := f7 (-194) (-333) (-747) (-886) (-2288) (-3312) (-4336)
private def a34 : Fin 7 → ℤ := f7 1243 829 553 414 0 (-138) (-1541)
private def a35 : Fin 7 → ℤ := f7 (-19875) 2979 2565 2426 1024 0 (-1402)
private def a36 : Fin 7 → ℤ := f7 1024 (-378) (-1402) (-1541) (-1955) (-2093) (-2508)
private def b32 : Fin 7 → ℤ := f7 777 165 0 (-612) (-954) (-1566) (-2001)
private def b33 : Fin 7 → ℤ := f7 (-2108) (-2273) (-2885) (-3050) (-3662) (-3828) (-4440)
private def b34 : Fin 7 → ℤ := f7 5382 5217 4605 (-3521) 3828 3216 2874
private def b35 : Fin 7 → ℤ := f7 (-26563) (-1389) (-2001) (-2166) (-2778) (-2944) (-3556)
private def b36 : Fin 7 → ℤ := f7 2508 1204 1554 1389 777 612 0
private def a37 : Fin 7 → ℤ := f7 3396 2900 497 0 18 (-478) (-460)
private def a38 : Fin 7 → ℤ := f7 2881 2900 (-18) 0 (-497) (-478) (-975)
private def a39 : Fin 7 → ℤ := f7 3360 3378 306 478 (-18) 0 (-497)
private def b37 : Fin 7 → ℤ := f7 (-59432) (-58648) (-59433) (-60218) (-60830) (-58542) (-59327)
private def b38 : Fin 7 → ℤ := f7 (-2288) (-1504) (-2289) (-3074) (-3685) (-1398) (-4608)
private def b39 : Fin 7 → ℤ := f7 1398 786 (-2286) (-784) 0 892 107
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a33 (xIdx s) + b33 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a19 (xIdx s) + a26 (xIdx s) + b19 (yIdx s) + b26 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m2 s + a34 (xIdx s) + b34 (yIdx s)
  | 10 => a30 (xIdx s) + b30 (yIdx s)
  | 12 => a37 (xIdx s) + b37 (yIdx s)
  | 13 => m3 s + a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a32 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b32 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a29 (xIdx s) + b29 (yIdx s)
  | 22 => m13 s
  | 24 => a35 (xIdx s) + b35 (yIdx s)
  | 25 => a38 (xIdx s) + b38 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m4 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a31 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b31 (yIdx s)
  | 33 => m9 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a36 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b36 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b39 (yIdx s)
  | 45 => m14 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 8)) && (!(i.val == 7 && s.val == 21))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 64 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 300 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -1146 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 256 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 384 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 168095 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 512 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 432 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -620 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 1152 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 2651 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 0 * ((4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 25765 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 1408 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 79 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 646 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-6), fun _ => 0), (26, a8, 0, fun s => 83 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 48 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 2 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 80 * s ^ 2), (7, a16, 0, fun s => 256 * s ^ 2), (3, a17, 10, fun _ => 0), (27, a18, 0, fun s => 128 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -1 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 0, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun s => 244 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 2 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun _ => 0), (6, a26, (-6), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -43825 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, 4, fun s => 640 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 640 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -2491 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, (-8), fun _ => 0), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 256 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 42040 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 768 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 2900 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 128 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-6), fun _ => 0), (26, b8, 0, fun s => 83 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 3 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 322 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 80 * s ^ 2), (7, b16, 2, fun s => 256 * s ^ 2), (3, b17, 12, fun _ => 0), (27, b18, 0, fun s => 128 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 48578 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-2), fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 123 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -31178 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun _ => 0), (6, b26, 4, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, 6, fun s => 331 * s ^ 2), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 640 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 3 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 0, fun _ => 0), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 256 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 768 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -60829 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 7085977 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 7409873 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_8 : q 7 ≠ 8) (hne_7_21 : q 7 ≠ 21) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 8)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 8) = false := beq_false_of_ne (fun e => hne_7_8 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 64 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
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
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 64 * (∑ i : Fin 49, W i * R (q i)) ≤ 14495850 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 64 * W i * R (q i)) = 64 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 300 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -1146 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_7, Yf_35, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 384 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 168095 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m5 (q 14) - 512 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 432 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -620 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 2651 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m12 (q 21) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 25765 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_41, Yf_41]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (79 * Sx q 3 ^ 2) ≤ 646 := by
    convert chainVal_zero_le_dpList xq sx0 646 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (83 * Sx q 9 ^ 2 + 48 * Sx q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx1 2 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (80 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2) ≤ -1 := by
    convert chainVal_zero_le_dpList xq sx2 (-1) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_43, Xf_47, Xf_48, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (244 * Sx q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx3 2 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (0) ≤ -43825 := by
    convert chainVal_zero_le_dpList xq sx4 (-43825) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (640 * Sx q 22 ^ 2 + 640 * Sx q 11 ^ 2) ≤ -2491 := by
    convert chainVal_zero_le_dpList xq sx5 (-2491) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_41]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (256 * Sx q 5 ^ 2) ≤ 42040 := by
    convert chainVal_zero_le_dpList xq sx6 42040 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (768 * Sx q 13 ^ 2) ≤ 2900 := by
    convert chainVal_zero_le_dpList xq sx7 2900 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (128 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (83 * Sy q 9 ^ 2 + 3 * Sy q 3 ^ 2) ≤ 322 := by
    convert chainVal_zero_le_dpList yq sy1 322 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (80 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2) ≤ 48578 := by
    convert chainVal_zero_le_dpList yq sy2 48578 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_43, Yf_47, Yf_48, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (123 * Sy q 7 ^ 2) ≤ -31178 := by
    convert chainVal_zero_le_dpList yq sy3 (-31178) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (331 * Sy q 22 ^ 2 + 640 * Sy q 11 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy5 3 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_41]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (256 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (768 * Sy q 13 ^ 2) ≤ -60829 := by
    convert chainVal_zero_le_dpList yq sy7 (-60829) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) + (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) + (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a34 (xq 9) + b34 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + 0 + (a37 (xq 12) + b37 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a32 (xq 14) + b3 (yq 14) + b11 (yq 14) + b32 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a29 (xq 21) + b29 (yq 21)) + (m13 (q 22)) + 0 + (a35 (xq 24) + b35 (yq 24)) + (a38 (xq 25) + b38 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a31 (xq 32) + b5 (yq 32) + b12 (yq 32) + b31 (yq 32)) + (m9 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a36 (xq 34) + b22 (yq 34) + b27 (yq 34) + b36 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a39 (xq 38) + b6 (yq 38) + b13 (yq 38) + b39 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (300 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 384 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 512 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 432 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 79 * Sx q 3 ^ 2 + 83 * Sx q 9 ^ 2 + 48 * Sx q 3 ^ 2 + 80 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2 + 244 * Sx q 7 ^ 2 + 640 * Sx q 22 ^ 2 + 640 * Sx q 11 ^ 2 + 256 * Sx q 5 ^ 2 + 768 * Sx q 13 ^ 2 + 128 * Sy q 6 ^ 2 + 83 * Sy q 9 ^ 2 + 3 * Sy q 3 ^ 2 + 80 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2 + 123 * Sy q 7 ^ 2 + 331 * Sy q 22 ^ 2 + 640 * Sy q 11 ^ 2 + 256 * Sy q 5 ^ 2 + 768 * Sy q 13 ^ 2) + 5632 ≤ 64 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase g 20 = (0, 5), g 43 = (5, 6), g 7 = (1, 1). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (6, 1) → g 17 = (5, 0) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 43 = (5, 6) → g 7 = (1, 1) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 20 = (0, 5), g 43 = (5, 6), g 7 = (3, 0). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (6, 1) → g 17 = (5, 0) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 43 = (5, 6) → g 7 = (3, 0) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20
  by_cases h20_5 : g 20 = (0, 5)
  · by_cases h43_41 : g 43 = (5, 6)
    · by_cases h7_8 : g 7 = (1, 1)
      · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20_5 h43_41 h7_8
      · by_cases h7_21 : g 7 = (3, 0)
        · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20_5 h43_41 h7_21
        · let q := toPerm g hinj
          have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
          dsimp only; rw [obj_eq_grid g q hq]
          have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
          have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
          have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
          have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
          have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
          have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
          have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
          have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
          have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
          have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
          have hq20_5 : q 20 = 5 := Fin.ext (by simp [hq, h20_5])
          have hq43_41 : q 43 = 41 := Fin.ext (by simp [hq, h43_41])
          have hne_7_8 : q 7 ≠ 8 := fun e => h7_8 (by
            have hv : 7 * (g 7).1.val + (g 7).2.val = 8 := congrArg Fin.val e
            have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
          have hne_7_21 : q 7 ≠ 21 := fun e => h7_21 (by
            have hv : 7 * (g 7).1.val + (g 7).2.val = 21 := congrArg Fin.val e
            have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
          exact L2.bound q hq11 hq17 hq19 hq20_5 hq23 hq29 hq35 hq39 hq41 hq43_41 hq44 hq47 hne_7_8 hne_7_21
    · let q := toPerm g hinj
      have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
      dsimp only; rw [obj_eq_grid g q hq]
      have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
      have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
      have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
      have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
      have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
      have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
      have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
      have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
      have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
      have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
      have hq20_5 : q 20 = 5 := Fin.ext (by simp [hq, h20_5])
      have hne_43_41 : q 43 ≠ 41 := fun e => h43_41 (by
        have hv : 7 * (g 43).1.val + (g 43).2.val = 41 := congrArg Fin.val e
        have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
      exact L1.bound q hq11 hq17 hq19 hq20_5 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hne_43_41
  · let q := toPerm g hinj
    have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
    dsimp only; rw [obj_eq_grid g q hq]
    have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
    have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
    have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
    have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
    have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
    have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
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

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
