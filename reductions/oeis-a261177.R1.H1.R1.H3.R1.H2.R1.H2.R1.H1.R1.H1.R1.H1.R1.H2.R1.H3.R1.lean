import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1: pins g 20 = (1, 6), eliminates g 43 = (4, 0), splits g 43 = (0, 1) vs else. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-3288) (-2904) 0 1359 (-3501) 0 1) (f7 (-2615) 1 (-1) (-2701) 16744 (-4367) 0) (f7 0 1 (-2951) 16952 (-2711) 17160 0) (f7 0 (-2573) 28944 (-2653) 0 1 1) (f7 (-3288) 20488 (-3288) 569 0 (-1805) 1) (f7 29232 (-3288) (-1991) (-1202) 19656 (-3288) 29520) (f7 (-3288) 1 17784 (-1160) (-3288) 32400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 13909 10493 9546 10541 0 0) (f7 0 8632 6053 5373 6053 8669 13909) (f7 10600 6064 4072 3680 4072 6064 10605) (f7 9589 5368 3680 3288 3680 5368 9589) (f7 10616 6133 4072 3680 4072 6133 10637) (f7 0 8712 6144 5416 6144 8712 0) (f7 0 0 10696 9642 10738 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 416 272 160 80 0 0) (f7 0 400 256 144 64 16 0) (f7 592 416 272 160 80 32 16) (f7 640 464 320 208 128 80 64) (f7 720 544 400 288 208 160 144) (f7 0 656 512 400 320 272 0) (f7 0 0 656 544 464 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-880) (-19) (-25) (-19) 0 0) (f7 0 (-6) (-12) (-19) (-25) (-19) 0) (f7 (-6) (-41) (-6) (-12) (-19) (-12) 6) (f7 0 (-6) (-12) (-19) (-12) (-172) 12) (f7 (-6) (-12) (-19) (-12) (-6) 12 31) (f7 0 (-6) (-12) (-6) 0 19 0) (f7 0 0 6 12 19 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 6 0 (-6) 0 0) (f7 0 6 0 (-6) (-12) (-6) 12) (f7 6 0 6 0 (-6) 0 19) (f7 12 6 (-1081) (-1612) 0 6 25) (f7 (-65) 12 6 0 6 25 44) (f7 0 19 2 19 25 44 0) (f7 0 0 31 37 56 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 1310 1342 1438 1598 0 0) (f7 0 958 990 1086 1246 1470 1758) (f7 702 670 702 798 958 1182 1470) (f7 478 446 478 574 734 958 1246) (f7 318 286 318 414 574 798 1086) (f7 0 190 222 318 478 702 0) (f7 0 0 190 286 446 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 176 32 (-16) 32 0 0) (f7 0 32 (-112) (-160) (-112) 32 (-16)) (f7 224 (-549) (-1979) (-208) (-160) (-48) 0) (f7 272 32 (-2651) (-160) (-2603) (-880) (-48)) (f7 416 176 32 (-2549) 0 (-549) 0) (f7 0 416 (-795) 224 144 96 0) (f7 0 0 608 528 (-5) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 496 352 304 352 0 0) (f7 0 (-411) (-1584) 256 272 352 464) (f7 704 464 (-3051) 272 (-3088) 272 320) (f7 752 512 368 320 272 224 0) (f7 896 (-1328) 512 464 320 272 320) (f7 0 (-125) 752 608 464 416 0) (f7 0 0 1088 848 517 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 1248 884 624 468 0 0) (f7 0 929 624 (-1673) 208 156 208) (f7 825 565 (-2727) 208 52 (-1008) 52) (f7 (-21) 305 (-3403) (-4116) 0 (-52) 0) (f7 52 149 (-2695) (-59) (-7) (-1045) 52) (f7 0 (-217) (-1195) (-111) (-59) 97 0) (f7 0 0 (-7) (-59) (-7) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 1196 525 676 520 0 0) (f7 0 (-229) 572 (-1621) 260 (-101) 260) (f7 445 (-1121) (-2675) (-3388) (-2632) (-956) 104) (f7 388 (-1493) 156 (-4064) (-3308) (-1328) 52) (f7 461 201 45 (-52) (-104) (-52) 104) (f7 0 (-165) (-1143) (-59) (-52) 0 0) (f7 0 0 45 (-7) 45 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 315 (-1061) 139 0 0 0) (f7 0 (-496) 139 251 139 (-533) (-2533)) (f7 0 128 176 (-80) 176 128 256) (f7 59 187 48 176 0 187 128) (f7 187 59 176 48 176 59 0) (f7 0 144 48 176 48 (-576) 0) (f7 0 0 176 48 (-1307) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 208 80 (-48) (-336) 0 0) (f7 0 69 (-48) (-176) (-48) (-144) (-59)) (f7 0 (-59) (-587) (-48) (-587) (-59) (-187)) (f7 (-128) (-203) (-1035) 80 (-1035) (-187) (-59)) (f7 (-411) (-128) (-587) (-1035) (-587) (-128) 0) (f7 0 (-11) (-139) (-251) (-139) (-187) 0) (f7 0 0 (-11) (-139) (-533) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 59 (-981) (-85) 59 0 0) (f7 0 (-480) 59 59 59 (-85) (-2357)) (f7 (-96) 48 192 347 192 48 (-1093)) (f7 (-21) 123 267 0 267 123 (-21)) (f7 0 (-21) 0 0 112 (-21) (-165)) (f7 0 (-32) (-32) 112 (-32) (-165) 0) (f7 0 0 (-1184) (-32) (-1227) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-581) 443 299 171 0 0) (f7 0 432 299 155 299 299 411) (f7 432 288 (-336) (-816) (-336) 288 107) (f7 288 144 0 64 0 144 288) (f7 363 219 (-336) (-816) (-336) 219 363) (f7 0 352 208 64 208 352 0) (f7 0 0 208 352 (-27) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 384 0 0) (f7 0 0 0 0 0 192 0) (f7 0 0 0 0 0 0 384) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-272) (-60) (-120) (-60) 0 0) (f7 0 (-60) (-120) (-60) 0 (-60) (-13)) (f7 (-180) (-120) (-2127) 0 (-60) (-840) (-73)) (f7 (-120) (-60) (-2739) (-3361) 0 (-60) (-13)) (f7 (-124) (-120) (-60) (-120) (-60) 0 47) (f7 0 (-124) (-120) (-60) (-120) (-65) 0) (f7 0 0 (-60) 0 (-65) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 5 (-60) (-120) (-60) 0 0) (f7 0 (-60) 0 (-60) 0 4 64) (f7 (-167) (-120) (-3737) 0 (-60) 0 4) (f7 (-107) (-60) (-120) (-60) (-4259) (-1679) 0) (f7 (-47) 0 (-60) (-4203) (-3564) 0 60) (f7 0 (-60) (-120) (-60) 0 (-60) 0) (f7 0 0 (-60) 0 (-60) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 240 (-480) 0 176 0 0) (f7 0 (-107) 240 176 240 64 240) (f7 64 240 (-11) (-363) 0 229 (-592)) (f7 5 181 0 0 (-363) 181 5) (f7 21 197 (-11) 0 (-11) 160 80) (f7 0 21 197 133 149 (-16) 0) (f7 0 0 21 (-43) (-27) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 192 27 43 (-21) 0 0) (f7 0 16 (-149) (-469) (-197) (-21) 155) (f7 (-80) (-160) 11 (-1584) (-1040) (-197) (-21)) (f7 (-5) (-181) (-5) 176 (-1584) (-181) (-5)) (f7 (-96) (-229) (-64) (-1584) (-64) (-240) (-64)) (f7 0 (-64) (-240) (-176) (-304) (-64) 0) (f7 0 0 (-176) 0 (-64) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-941) (-941) (-941) (-941) (-1101) (-941) (-941)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 (-4) 0 (-25) 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 (-144) (-53) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 1671 1671 1671 1671 1671 1671 1671
private def b5 : Fin 7 → ℤ := f7 (-1671) (-1671) (-1728) (-1671) (-1671) (-1671) (-1671)
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 (-1552) (-1588) (-1650) (-1686) (-1747) (-1668) (-1555)
private def a9 : Fin 7 → ℤ := f7 116 92 31 (-5) (-42) 0 125
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 21 21 21 0 21 21 21
private def a13 : Fin 7 → ℤ := f7 664 664 664 664 664 664 664
private def a14 : Fin 7 → ℤ := f7 (-685) (-685) (-685) (-685) (-685) (-685) (-685)
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 89 67 44 22 0 42 76
private def b9 : Fin 7 → ℤ := f7 67 44 22 0 (-22) 20 54
private def b10 : Fin 7 → ℤ := f7 (-2776) (-2776) (-2776) (-2776) (-2776) (-2776) (-3757)
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 32 20 0 (-92) (-32) (-124) (-64)
private def a17 : Fin 7 → ℤ := f7 (-217) 144 124 32 92 0 60
private def a18 : Fin 7 → ℤ := f7 1792 1696 1664 1664 1632 1648 1696
private def a19 : Fin 7 → ℤ := f7 (-3548) (-3692) (-3641) (-3689) (-3719) (-3783) (-3847)
private def a20 : Fin 7 → ℤ := f7 215 151 87 39 0 (-39) (-87)
private def a21 : Fin 7 → ℤ := f7 1936 1872 1795 1549 1731 1683 1637
private def b16 : Fin 7 → ℤ := f7 964 910 975 920 932 744 943
private def b17 : Fin 7 → ℤ := f7 (-137) 165 231 176 188 0 199
private def b18 : Fin 7 → ℤ := f7 75 32 11 (-11) (-32) 0 75
private def b19 : Fin 7 → ℤ := f7 27 107 160 112 171 107 181
private def b20 : Fin 7 → ℤ := f7 (-638) (-585) (-601) (-574) (-563) (-510) (-457)
private def b21 : Fin 7 → ℤ := f7 326 414 414 201 414 (-37) 542
private def a22 : Fin 7 → ℤ := f7 288 0 224 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-667) (-80) (-96) (-128) (-165) (-176) (-208)
private def a24 : Fin 7 → ℤ := f7 80 43 0 0 (-32) (-64) (-80)
private def a25 : Fin 7 → ℤ := f7 0 (-32) (-288) (-160) (-233) (-208) (-240)
private def a26 : Fin 7 → ℤ := f7 (-48) (-80) (-112) (-128) (-160) (-192) (-208)
private def a27 : Fin 7 → ℤ := f7 64 96 80 48 16 0 (-96)
private def b22 : Fin 7 → ℤ := f7 (-4603) (-4603) (-4603) (-4603) (-4603) (-4603) (-4603)
private def b23 : Fin 7 → ℤ := f7 (-2328) (-2328) (-2328) (-2328) (-2328) (-2328) (-2328)
private def b24 : Fin 7 → ℤ := f7 35 (-194) 35 (-34) (-13) 35 35
private def b25 : Fin 7 → ℤ := f7 2293 2293 2293 1813 2293 1677 2293
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-99)
private def a30 : Fin 7 → ℤ := f7 0 (-5) 0 0 0 0 0
private def a31 : Fin 7 → ℤ := f7 2815 2815 2815 2815 2815 2815 2815
private def a32 : Fin 7 → ℤ := f7 (-312) (-312) (-312) (-312) (-312) (-312) (-312)
private def a33 : Fin 7 → ℤ := f7 (-2504) (-2504) (-2504) (-2504) (-2504) (-2504) (-2504)
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 (-267) 0
private def b29 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b30 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b31 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b32 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b33 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a34 : Fin 7 → ℤ := f7 207 147 183 123 111 51 4
private def a35 : Fin 7 → ℤ := f7 (-31) (-91) (-138) (-198) (-210) (-270) (-234)
private def a36 : Fin 7 → ℤ := f7 (-464) 149 149 133 107 107 (-560)
private def a37 : Fin 7 → ℤ := f7 0 (-85) (-155) (-107) (-187) (-165) (-149)
private def b34 : Fin 7 → ℤ := f7 37 (-12) 0 (-49) (-37) (-87) (-75)
private def b35 : Fin 7 → ℤ := f7 144 95 107 57 69 20 32
private def b36 : Fin 7 → ℤ := f7 16 48 59 27 59 48 (-21)
private def b37 : Fin 7 → ℤ := f7 (-64) (-117) (-128) (-96) (-176) (-117) (-85)
private def a38 : Fin 7 → ℤ := f7 1075 712 595 499 579 632 1096
private def a39 : Fin 7 → ℤ := f7 832 848 837 853 821 837 (-21)
private def a40 : Fin 7 → ℤ := f7 (-928) (-1589) (-923) (-907) (-917) (-901) (-885)
private def a41 : Fin 7 → ℤ := f7 (-16) 0 (-11) 5 (-27) (-11) (-21)
private def a42 : Fin 7 → ℤ := f7 27 (-112) (-16) (-5) 16 5 21
private def b38 : Fin 7 → ℤ := f7 64 (-341) 576 1024 1600 2304 3136
private def b39 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b40 : Fin 7 → ℤ := f7 0 0 0 0 0 (-512) 0
private def b41 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b42 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a43 : Fin 7 → ℤ := f7 1714 1720 1672 1688 1656 1650 1618
private def a44 : Fin 7 → ℤ := f7 (-1704) (-1688) (-1736) (-1730) (-1762) (-1768) (-1800)
private def a45 : Fin 7 → ℤ := f7 112 80 (-16) 37 (-53) 0 16
private def b43 : Fin 7 → ℤ := f7 0 32 0 21 0 32 11
private def b44 : Fin 7 → ℤ := f7 0 32 0 21 0 32 11
private def b45 : Fin 7 → ℤ := f7 0 (-21) (-11) (-32) 0 (-21) 0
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
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (!(i.val == 20 && s.val == 13))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 1 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 10 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 158 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 256 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 13 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -7 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 267 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 24 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 15 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -120 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 6, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (20, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (32, a6, 0, fun _ => 0), (38, a7, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -941 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a8, 4, fun _ => 0), (26, a9, 0, fun s => 10 * s ^ 2), (2, a10, 6, fun _ => 0), (5, a11, 0, fun _ => 0), (14, a12, 0, fun _ => 0), (20, a13, 0, fun _ => 0), (32, a14, 0, fun _ => 0), (38, a15, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -1587 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a16, (-6), fun _ => 0), (31, a17, 0, fun s => 3 * s ^ 2), (7, a18, 2, fun s => 8 * s ^ 2), (3, a19, 4, fun _ => 0), (27, a20, 0, fun _ => 0), (43, a21, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 17 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a22, 6, fun _ => 0), (6, a23, 0, fun _ => 0), (13, a24, 0, fun _ => 0), (27, a25, 0, fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun s => 8 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a28, 6, fun _ => 0), (27, a29, 0, fun _ => 0), (6, a30, 0, fun _ => 0), (20, a31, 0, fun _ => 0), (34, a32, 0, fun _ => 0), (48, a33, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a34, 0, fun _ => 0), (43, a35, 0, fun s => 5 * s ^ 2), (10, a36, 0, fun _ => 0), (32, a37, 0, fun s => 20 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a38, 0, fun s => 16 * s ^ 2), (4, a39, 0, fun _ => 0), (9, a40, 0, fun _ => 0), (24, a41, 0, fun _ => 0), (34, a42, 0, fun s => 8 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 500 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a43, 0, fun _ => 0), (25, a44, 0, fun _ => 0), (38, a45, 0, fun s => 24 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 4, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (20, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (32, b6, 0, fun _ => 0), (38, b7, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b8, 4, fun _ => 0), (26, b9, 0, fun s => 10 * s ^ 2), (2, b10, (-6), fun _ => 0), (5, b11, 0, fun _ => 0), (14, b12, 0, fun _ => 0), (20, b13, 0, fun _ => 0), (32, b14, 0, fun _ => 0), (38, b15, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -2707 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b16, (-6), fun _ => 0), (31, b17, 0, fun s => 3 * s ^ 2), (7, b18, 0, fun s => 8 * s ^ 2), (3, b19, 8, fun _ => 0), (27, b20, 0, fun _ => 0), (43, b21, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1119 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b22, (-6), fun _ => 0), (6, b23, 0, fun _ => 0), (13, b24, 0, fun _ => 0), (27, b25, 0, fun _ => 0), (34, b26, 0, fun _ => 0), (48, b27, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -4603 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b28, (-6), fun _ => 0), (27, b29, 0, fun _ => 0), (6, b30, 0, fun _ => 0), (20, b31, 0, fun _ => 0), (34, b32, 0, fun _ => 0), (48, b33, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b34, 0, fun _ => 0), (43, b35, 0, fun s => 5 * s ^ 2), (10, b36, 0, fun _ => 0), (32, b37, 0, fun s => 20 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b38, 8, fun s => 16 * s ^ 2), (4, b39, 0, fun _ => 0), (9, b40, 0, fun _ => 0), (24, b41, 0, fun _ => 0), (34, b42, 0, fun s => 8 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b43, 0, fun _ => 0), (25, b44, 0, fun _ => 0), (38, b45, 0, fun s => 24 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 32 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 174664 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 290444 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hne_20_13 : q 20 ≠ 13) : obj q ≤ 228768 := by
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
    have hc2 : (!(i.val == 20 && (q i).val == 13)) = true := by
      by_cases hi : i = 20
      · subst hi; have : ((q 20).val == 13) = false := beq_false_of_ne (fun e => hne_20_13 (Fin.ext e)); simp [this]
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 465108 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 10 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 158 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 256 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -7 := by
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
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 267 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 15 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -120 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) - (0) ≤ -941 := by
    convert chainVal_zero_le_dpList xq sx0 (-941) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) - (10 * Sx q 9 ^ 2) ≤ -1587 := by
    convert chainVal_zero_le_dpList xq sx1 (-1587) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) - (3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx2 17 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_43, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) - (8 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) - (0) ≤ -1 := by
    convert chainVal_zero_le_dpList xq sx4 (-1) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) - (5 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) - (16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 500 := by
    convert chainVal_zero_le_dpList xq sx6 500 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) - (10 * Sy q 9 ^ 2) ≤ -2707 := by
    convert chainVal_zero_le_dpList yq sy1 (-2707) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_35, Yf_6, Yf_47]; ring
  have hcy_2 : (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) - (3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 1119 := by
    convert chainVal_zero_le_dpList yq sy2 1119 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_43, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) - (0) ≤ -4603 := by
    convert chainVal_zero_le_dpList yq sy3 (-4603) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) - (5 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 32 := by
    convert chainVal_zero_le_dpList yq sy7 32 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_7, Yf_41, Yf_7]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) + (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) + (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) + (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) + (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) + (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) + (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) + (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) + (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) + (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) + (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) + (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) + (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) + (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a10 (xq 2) + b1 (yq 2) + b10 (yq 2)) + (a19 (xq 3) + b19 (yq 3)) + (a39 (xq 4) + b39 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a11 (xq 5) + b0 (yq 5) + b11 (yq 5)) + (a23 (xq 6) + a30 (xq 6) + b23 (yq 6) + b30 (yq 6)) + (a18 (xq 7) + b18 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a8 (xq 8) + b2 (yq 8) + b8 (yq 8)) + (m3 (q 9) + a40 (xq 9) + b40 (yq 9)) + (a36 (xq 10) + b36 (yq 10)) + 0 + (a43 (xq 12) + b43 (yq 12)) + (m4 (q 13) + a24 (xq 13) + a28 (xq 13) + b24 (yq 13) + b28 (yq 13)) + (a3 (xq 14) + a12 (xq 14) + a38 (xq 14) + b3 (yq 14) + b12 (yq 14) + b38 (yq 14)) + (m6 (q 15) + a16 (xq 15) + b16 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + (m12 (q 20) + a4 (xq 20) + a13 (xq 20) + a22 (xq 20) + a31 (xq 20) + b4 (yq 20) + b13 (yq 20) + b22 (yq 20) + b31 (yq 20)) + (m13 (q 21) + a34 (xq 21) + b34 (yq 21)) + (m15 (q 22)) + 0 + (a41 (xq 24) + b41 (yq 24)) + (a44 (xq 25) + b44 (yq 25)) + (m2 (q 26) + a5 (xq 26) + a9 (xq 26) + b5 (yq 26) + b9 (yq 26)) + (m5 (q 27) + a20 (xq 27) + a25 (xq 27) + a29 (xq 27) + b20 (yq 27) + b25 (yq 27) + b29 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a17 (xq 31) + b17 (yq 31)) + (a6 (xq 32) + a14 (xq 32) + a37 (xq 32) + b6 (yq 32) + b14 (yq 32) + b37 (yq 32)) + (m9 (q 33)) + (a26 (xq 34) + a32 (xq 34) + a42 (xq 34) + b26 (yq 34) + b32 (yq 34) + b42 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a7 (xq 38) + a15 (xq 38) + a45 (xq 38) + b7 (yq 38) + b15 (yq 38) + b45 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a21 (xq 43) + a35 (xq 43) + b21 (yq 43) + b35 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a27 (xq 48) + a33 (xq 48) + b27 (yq 48) + b33 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 15 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 10 * Sx q 9 ^ 2 + 3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 8 * Sx q 7 ^ 2 + 5 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 10 * Sy q 9 ^ 2 + 3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 5 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 80 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-129544) (-104968) 1 (-111971) (-82425) 0 1) (f7 20657 0 0 (-86765) 1071616 (-86566) 1) (f7 1 0 (-104020) 1084928 (-93780) 1098240 978432) (f7 1 (-68272) 1852416 3747 (-28412) 1 1) (f7 (-129544) 1311232 (-129544) 1 29176 (-37109) 1) (f7 1870848 (-129544) (-26869) 7268 1257984 (-129544) 1889280) (f7 (-129544) 803840 1138176 (-7731) (-129544) 2073600 (-81966))
private def V : Fin 49 → ℤ := f49 (f7 0 799966 590895 530929 594119 0 0) (f7 0 468886 306353 262573 308492 475305 0) (f7 591506 305909 179720 154632 179720 309486 606771) (f7 528392 260586 154632 129544 154632 264162 539641) (f7 0 307804 179720 154632 179720 311381 607737) (f7 0 471774 308798 263276 311381 474357 0) (f7 0 0 597467 533329 599979 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-5789) 2728 (-111) 0 0 0) (f7 0 5984 3145 0 (-2839) 0 0) (f7 (-1123) 3145 306 (-78004) (-5678) (-2839) 5678) (f7 1716 306 (-78095) (-5372) (-2839) 0 8517) (f7 0 (-1242) 306 (-74313) 306 (-2648) 711) (f7 0 1597 3145 5984 8822 17339 0) (f7 0 0 11661 14500 (-9696) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-4268) (-1429) 118 0 0 0) (f7 0 4249 1410 (-1429) (-4008) 0 0) (f7 4555 1410 (-1429) (-73556) (-1429) 2839 11356) (f7 1716 (-1429) (-4268) (-7107) (-4268) (-15719) 14195) (f7 0 (-1013) (-3851) (-4268) (-45033) 7088 21282) (f7 0 1826 (-1013) 1826 7088 15605 0) (f7 0 0 7504 10343 18860 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 114397 116445 122589 132829 0 0) (f7 0 91869 93917 100061 110301 124637 0) (f7 75485 73437 75485 81629 91869 106205 124637) (f7 61149 59101 61149 67293 77533 91869 110301) (f7 0 48861 50909 57053 67293 81629 100061) (f7 0 42717 44765 50909 61149 75485 0) (f7 0 0 42717 48861 59101 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 191812 182596 179524 182596 0 0) (f7 0 188740 179524 113728 173380 170308 0) (f7 207172 191812 37949 0 170308 114459 158020) (f7 200083 201028 185668 176452 167236 89580 154948) (f7 0 210244 38915 179524 170308 113530 158020) (f7 0 225604 204100 188740 179524 176452 0) (f7 0 0 194172 204100 194884 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 104326 75807 85894 82822 0 0) (f7 0 41798 (-33260) (-39358) 79750 76678 0) (f7 119686 104326 (-149125) 79750 (-138885) 0 70534) (f7 128902 (-62602) (-194239) (-219029) (-183999) 64390 67462) (f7 0 (-38652) (-148159) (-172949) (-137919) (-929) 70534) (f7 0 125830 (-36653) 88966 79750 76678 0) (f7 0 0 72747 104326 80474 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 187234 197180 177902 166335 0 0) (f7 0 203391 61971 158623 147056 143201 0) (f7 143217 184113 164835 (-79310) 135489 131634 135489) (f7 184113 62675 153268 141701 131634 47759 131634) (f7 0 153268 (-35439) 137845 133989 72492 135489) (f7 0 149412 61458 133989 137845 135489 0) (f7 0 0 141701 137845 141701 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 234207 207217 187939 176372 0 0) (f7 0 213429 72009 47795 157094 142647 0) (f7 213429 98374 (-26368) 157094 145527 141671 145527) (f7 194150 174872 (-72265) (-115171) (-69753) 137815 141671) (f7 0 163305 (-25402) 147882 144027 141671 145527) (f7 0 159449 147882 144027 147882 145527 0) (f7 0 0 151738 147882 151738 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 15360 7168 (-53661) 7336 0 0) (f7 0 (-33089) 5472 7336 2889 (-39508) 0) (f7 (-2720) 5472 13664 15528 7244 1895 10087) (f7 (-51124) 11768 (-9140) 24576 (-9140) 8192 (-62372)) (f7 0 3576 10775 (-9140) 8192 0 (-8192)) (f7 0 (-4616) 2583 6633 0 (-8192) 0) (f7 0 0 (-78726) 9980 (-81238) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-63977) (-1788) (-9980) (-1788) 0 0) (f7 0 8192 0 (-6633) (-2583) 4616 0) (f7 8192 0 (-8192) (-63763) (-10775) (-3576) 0) (f7 (-7443) (-8192) (-63763) (-92435) (-63763) (-11768) (-18692)) (f7 0 (-1895) (-35091) (-63763) (-35091) (-5472) 2720) (f7 0 5303 (-2889) (-7336) (-5472) (-7168) 0) (f7 0 0 (-7336) 856 (-7168) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 5028 (-61914) 2889 (-6327) 0 0) (f7 0 (-3744) 5028 5288 2889 (-33364) 0) (f7 (-62525) 5472 14244 10316 1100 1895 8467) (f7 3576 12792 0 0 0 3699 (-749)) (f7 0 3576 9216 18432 9216 0 (-9216)) (f7 0 1972 2583 9659 443 (-8773) 0) (f7 0 0 (-6633) 443 (-8773) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 17989 8773 (-443) 6633 0 0) (f7 0 8773 (-443) (-12471) (-2583) (-1972) 0) (f7 9216 0 (-9216) (-18432) (-9216) (-3576) 5640) (f7 749 (-3699) 0 (-9216) (-5028) (-14061) (-3576)) (f7 0 (-1895) (-1100) (-10316) (-14244) (-5472) 3744) (f7 0 6327 (-2889) (-5288) (-5028) 3744 0) (f7 0 0 6327 (-2889) 4188 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 69786 48128 31283 19251 0 0) (f7 0 62566 40909 24064 12032 4813 0) (f7 86630 60160 38502 21658 9626 2406 0) (f7 89037 62566 40909 24064 12032 4813 2406) (f7 0 69786 48128 31283 19251 12032 9626) (f7 0 81818 60160 43315 31283 24064 0) (f7 0 0 77005 60160 48128 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-112686) (-11264) (-15100) (-7520) 0 0) (f7 0 (-10821) 0 (-3836) (-2140) (-13404) 0) (f7 (-47073) 443 (-3836) (-38744) (-16216) (-2140) (-62339)) (f7 (-31576) (-1849) 7428 (-61272) (-38744) (-5426) (-16690)) (f7 0 1391 12655 (-38744) 6236 (-5028) (-63305)) (f7 0 (-9873) 397 (-2889) (-5028) (-16292) 0) (f7 0 0 (-10867) (-14153) (-14091) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 27141 15877 15938 12652 0 0) (f7 0 18077 899 0 394 11658 0) (f7 18077 6813 (-4451) (-86997) (-52181) 394 0) (f7 18475 7211 0 (-121813) (-5643) 3634 7226) (f7 0 3925 15189 16885 5621 1342 12606) (f7 0 15189 3925 5621 1785 12606 0) (f7 0 0 9305 16885 13049 0 0)
private def a0 : Fin 7 → ℤ := f7 1024 0 (-4811) 1070 9216 16384 25600
private def a1 : Fin 7 → ℤ := f7 (-76695) (-76695) (-76695) (-76695) (-76695) (-76695) (-76695)
private def a2 : Fin 7 → ℤ := f7 3454 3454 3454 3454 0 3454 3454
private def a3 : Fin 7 → ℤ := f7 115963 115963 115963 115963 115963 115963 115963
private def a4 : Fin 7 → ℤ := f7 (-42723) (-42723) (-47170) (-42723) (-42723) (-42723) (-42723)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 36542 24720 36175 24476 22772 19142 17560
private def b1 : Fin 7 → ℤ := f7 (-14771) (-15329) (-15887) (-16444) (-17002) (-17560) (-18118)
private def b2 : Fin 7 → ℤ := f7 2231 1674 1116 558 (-1169) (-558) (-16346)
private def b3 : Fin 7 → ℤ := f7 0 (-33983) (-59484) (-1674) (-2231) (-2789) (-3347)
private def b4 : Fin 7 → ℤ := f7 558 0 (-558) (-1116) (-1674) (-2231) (-2789)
private def b5 : Fin 7 → ℤ := f7 558 0 (-558) (-1116) (-1674) (-2231) (-2789)
private def b6 : Fin 7 → ℤ := f7 1116 558 0 (-558) (-1116) (-1674) (-2231)
private def a7 : Fin 7 → ℤ := f7 (-23545) (-23778) (-24011) (-24244) (-24248) (-24015) (-24248)
private def a8 : Fin 7 → ℤ := f7 24248 24244 24011 23778 23545 23778 23774
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 (-703) (-937)
private def a10 : Fin 7 → ℤ := f7 703 703 0 (-703) (-937) (-1406) (-1875)
private def a11 : Fin 7 → ℤ := f7 703 0 703 0 (-49351) (-703) (-1406)
private def a12 : Fin 7 → ℤ := f7 (-1406) (-2109) (-2109) (-2109) (-2109) (-2109) (-2109)
private def a13 : Fin 7 → ℤ := f7 703 0 0 703 0 703 0
private def b7 : Fin 7 → ℤ := f7 (-61) 172 (-31) 203 0 233 466
private def b8 : Fin 7 → ℤ := f7 (-233) 0 (-203) 31 (-172) 61 (-20614)
private def b9 : Fin 7 → ℤ := f7 (-2239) (-2675) (-4195) (-3546) (-3080) (-3546) (-3981)
private def b10 : Fin 7 → ℤ := f7 1742 1307 871 436 902 466 0
private def b11 : Fin 7 → ℤ := f7 1276 810 374 (-61) (-497) (-932) (-1398)
private def b12 : Fin 7 → ℤ := f7 1307 871 436 902 466 0 (-436)
private def b13 : Fin 7 → ℤ := f7 1307 841 374 (-31) (-466) 0 (-466)
private def a14 : Fin 7 → ℤ := f7 (-116) (-3370) (-1082) (-4336) (-2048) (-5302) (-3014)
private def a15 : Fin 7 → ℤ := f7 (-16486) 1932 4220 966 3254 0 2288
private def a16 : Fin 7 → ℤ := f7 9757 6838 4710 5872 5903 4906 6859
private def a17 : Fin 7 → ℤ := f7 46902 54611 52594 48253 50699 51723 44341
private def a18 : Fin 7 → ℤ := f7 (-58408) (-60425) (-61449) (-68559) (-61449) (-58224) (-53104)
private def b14 : Fin 7 → ℤ := f7 8759 (-21964) 6247 0 3734 (-10624) 1222
private def b15 : Fin 7 → ℤ := f7 (-6580) (-37304) (-9093) (-15340) (-11606) (-25964) (-14118)
private def b16 : Fin 7 → ℤ := f7 2647 (-764) (-1788) (-3277) (-4301) (-4304) (-4891)
private def b17 : Fin 7 → ℤ := f7 0 1788 0 (-1788) (-2812) (-1788) (-3576)
private def b18 : Fin 7 → ℤ := f7 3576 4600 2812 (-27327) (-5991) (-32420) 2048
private def a19 : Fin 7 → ℤ := f7 (-58571) (-59717) (-61566) (-62712) (-64562) (-65708) (-67557)
private def a20 : Fin 7 → ℤ := f7 (-95159) (-101365) (-83177) (-84323) (-86173) (-108077) (-89168)
private def a21 : Fin 7 → ℤ := f7 189421 184350 186425 184576 183430 181580 180434
private def a22 : Fin 7 → ℤ := f7 (-36394) (-38243) (-39390) (-41239) (-42385) (-44235) (-45381)
private def a23 : Fin 7 → ℤ := f7 2996 4845 2996 1849 0 (-1146) (-6694)
private def b19 : Fin 7 → ℤ := f7 (-520) (-520) (-520) (-520) (-520) (-520) (-41969)
private def b20 : Fin 7 → ℤ := f7 (-23494) 520 0 (-4692) (-1788) 520 520
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 122 0 (-807) 2445 1223 1516 (-24017)
private def a25 : Fin 7 → ℤ := f7 807 (-416) (-122) (-1345) 1907 1100 978
private def a26 : Fin 7 → ℤ := f7 (-47529) (-9244) (-8021) (-8143) (-6920) (-5698) (-40942)
private def a27 : Fin 7 → ℤ := f7 (-1100) (-2323) (-1100) 122 0 1223 2445
private def a28 : Fin 7 → ℤ := f7 (-2445) 1223 2445 2323 3546 4768 1100
private def b24 : Fin 7 → ℤ := f7 (-10240) (-12013) 2507 2140 1070 0 (-367)
private def b25 : Fin 7 → ℤ := f7 (-35782) 4279 2507 2140 1070 0 (-367)
private def b26 : Fin 7 → ℤ := f7 (-37689) (-2843) (-3913) (-4982) (-6052) (-6419) (-7489)
private def b27 : Fin 7 → ℤ := f7 1070 0 (-1070) (-1437) (-2507) (-3576) (-4646)
private def b28 : Fin 7 → ℤ := f7 367 3576 2507 1437 367 0 (-1070)
private def a29 : Fin 7 → ℤ := f7 614 (-2406) 0 (-3372) (-10592) (-20710) (-25401)
private def a30 : Fin 7 → ℤ := f7 (-5120) 0 5120 4875 3225 (-1972) (-25658)
private def a31 : Fin 7 → ℤ := f7 7092 1895 (-6037) (-4875) (-5120) 0 5120
private def b29 : Fin 7 → ℤ := f7 64958 63337 41323 67495 66975 67057 74189
private def b30 : Fin 7 → ℤ := f7 (-36390) 3576 8253 7733 6113 0 (-5120)
private def b31 : Fin 7 → ℤ := f7 5120 (-993) (-6113) (-7733) (-8253) (-3576) (-1039)
private def a32 : Fin 7 → ℤ := f7 40700 11524 8375 0 5380 18814 37246
private def a33 : Fin 7 → ℤ := f7 (-6327) (-4279) (-5884) (-4081) (-6129) (-4982) (-5930)
private def a34 : Fin 7 → ℤ := f7 1207 (-841) (-26991) (-642) (-34617) (-443) 1605
private def a35 : Fin 7 → ℤ := f7 (-1849) 199 (-1406) 397 (-1651) 153 (-1895)
private def a36 : Fin 7 → ℤ := f7 (-153) (-2201) (-397) (-2002) (-3851) (-1803) 245
private def b32 : Fin 7 → ℤ := f7 4096 14336 32768 61700 (-26838) 141832 193032
private def b33 : Fin 7 → ℤ := f7 (-260) 0 (-2048) (-1788) (-3836) (-3576) (-5624)
private def b34 : Fin 7 → ℤ := f7 0 (-2048) (-1788) (-3836) (-3576) (-5624) (-5365)
private def b35 : Fin 7 → ℤ := f7 (-90910) (-90650) (-92698) (-92438) (-94486) (-94226) (-96274)
private def b36 : Fin 7 → ℤ := f7 99851 97803 98063 96015 96274 94226 94486
private def a37 : Fin 7 → ℤ := f7 2033 2644 (-1605) 0 (-1605) 1941 336
private def a38 : Fin 7 → ℤ := f7 (-1605) 0 (-4249) (-3637) (-5242) (-1696) (-3301)
private def a39 : Fin 7 → ℤ := f7 3301 1696 (-4448) (-1941) (-9430) 0 1605
private def b37 : Fin 7 → ℤ := f7 0 61 (-2155) (-4570) (-4509) (-3515) (-5930)
private def b38 : Fin 7 → ℤ := f7 5930 5991 3576 1360 1223 2216 0
private def b39 : Fin 7 → ℤ := f7 2293 2155 (-61) (-2476) (-4768) (-1421) (-3836)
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
  | 14 => a3 (xIdx s) + a11 (xIdx s) + a32 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b32 (yIdx s)
  | 15 => m5 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 21 => m11 s + a29 (xIdx s) + b29 (yIdx s)
  | 22 => m12 s
  | 24 => a35 (xIdx s) + b35 (yIdx s)
  | 25 => a38 (xIdx s) + b38 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m4 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m6 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a31 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b31 (yIdx s)
  | 33 => m8 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a36 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b36 (yIdx s)
  | 37 => m10 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b39 (yIdx s)
  | 45 => m13 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 28 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 709 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ -1094 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 512 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 40669 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 768 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 246986 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 963 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 279608 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m11 s0 - 601 * ((2 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 89 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1786 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 256 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -1 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 58 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 175 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 4 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 60 * s ^ 2), (7, a16, 2, fun s => 512 * s ^ 2), (3, a17, 6, fun _ => 0), (27, a18, 0, fun s => 256 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 2, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun s => 462 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 2 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun _ => 0), (6, a26, (-4), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 305 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 2 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, 2, fun s => 678 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 1280 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 6 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, 0, fun s => 1024 * s ^ 2), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 512 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 256 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 139 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 4 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 58 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 116 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -259 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 60 * s ^ 2), (7, b16, 0, fun s => 512 * s ^ 2), (3, b17, 2, fun _ => 0), (27, b18, 0, fun s => 256 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -10621 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, 0, fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun _ => 0), (6, b26, 6, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun s => 267 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, (-6), fun _ => 0), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 1280 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 74189 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 8, fun s => 1024 * s ^ 2), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 512 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 14663787 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 13998206 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 28) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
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
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 28661993 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 709 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -1094 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 40669 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 768 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 246986 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 963 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 279608 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m11 (q 21) - 601 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 89 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_28, Yf_28]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 1786 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (256 * Sx q 6 ^ 2) ≤ -1 := by
    convert chainVal_zero_le_dpList xq sx0 (-1) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (58 * Sx q 9 ^ 2 + 175 * Sx q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx1 4 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (60 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx2 2 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_43, Xf_41, Xf_48, Xf_6, Xf_7, Xf_28, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (462 * Sx q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx3 2 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (305 * Sx q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx4 2 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (678 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx5 6 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_28]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (1024 * Sx q 15 ^ 2 + 512 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (256 * Sy q 6 ^ 2 + 139 * Sy q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy0 4 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (58 * Sy q 9 ^ 2 + 116 * Sy q 3 ^ 2) ≤ -259 := by
    convert chainVal_zero_le_dpList yq sy1 (-259) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (60 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2) ≤ -10621 := by
    convert chainVal_zero_le_dpList yq sy2 (-10621) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_43, Yf_41, Yf_48, Yf_6, Yf_7, Yf_28, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (267 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (1280 * Sy q 11 ^ 2) ≤ 74189 := by
    convert chainVal_zero_le_dpList yq sy5 74189 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq43, Yf_28]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (1024 * Sy q 15 ^ 2 + 512 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy7 1 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_7, Yf_41, Yf_7]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_13, Xf_42, Yf_13, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) + (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) + (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a34 (xq 9) + b34 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + 0 + (a37 (xq 12) + b37 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (a3 (xq 14) + a11 (xq 14) + a32 (xq 14) + b3 (yq 14) + b11 (yq 14) + b32 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a29 (xq 21) + b29 (yq 21)) + (m12 (q 22)) + 0 + (a35 (xq 24) + b35 (yq 24)) + (a38 (xq 25) + b38 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a31 (xq 32) + b5 (yq 32) + b12 (yq 32) + b31 (yq 32)) + (m8 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a36 (xq 34) + b22 (yq 34) + b27 (yq 34) + b36 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a39 (xq 38) + b6 (yq 38) + b13 (yq 38) + b39 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (709 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 768 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 963 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 601 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 256 * Sx q 6 ^ 2 + 58 * Sx q 9 ^ 2 + 175 * Sx q 3 ^ 2 + 60 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2 + 462 * Sx q 7 ^ 2 + 305 * Sx q 7 ^ 2 + 678 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2 + 1024 * Sx q 15 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 256 * Sy q 6 ^ 2 + 139 * Sy q 3 ^ 2 + 58 * Sy q 9 ^ 2 + 116 * Sy q 3 ^ 2 + 60 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2 + 267 * Sy q 7 ^ 2 + 1280 * Sy q 11 ^ 2 + 1024 * Sy q 15 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 11264 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase g 20 = (1, 6) and g 43 = (0, 1). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (6, 1) → g 17 = (5, 0) →
  g 44 = (6, 5) → g 19 = (5, 6) → g 29 = (0, 5) → g 39 = (1, 0) →
  g 20 = (1, 6) → g 43 = (0, 1) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 20 = (1, 6), g 43 ≠ (0, 1), and g 43 ≠ (4, 0). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (6, 1) → g 17 = (5, 0) →
  g 44 = (6, 5) → g 19 = (5, 6) → g 29 = (0, 5) → g 39 = (1, 0) →
  g 20 = (1, 6) → g 43 ≠ (0, 1) → g 43 ≠ (4, 0) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20
  by_cases h20_13 : g 20 = (1, 6)
  · by_cases h43_1 : g 43 = (0, 1)
    · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20_13 h43_1
    · by_cases h43_28 : g 43 = (4, 0)
      · let q := toPerm g hinj
        have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
        dsimp only; rw [obj_eq_grid g q hq]
        have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
        have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
        have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
        have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
        have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
        have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
        have hq44 : q 44 = 47 := Fin.ext (by simp [hq, h44])
        have hq19 : q 19 = 41 := Fin.ext (by simp [hq, h19])
        have hq29 : q 29 = 5 := Fin.ext (by simp [hq, h29])
        have hq39 : q 39 = 7 := Fin.ext (by simp [hq, h39])
        have hq20_13 : q 20 = 13 := Fin.ext (by simp [hq, h20_13])
        have hq43_28 : q 43 = 28 := Fin.ext (by simp [hq, h43_28])
        exact L1.bound q hq11 hq17 hq19 hq20_13 hq23 hq29 hq35 hq39 hq41 hq43_28 hq44 hq47
      · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20_13 h43_1 h43_28
  · let q := toPerm g hinj
    have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
    dsimp only; rw [obj_eq_grid g q hq]
    have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
    have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
    have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
    have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
    have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
    have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
    have hq44 : q 44 = 47 := Fin.ext (by simp [hq, h44])
    have hq19 : q 19 = 41 := Fin.ext (by simp [hq, h19])
    have hq29 : q 29 = 5 := Fin.ext (by simp [hq, h29])
    have hq39 : q 39 = 7 := Fin.ext (by simp [hq, h39])
    have hq20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20 := by
      rcases h20 with h | h | h | h | h
      · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h])))))
      · exact Or.inl (Fin.ext (by simp [hq, h]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h])))))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
    have hne_20_13 : q 20 ≠ 13 := fun e => h20_13 (by
      have hv : 7 * (g 20).1.val + (g 20).2.val = 13 := congrArg Fin.val e
      have hlt := (g 20).2.isLt; ext <;> (try simp) <;> omega)
    exact L0.bound q hq11 hq17 hq19 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hq20 hne_20_13

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
