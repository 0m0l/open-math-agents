import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1: pins g 20 = (1, 6), eliminates g 43 = (4, 0), splits g 43 = (0, 1) vs else. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-3894) (-3126) 0 (-5416) 1 0 8335) (f7 4511 (-451) 0 (-2318) 33488 1 1) (f7 0 1 (-2675) 33904 (-2741) 34320 0) (f7 1 (-1641) 57888 0 0 (-505) 1) (f7 (-3894) 40976 (-3894) 5411 1 (-1407) 2068) (f7 58464 (-3894) (-700) 400 39312 (-3894) 59040) (f7 (-3894) 1 35568 (-274) (-3894) 64800 (-2325))
private def V : Fin 49 → ℤ := f49 (f7 0 24896 18121 16326 18158 0 0) (f7 0 14448 9359 7988 9357 14443 24981) (f7 18346 9417 5462 4678 5462 9411 18344) (f7 16418 8021 4678 3894 4678 8029 16386) (f7 18441 9551 5462 4678 5462 9545 18474) (f7 0 14623 9606 8148 9603 14620 0) (f7 0 0 18609 16583 18694 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 832 544 320 160 0 0) (f7 0 800 512 288 128 32 0) (f7 1184 832 544 320 160 64 32) (f7 1280 928 640 416 256 160 128) (f7 1440 1088 800 576 416 320 288) (f7 0 1312 1024 800 640 544 0) (f7 0 0 1312 1088 928 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 29 0 21 50 0 0) (f7 0 151 (-86) (-489) 29 165 (-1178)) (f7 (-13) (-86) (-115) (-86) 0 143 337) (f7 15 (-57) (-86) (-57) 29 172 373) (f7 44 29 0 29 115 43 459) (f7 0 97 123 151 (-121) 108 0) (f7 0 0 266 295 45 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 29 0 21 50 0 0) (f7 0 151 (-86) (-57) 29 165 308) (f7 (-13) (-86) (-115) (-86) (-1397) (-99) 337) (f7 15 (-57) (-86) (-3438) (-2361) 172 373) (f7 44 29 0 29 115 258 459) (f7 0 151 123 151 237 381 0) (f7 0 0 266 (-51) (-300) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 2304 2368 2560 2880 0 0) (f7 0 1600 1664 1856 2176 2624 3200) (f7 1088 1024 1088 1280 1600 2048 2624) (f7 640 576 640 832 1152 1600 2176) (f7 320 256 320 512 832 1280 1856) (f7 0 64 128 320 640 1088 0) (f7 0 0 64 256 576 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 567 281 186 281 0 0) (f7 0 281 (-4) (-99) (-1522) 190 95) (f7 662 186 (-99) (-195) (-99) 95 190) (f7 757 281 (-4) (-6321) (-4) 0 95) (f7 697 567 281 (-4921) (-3818) 95 190) (f7 0 1043 757 662 476 381 0) (f7 0 0 1424 1238 952 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 91 (-195) (-290) (-195) 0 0) (f7 0 (-1796) (-290) (-385) (-290) (-195) 0) (f7 567 91 (-195) (-290) (-7238) (-381) (-286)) (f7 662 186 (-99) (-195) (-381) (-476) (-381)) (f7 948 472 186 0 (-286) (-381) (-286)) (f7 0 948 662 286 0 (-95) 0) (f7 0 0 158 762 476 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 1921 1785 582 963 0 0) (f7 0 1645 1131 (-3352) (-2507) 346 449) (f7 1645 1131 (-5642) (-6987) 141 38 141) (f7 1131 617 308 (-8263) (-103) (-65) 38) (f7 822 308 0 (-103) (-5427) (-103) 141) (f7 0 206 (-103) (-206) (-103) 141 0) (f7 0 0 0 (-103) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 2326 1747 1234 925 0 0) (f7 0 1607 1093 720 411 (-4) 411) (f7 749 (-1855) (-5680) (-7024) 103 0 103) (f7 1093 579 270 (-38) (-141) (-103) 0) (f7 784 270 (-5550) (-141) (-5465) (-141) 103) (f7 0 168 (-2595) (-244) (-141) 103 0) (f7 0 0 (-38) (-141) (-38) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-5373) (-2486) (-1987) 54 0 0) (f7 0 (-460) (-204) (-129) (-202) (-458) (-256)) (f7 (-140) (-262) (-6) 127 0 (-256) (-2709)) (f7 (-2079) (-140) 0 (-1218) (-706) (-170) (-390)) (f7 (-140) (-396) (-194) 62 (-194) (-390) (-134)) (f7 0 (-652) (-450) (-194) (-448) (-1577) 0) (f7 0 0 (-706) (-450) (-704) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 960 704 450 706 0 0) (f7 0 646 448 194 450 652 396) (f7 134 390 (-694) (-1590) 194 396 (-137)) (f7 390 170 (-1590) 129 0 140 396) (f7 512 256 0 (-127) (-694) 262 (-267)) (f7 0 458 202 129 204 460 0) (f7 0 0 (-402) 202 460 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 182 (-1780) (-1345) 193 0 0) (f7 0 (-827) 182 193 185 (-822) 130) (f7 (-2004) 125 0 (-576) 418 130 (-2002)) (f7 (-1437) 278 (-576) (-1152) (-576) 153 (-135)) (f7 (-2099) (-10) 0 (-576) 227 (-4) 153) (f7 0 (-1002) (-64) 33 (-61) (-292) 0) (f7 0 0 18 (-255) (-349) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 580 349 255 (-18) 0 0) (f7 0 292 61 (-33) 64 298 586) (f7 (-153) 4 (-1273) (-2233) 0 10 (-203)) (f7 135 (-153) (-2233) (-3193) (-2233) (-352) 10) (f7 158 (-130) (-1273) (-2233) 0 (-125) 163) (f7 0 103 (-185) (-193) (-182) 106 0) (f7 0 0 (-193) 95 106 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 768 0 0) (f7 0 0 0 0 0 384 0) (f7 0 0 0 0 0 0 768) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 3120 3006 3057 2944 0 0) (f7 0 2609 1242 531 2954 2562 2954) (f7 2914 3120 2841 2728 (-1277) 2954 2839) (f7 3120 3233 (-2483) 2841 2728 2841 2954) (f7 2951 1247 (-1119) 2954 2841 2954 2841) (f7 0 2951 3120 3006 2893 2780 0) (f7 0 0 3233 2893 2780 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 4744 4631 3558 3813 0 0) (f7 0 4570 4518 4405 4291 4405 4573) (f7 4570 4457 4570 (-4127) 4405 4291 4172) (f7 4457 4570 4683 4570 4291 4178 4291) (f7 4570 850 4570 4683 (-2729) 4291 4405) (f7 0 4570 822 4467 773 4405 0) (f7 0 0 4467 4354 4405 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-3910) (-630) (-747) (-1637) 0 0) (f7 0 (-903) (-278) (-395) (-275) (-627) (-3995)) (f7 (-687) (-335) 74 (-1548) 77 (-330) (-682)) (f7 (-1385) (-427) (-278) (-352) 0 (-352) (-704)) (f7 (-821) (-469) (-844) (-704) (-844) (-464) (-649)) (f7 0 (-821) (-484) (-444) (-521) (-816) 0) (f7 0 0 (-836) (-1550) (-2172) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 1168 873 796 836 0 0) (f7 0 816 275 444 484 821 1173) (f7 649 218 352 704 (-1443) 469 821) (f7 704 352 0 352 278 0 779) (f7 682 83 (-77) (-2531) (-1443) 89 687) (f7 0 627 275 395 278 630 0) (f7 0 0 627 747 630 0 0)
private def a0 : Fin 7 → ℤ := f7 1005 1005 1005 1005 672 1005 1005
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 (-216) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 (-43) 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 19 17 14 (-253) 10 8 6
private def b1 : Fin 7 → ℤ := f7 4 2 0 (-2) (-4) (-6) (-8)
private def b2 : Fin 7 → ℤ := f7 2 0 (-2) (-4) (-89) (-8) (-10)
private def b3 : Fin 7 → ℤ := f7 (-12) (-14) (-17) (-19) (-21) (-23) (-25)
private def b4 : Fin 7 → ℤ := f7 8 6 4 2 0 (-2) (-4)
private def b5 : Fin 7 → ℤ := f7 21 19 17 14 (-70) 10 8
private def b6 : Fin 7 → ℤ := f7 8 6 4 2 0 (-2) (-4)
private def b7 : Fin 7 → ℤ := f7 2 0 (-2) (-4) (-6) (-8) (-10)
private def a8 : Fin 7 → ℤ := f7 93 60 28 0 (-32) (-60) (-438)
private def a9 : Fin 7 → ℤ := f7 128 96 64 36 4 (-25) (-57)
private def a10 : Fin 7 → ℤ := f7 (-4660) (-2786) (-2812) (-2839) (-2865) (-2892) (-2919)
private def a11 : Fin 7 → ℤ := f7 27 0 (-27) (-101) (-80) (-106) (-133)
private def a12 : Fin 7 → ℤ := f7 190 163 137 0 83 57 30
private def a13 : Fin 7 → ℤ := f7 2688 2661 2634 2608 2581 2555 2528
private def a14 : Fin 7 → ℤ := f7 133 106 80 53 27 0 (-27)
private def a15 : Fin 7 → ℤ := f7 80 0 (-27) 0 (-27) (-53) (-80)
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-313)
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 (-4) 0 0 0 (-1875)
private def b11 : Fin 7 → ℤ := f7 0 0 (-351) 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 (-1185) (-1185) (-1185) (-1185) (-1185) (-1185) (-1185)
private def b14 : Fin 7 → ℤ := f7 1185 1185 1185 1185 1185 1185 1185
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 3410 4083 4068 3808 3938 3799 3838
private def a17 : Fin 7 → ℤ := f7 85 0 (-14) (-169) (-145) (-283) (-244)
private def a18 : Fin 7 → ℤ := f7 345 130 44 0 (-86) (-45) 16
private def a19 : Fin 7 → ℤ := f7 3892 4082 3986 3836 3852 3702 3551
private def a20 : Fin 7 → ℤ := f7 (-3423) (-3574) (-3724) (-3875) (-4016) (-4166) (-4307)
private def a21 : Fin 7 → ℤ := f7 0 (-150) (-629) (-458) (-591) (-586) (-682)
private def b16 : Fin 7 → ℤ := f7 773 (-68) 753 561 668 0 648
private def b17 : Fin 7 → ℤ := f7 (-1291) (-1358) (-538) (-729) (-622) (-1290) (-643)
private def b18 : Fin 7 → ℤ := f7 (-3505) (-3601) (-3616) (-3685) (-3653) (-3595) (-3472)
private def b19 : Fin 7 → ℤ := f7 (-448) (-227) (-131) (-137) (-128) (-96) 0
private def b20 : Fin 7 → ℤ := f7 787 1009 1002 1011 1021 0 1235
private def b21 : Fin 7 → ℤ := f7 2592 2688 2697 2370 2723 1656 2915
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-10587) (-10587) (-10587) (-10587) (-10587) (-10587) (-10587)
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 10587 10587 10587 9953 10587 10587 10587
private def a26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 2542 2544 2545 3018 3019 2518 3022
private def b23 : Fin 7 → ℤ := f7 (-4) (-3) (-1) 0 1 3 4
private def b24 : Fin 7 → ℤ := f7 (-479) (-514) (-4) (-241) (-1) 0 1
private def b25 : Fin 7 → ℤ := f7 (-507) (-505) (-504) (-1603) (-925) (-500) (-498)
private def b26 : Fin 7 → ℤ := f7 (-4) (-3) (-1) 0 1 3 4
private def b27 : Fin 7 → ℤ := f7 (-9) (-1) 0 1 3 4 3
private def a28 : Fin 7 → ℤ := f7 212 137 75 0 (-55) (-646) (-212)
private def a29 : Fin 7 → ℤ := f7 0 (-75) (-157) (-212) (-288) (-350) (-425)
private def a30 : Fin 7 → ℤ := f7 (-972) 172 116 56 (-18) (-74) (-1229)
private def a31 : Fin 7 → ℤ := f7 75 0 (-56) (-131) (-206) (-265) (-337)
private def a32 : Fin 7 → ℤ := f7 75 0 (-60) (-130) (-190) (-263) (-320)
private def a33 : Fin 7 → ℤ := f7 (-114) 261 190 130 56 0 (-225)
private def b28 : Fin 7 → ℤ := f7 2676 2672 2669 2668 2669 2668 2669
private def b29 : Fin 7 → ℤ := f7 6 2 0 (-1) 0 (-1) 0
private def b30 : Fin 7 → ℤ := f7 3 3 3 3 3 3 (-1090)
private def b31 : Fin 7 → ℤ := f7 (-45) (-45) (-45) (-45) (-3) (-3) (-3)
private def b32 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b33 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a34 : Fin 7 → ℤ := f7 106 (-7) 0 (-113) (-133) (-246) (-265)
private def a35 : Fin 7 → ℤ := f7 425 312 293 180 160 47 54
private def a36 : Fin 7 → ℤ := f7 (-27) 0 27 (-1) (-107) (-160) (-320)
private def a37 : Fin 7 → ℤ := f7 160 (-89) (-177) (-159) (-219) (-160) (-133)
private def b34 : Fin 7 → ℤ := f7 21 (-26) 46 0 72 26 98
private def b35 : Fin 7 → ℤ := f7 (-51) (-98) (-26) (-72) 0 (-46) 26
private def b36 : Fin 7 → ℤ := f7 (-125) (-6) 88 26 82 0 (-80)
private def b37 : Fin 7 → ℤ := f7 (-82) (-162) (-243) (-187) (-250) (-156) (-37)
private def a38 : Fin 7 → ℤ := f7 963 345 0 (-192) (-42) 278 940
private def a39 : Fin 7 → ℤ := f7 1364 1402 1355 1377 1313 1335 (-392)
private def a40 : Fin 7 → ℤ := f7 1352 1374 1310 1332 1285 1324 1346
private def a41 : Fin 7 → ℤ := f7 (-2617) (-2595) (-2642) (-2620) (-2684) (-2662) (-2709)
private def a42 : Fin 7 → ℤ := f7 89 25 4 0 22 (-68) (-3)
private def b38 : Fin 7 → ℤ := f7 4090 4466 5098 5986 7130 8531 10187
private def b39 : Fin 7 → ℤ := f7 (-3951) (-3958) (-3962) (-3951) (-3959) (-3966) (-3974)
private def b40 : Fin 7 → ℤ := f7 (-22) (-11) (-18) (-26) (-34) (-42) (-50)
private def b41 : Fin 7 → ℤ := f7 47 39 50 47 38 31 23
private def b42 : Fin 7 → ℤ := f7 (-16) (-24) (-31) (-39) (-71) (-103) (-39)
private def a43 : Fin 7 → ℤ := f7 687 722 540 576 562 547 533
private def a44 : Fin 7 → ℤ := f7 (-611) (-576) (-758) (-722) (-737) (-751) (-765)
private def a45 : Fin 7 → ℤ := f7 190 175 43 29 (-95) 0 35
private def b43 : Fin 7 → ℤ := f7 (-3236) (-3157) (-3282) (-3255) (-3242) (-3151) (-3204)
private def b44 : Fin 7 → ℤ := f7 0 80 (-46) (-19) (-6) 85 32
private def b45 : Fin 7 → ℤ := f7 0 13 (-33) (-86) (-6) 18 45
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
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (!(i.val == 20 && s.val == 13))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 8 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 7 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 50 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 16 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 23 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -140 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 25 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -33 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 48 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 28 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 7416 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 6, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (20, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (32, a6, 0, fun _ => 0), (38, a7, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1005 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a8, 6, fun _ => 0), (26, a9, 0, fun _ => 0), (2, a10, 4, fun _ => 0), (5, a11, 0, fun _ => 0), (14, a12, 0, fun _ => 0), (20, a13, 0, fun _ => 0), (32, a14, 0, fun _ => 0), (38, a15, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 78 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a16, (-6), fun _ => 0), (31, a17, 0, fun s => 6 * s ^ 2), (7, a18, 2, fun s => 16 * s ^ 2), (3, a19, 2, fun _ => 0), (27, a20, 0, fun _ => 0), (43, a21, 0, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 3811 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a22, 6, fun _ => 0), (6, a23, 0, fun _ => 0), (13, a24, 0, fun _ => 0), (27, a25, 0, fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a28, 6, fun _ => 0), (27, a29, 0, fun _ => 0), (6, a30, 0, fun _ => 0), (20, a31, 0, fun _ => 0), (34, a32, 0, fun _ => 0), (48, a33, 0, fun s => 18 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -48 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a34, 0, fun _ => 0), (43, a35, 0, fun s => 11 * s ^ 2), (10, a36, 0, fun _ => 0), (32, a37, 0, fun s => 40 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 11 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a38, 0, fun s => 32 * s ^ 2), (4, a39, 0, fun _ => 0), (9, a40, 0, fun _ => 0), (24, a41, 0, fun _ => 0), (34, a42, 0, fun s => 16 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a43, 0, fun _ => 0), (25, a44, 0, fun _ => 0), (38, a45, 0, fun s => 48 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 4, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (20, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (32, b6, 0, fun _ => 0), (38, b7, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 52 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b8, 6, fun _ => 0), (26, b9, 0, fun _ => 0), (2, b10, (-8), fun _ => 0), (5, b11, 0, fun _ => 0), (14, b12, 0, fun _ => 0), (20, b13, 0, fun _ => 0), (32, b14, 0, fun _ => 0), (38, b15, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b16, (-6), fun _ => 0), (31, b17, 0, fun s => 6 * s ^ 2), (7, b18, 0, fun s => 16 * s ^ 2), (3, b19, 6, fun _ => 0), (27, b20, 0, fun _ => 0), (43, b21, 0, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 12 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b22, (-6), fun _ => 0), (6, b23, 0, fun _ => 0), (13, b24, 0, fun _ => 0), (27, b25, 0, fun _ => 0), (34, b26, 0, fun _ => 0), (48, b27, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 2537 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b28, (-6), fun _ => 0), (27, b29, 0, fun _ => 0), (6, b30, 0, fun _ => 0), (20, b31, 0, fun _ => 0), (34, b32, 0, fun _ => 0), (48, b33, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2682 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b34, 0, fun _ => 0), (43, b35, 0, fun s => 11 * s ^ 2), (10, b36, 0, fun _ => 0), (32, b37, 0, fun s => 40 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -104 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b38, 8, fun s => 32 * s ^ 2), (4, b39, 0, fun _ => 0), (9, b40, 0, fun _ => 0), (24, b41, 0, fun _ => 0), (34, b42, 0, fun s => 16 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b43, 0, fun _ => 0), (25, b44, 0, fun _ => 0), (38, b45, 0, fun s => 48 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -3157 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 427656 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 473400 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hne_20_13 : q 20 ≠ 13) : obj q ≤ 228768 := by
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
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 901056 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 7 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 50 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 23 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -140 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 25 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -33 := by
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
  have h2d_21 : m12 (q 20) - 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 28 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 7416 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) - (0) ≤ 1005 := by
    convert chainVal_zero_le_dpList xq sx0 1005 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) - (6 * Sx q 3 ^ 2) ≤ 78 := by
    convert chainVal_zero_le_dpList xq sx1 78 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) - (6 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 3811 := by
    convert chainVal_zero_le_dpList xq sx2 3811 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) - (18 * Sx q 7 ^ 2) ≤ -48 := by
    convert chainVal_zero_le_dpList xq sx4 (-48) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) - (11 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList xq sx5 11 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) - (32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) - (0) ≤ 52 := by
    convert chainVal_zero_le_dpList yq sy0 52 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) - (6 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy2 12 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) - (0) ≤ 2537 := by
    convert chainVal_zero_le_dpList yq sy3 2537 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) - (0) ≤ 2682 := by
    convert chainVal_zero_le_dpList yq sy4 2682 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) - (11 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ -104 := by
    convert chainVal_zero_le_dpList yq sy5 (-104) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -3157 := by
    convert chainVal_zero_le_dpList yq sy7 (-3157) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_7, Yf_41, Yf_7]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) + (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) + (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) + (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) + (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) + (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) + (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) + (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) + (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) + (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) + (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) + (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) + (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) + (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a10 (xq 2) + b1 (yq 2) + b10 (yq 2)) + (a19 (xq 3) + b19 (yq 3)) + (a39 (xq 4) + b39 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a11 (xq 5) + b0 (yq 5) + b11 (yq 5)) + (a23 (xq 6) + a30 (xq 6) + b23 (yq 6) + b30 (yq 6)) + (a18 (xq 7) + b18 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a8 (xq 8) + b2 (yq 8) + b8 (yq 8)) + (m3 (q 9) + a40 (xq 9) + b40 (yq 9)) + (a36 (xq 10) + b36 (yq 10)) + 0 + (a43 (xq 12) + b43 (yq 12)) + (m4 (q 13) + a24 (xq 13) + a28 (xq 13) + b24 (yq 13) + b28 (yq 13)) + (a3 (xq 14) + a12 (xq 14) + a38 (xq 14) + b3 (yq 14) + b12 (yq 14) + b38 (yq 14)) + (m6 (q 15) + a16 (xq 15) + b16 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + (m12 (q 20) + a4 (xq 20) + a13 (xq 20) + a22 (xq 20) + a31 (xq 20) + b4 (yq 20) + b13 (yq 20) + b22 (yq 20) + b31 (yq 20)) + (m13 (q 21) + a34 (xq 21) + b34 (yq 21)) + (m15 (q 22)) + 0 + (a41 (xq 24) + b41 (yq 24)) + (a44 (xq 25) + b44 (yq 25)) + (m2 (q 26) + a5 (xq 26) + a9 (xq 26) + b5 (yq 26) + b9 (yq 26)) + (m5 (q 27) + a20 (xq 27) + a25 (xq 27) + a29 (xq 27) + b20 (yq 27) + b25 (yq 27) + b29 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a17 (xq 31) + b17 (yq 31)) + (a6 (xq 32) + a14 (xq 32) + a37 (xq 32) + b6 (yq 32) + b14 (yq 32) + b37 (yq 32)) + (m9 (q 33)) + (a26 (xq 34) + a32 (xq 34) + a42 (xq 34) + b26 (yq 34) + b32 (yq 34) + b42 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a7 (xq 38) + a15 (xq 38) + a45 (xq 38) + b7 (yq 38) + b15 (yq 38) + b45 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a21 (xq 43) + a35 (xq 43) + b21 (yq 43) + b35 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a27 (xq 48) + a33 (xq 48) + b27 (yq 48) + b33 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 7 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 23 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 25 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 28 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 6 * Sx q 3 ^ 2 + 6 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 18 * Sx q 7 ^ 2 + 11 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 6 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 11 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 160 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-51508) (-45364) (-42765) (-34134) (-49801) 1 0) (f7 (-4474) (-23900) 0 (-39406) 267904 (-42718) 0) (f7 0 0 (-44630) 271232 (-39765) 274560 244608) (f7 1 (-36916) 463104 (-40755) (-23702) (-25029) 1) (f7 (-51508) 327808 (-51508) 12460 1 (-29235) (-43651)) (f7 467712 (-51508) (-28979) (-19624) 314496 (-51508) 472320) (f7 (-51508) 200960 284544 (-19029) (-51508) 518400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 216570 166633 151711 166633 0 0) (f7 0 135988 96436 85023 96436 136355 0) (f7 167918 96436 64052 57780 64052 96470 169588) (f7 152295 84788 57780 51508 57780 84788 153332) (f7 0 96436 64052 57780 64052 96470 170356) (f7 0 136022 96470 84822 96470 136022 0) (f7 0 0 166998 151254 166998 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-494) (-1171) (-1133) (-456) 0 0) (f7 0 183 (-2707) (-2030) 0 2030 0) (f7 (-2524) (-2707) (-3384) (-2707) (-677) (-2010) 6090) (f7 (-2068) (-2030) (-2707) (-2030) 0 3384 8120) (f7 0 (-1353) (-11411) (-19164) 677 4060 (-3321)) (f7 0 677 (-2213) 677 2707 6090 0) (f7 0 0 3384 4060 3915 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 677 0 38 715 0 0) (f7 0 1353 (-1536) (-859) 1171 3201 0) (f7 (-1353) (-1536) (-2213) (-1536) 494 3878 7261) (f7 (-898) (-859) (-1536) (-859) 1171 4554 (-840)) (f7 0 (-183) (-859) (-17993) 1848 514 (-2150)) (f7 0 1848 1171 1848 (-677) 7261 0) (f7 0 0 4554 5231 7261 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 18432 18944 20480 23040 0 0) (f7 0 12800 13312 14848 17408 20992 0) (f7 8704 8192 8704 10240 12800 16384 20992) (f7 5120 4608 5120 6656 9216 12800 17408) (f7 0 2048 2560 4096 6656 10240 14848) (f7 0 512 1024 2560 5120 8704 0) (f7 0 0 512 2048 4608 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 3072 768 0 768 0 0) (f7 0 2304 0 (-768) (-10385) 768 0) (f7 6912 3072 (-32959) (-1536) (-2304) (-1536) (-2304)) (f7 9216 5376 1536 (-53129) (-1536) (-2304) (-3072)) (f7 0 (-12334) (-32191) 1536 (-32191) (-1536) (-2304)) (f7 0 11520 (-10752) 3840 1536 768 0) (f7 0 0 1123 7680 5376 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 5376 3072 2304 1536 0 0) (f7 0 (-13097) (-25786) 0 (-27322) 1536 0) (f7 (-4144) 5376 1536 (-768) (-55303) (-768) 0) (f7 11520 (-39286) 2304 0 (-768) (-1536) (-768)) (f7 0 (-33142) 4608 2304 0 (-768) 0) (f7 0 (-13464) (-26153) 4608 2304 1536 0) (f7 0 0 3799 3854 2263 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 12939 5347 12568 5347 0 0) (f7 0 1657 (-16320) 7734 (-16320) 3867 0) (f7 3604 15470 (-41010) 4834 (-41010) 967 1934) (f7 15470 (-21641) (-52162) (-62601) (-52162) 0 967) (f7 0 (-15096) 4835 3868 1934 967 1934) (f7 0 3867 3868 2901 3868 3867 0) (f7 0 0 4835 3868 4835 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 20161 15468 10634 7734 0 0) (f7 0 16436 10634 5800 2900 1933 0) (f7 18369 11602 (-42944) 2900 (-42944) (-968) (-1)) (f7 13535 (-18539) (-53895) (-64334) (-968) (-1934) (-968)) (f7 0 5801 (-42176) (-52615) (-42176) (-968) (-1)) (f7 0 4834 (-17978) 967 0 (-1) 0) (f7 0 0 2900 1934 2900 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-37156) (-18323) (-222) (-18323) 0 0) (f7 0 (-2014) 34 1826 34 (-8781) 0) (f7 2082 34 2082 34 2048 0 1314) (f7 34 1792 3840 2082 (-2782) 1314 (-734)) (f7 0 34 2048 4076 2048 0 1314) (f7 0 (-2014) 0 2028 0 (-2048) 0) (f7 0 0 (-2048) 0 (-18688) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 4096 2048 0 2048 0 0) (f7 0 2048 0 (-2028) 0 2014 0) (f7 (-1314) 0 (-7936) (-15104) (-7936) (-34) (-5953)) (f7 734 (-1314) (-15104) (-22272) (-15104) (-1792) (-34)) (f7 0 0 (-2048) (-34) (-2082) (-34) (-2082)) (f7 0 2014 (-34) (-1826) (-34) 2014 0) (f7 0 0 2014 222 (-3362) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-35364) (-1502) (-3806) (-18067) 0 0) (f7 0 (-9182) (-2270) (-1502) (-2270) (-4574) 0) (f7 34 (-2270) 34 (-7134) (-2526) (-2304) (-1502)) (f7 (-1215) 0 2304 9216 2304 (-1502) (-15647)) (f7 0 (-2270) (-2526) 2304 0 (-2304) (-21791)) (f7 0 (-9216) (-2304) (-532) (-2304) (-4608) 0) (f7 0 0 (-4608) (-13568) (-18432) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 6912 4608 2836 4608 0 0) (f7 0 4608 2304 0 2304 4574 0) (f7 4608 2304 (-7168) (-6912) (-4608) 2270 3519) (f7 3806 0 (-6912) 0 (-14848) 0 1215) (f7 0 2304 (-7168) (-14848) (-7168) 2270 (-1857)) (f7 0 4574 2270 0 2270 4574 0) (f7 0 0 4574 3806 1502 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 23045 15189 9078 4714 0 0) (f7 0 20426 12570 6460 2095 (-524) 0) (f7 29155 19553 11697 5587 1222 (-1396) (-2269)) (f7 30028 20426 12570 6460 2095 (-524) (-1396)) (f7 0 23045 15189 9078 4714 2095 1222) (f7 0 27409 19553 13443 9078 6460 0) (f7 0 0 25663 19553 15189 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-10677) (-2560) (-2816) 0 0) (f7 0 (-2816) 0 256 0 (-2816) 0) (f7 (-11962) 0 2816 (-8960) (-3328) 0 0) (f7 (-481) 2335 5632 0 (-8960) 0 (-2816)) (f7 0 0 (-3328) 2816 0 (-34) (-2850)) (f7 0 (-2483) 333 0 (-34) (-2850) 0) (f7 0 0 (-2483) (-2816) (-2850) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 5666 2157 2816 2483 0 0) (f7 0 2850 34 0 (-2526) 2483 0) (f7 2850 34 (-15070) (-2816) (-15070) 0 2816) (f7 2816 (-5854) 2816 (-32478) (-23774) (-2816) 481) (f7 0 0 (-15070) 0 (-2816) 0 (-1567)) (f7 0 2816 0 (-256) 0 2816 0) (f7 0 0 2816 2560 2816 0 0)
private def a0 : Fin 7 → ℤ := f7 (-12917) (-12963) (-13691) (-12780) (-12551) (-12230) (-11819)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-14153)
private def a2 : Fin 7 → ℤ := f7 1340 1340 1323 1340 0 1173 1340
private def a3 : Fin 7 → ℤ := f7 (-4434) 0 0 0 (-19275) 0 0
private def a4 : Fin 7 → ℤ := f7 (-1340) (-1340) (-1358) (-1340) (-2681) (-1508) (-1340)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 10129 7130 4644 2669 1207 256 (-183)
private def b1 : Fin 7 → ℤ := f7 0 (-183) (-365) (-548) (-730) (-913) (-1096)
private def b2 : Fin 7 → ℤ := f7 0 (-183) (-365) (-548) (-1938) (-913) (-1096)
private def b3 : Fin 7 → ℤ := f7 (-2370) (-2552) (-2735) (-21296) (-3100) (-3283) (-3465)
private def b4 : Fin 7 → ℤ := f7 2917 2735 2552 2370 2187 2005 1822
private def b5 : Fin 7 → ℤ := f7 1096 913 730 548 365 183 0
private def b6 : Fin 7 → ℤ := f7 913 730 548 365 183 0 (-183)
private def a7 : Fin 7 → ℤ := f7 329 165 0 134 (-31) (-196) (-4406)
private def a8 : Fin 7 → ℤ := f7 122 (-43) (-207) (-73) (-238) (-403) (-568)
private def a9 : Fin 7 → ℤ := f7 (-447) (-338) (-113) (-4) (-113) (-256) (-695)
private def a10 : Fin 7 → ℤ := f7 31 256 0 (-143) (-252) (-143) (-34)
private def a11 : Fin 7 → ℤ := f7 13063 13067 13398 13142 12998 12889 12998
private def a12 : Fin 7 → ℤ := f7 (-13507) (-13763) (-14019) (-14015) (-13906) (-13797) (-13572)
private def a13 : Fin 7 → ℤ := f7 174 (-82) (-338) (-334) (-225) 0 109
private def b7 : Fin 7 → ℤ := f7 73 73 73 73 73 73 73
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 73 (-72) 220 294 367 (-16155)
private def b10 : Fin 7 → ℤ := f7 (-367) (-294) (-220) (-2102) (-73) 0 (-835)
private def b11 : Fin 7 → ℤ := f7 (-514) (-587) (-514) (-440) (-514) (-30577) (-367)
private def b12 : Fin 7 → ℤ := f7 (-220) (-147) (-73) 0 73 147 73
private def b13 : Fin 7 → ℤ := f7 0 (-73) 0 73 147 220 294
private def a14 : Fin 7 → ℤ := f7 11771 10835 12229 11093 11461 8591 11918
private def a15 : Fin 7 → ℤ := f7 (-3075) (-2267) 1704 367 936 0 1394
private def a16 : Fin 7 → ℤ := f7 (-3438) (-4206) (-4206) (-4974) (-7162) (-4059) (-3291)
private def a17 : Fin 7 → ℤ := f7 0 0 0 (-256) 0 (-256) 0
private def a18 : Fin 7 → ℤ := f7 0 (-256) (-512) (-256) (-1280) (-256) (-256)
private def b14 : Fin 7 → ℤ := f7 1849 0 1849 0 1849 0 1849
private def b15 : Fin 7 → ℤ := f7 (-11616) (-4835) 1849 0 1849 0 1849
private def b16 : Fin 7 → ℤ := f7 (-3454) (-3198) (-3840) (-3584) (-3840) (-3584) (-3840)
private def b17 : Fin 7 → ℤ := f7 (-6161) 2304 0 256 0 (-256) (-1280)
private def b18 : Fin 7 → ℤ := f7 3328 4096 (-3951) (-8357) (-2415) (-10904) (-2487)
private def a19 : Fin 7 → ℤ := f7 (-37394) (-37394) (-37394) (-37394) (-37394) (-37394) (-37394)
private def a20 : Fin 7 → ℤ := f7 2839 (-931) 2956 2956 2956 238 2956
private def a21 : Fin 7 → ℤ := f7 34438 34037 34438 31110 34438 34438 34438
private def a22 : Fin 7 → ℤ := f7 38196 38196 38196 38196 38196 38196 38196
private def a23 : Fin 7 → ℤ := f7 (-38196) (-38196) (-38196) (-38196) (-38196) (-38196) (-38196)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-7545) 0 0 (-1334) 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 (-9267) 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 (-768) (-836) (-836)
private def a25 : Fin 7 → ℤ := f7 768 0 (-68) (-68) (-68) (-68) (-68)
private def a26 : Fin 7 → ℤ := f7 (-768) (-802) (-802) (-802) (-802) (-836) (-1604)
private def a27 : Fin 7 → ℤ := f7 870 102 68 34 34 34 34
private def a28 : Fin 7 → ℤ := f7 34 0 0 0 0 (-34) (-5410)
private def b24 : Fin 7 → ℤ := f7 0 (-1169) 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 (-919) 361 1641 0 (-2619) (-1502) (-3114)
private def a30 : Fin 7 → ℤ := f7 0 1280 2560 2816 2927 1314 (-8158)
private def a31 : Fin 7 → ℤ := f7 1246 (-367) (-2300) (-1536) (-1280) 0 1280
private def b29 : Fin 7 → ℤ := f7 1140 (-140) (-257) (-375) (-188) 0 1280
private def b30 : Fin 7 → ℤ := f7 (-2817) (-2630) (-1350) (-1162) (-1280) (-2560) (-3840)
private def b31 : Fin 7 → ℤ := f7 2560 1280 (-149) (-118) 70 1350 1537
private def a32 : Fin 7 → ℤ := f7 8980 (-5115) 1024 (-1145) (-363) (-4971) 7795
private def a33 : Fin 7 → ℤ := f7 7274 7786 7510 8022 7510 7988 7745
private def a34 : Fin 7 → ℤ := f7 (-8493) (-20788) (-16110) (-8769) (-8257) (-8534) (-8022)
private def a35 : Fin 7 → ℤ := f7 (-12524) (-236) (-512) 0 (-512) 0 (-276)
private def a36 : Fin 7 → ℤ := f7 512 0 29 (-570) 748 (-41) 983
private def b32 : Fin 7 → ℤ := f7 1024 3584 8192 14848 24576 34304 48128
private def b33 : Fin 7 → ℤ := f7 0 512 0 512 0 512 (-13633)
private def b34 : Fin 7 → ℤ := f7 (-512) 0 512 0 512 0 (-512)
private def b35 : Fin 7 → ℤ := f7 (-1024) (-512) (-1024) (-512) (-1024) (-512) (-1024)
private def b36 : Fin 7 → ℤ := f7 0 (-512) 0 (-512) 0 (-512) 0
private def a37 : Fin 7 → ℤ := f7 (-11073) 1215 (-321) 273 0 1417 (-10615)
private def a38 : Fin 7 → ℤ := f7 (-2011) (-1417) (-2953) (-2359) (-2632) (-1215) (-1553)
private def a39 : Fin 7 → ℤ := f7 1215 893 (-643) 0 594 1144 1738
private def b37 : Fin 7 → ℤ := f7 1250 1178 748 0 748 1178 512
private def b38 : Fin 7 → ℤ := f7 (-666) 748 0 (-430) (-1400) 512 0
private def b39 : Fin 7 → ℤ := f7 1536 2048 1536 870 1034 2048 1300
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
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 28 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 169 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ -2019 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 128 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 192 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -768 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 241 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2956 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m11 s0 - 218 * ((2 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -2236 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 11 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -12919 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 6, fun _ => 0), (26, a8, 0, fun s => 22 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 64 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 13 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 14 * s ^ 2), (7, a16, 2, fun s => 128 * s ^ 2), (3, a17, 4, fun _ => 0), (27, a18, 0, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 8610 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 2, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun _ => 0), (6, a26, (-4), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 192 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, 2, fun _ => 0), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 320 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 2921 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, 0, fun s => 256 * s ^ 2), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 128 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 384 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 64 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 45 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 5 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 6, fun _ => 0), (26, b8, 0, fun s => 18 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 18 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 14 * s ^ 2), (7, b16, 0, fun s => 128 * s ^ 2), (3, b17, 0, fun _ => 0), (27, b18, 0, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 3642 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, 0, fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun _ => 0), (6, b26, 6, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, (-6), fun _ => 0), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 320 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 8, fun s => 256 * s ^ 2), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 128 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 384 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 2796 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 3125679 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 4194554 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 28) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7320233 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 169 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -2019 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -768 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 241 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 2956 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m11 (q 21) - 218 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -2236 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_28, Yf_28]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (11 * Sx q 6 ^ 2) ≤ -12919 := by
    convert chainVal_zero_le_dpList xq sx0 (-12919) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (22 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList xq sx1 13 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (14 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ 8610 := by
    convert chainVal_zero_le_dpList xq sx2 8610 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_28, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (192 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (320 * Sx q 11 ^ 2) ≤ 2921 := by
    convert chainVal_zero_le_dpList xq sx5 2921 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_28]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (256 * Sx q 15 ^ 2 + 128 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (64 * Sy q 6 ^ 2 + 45 * Sy q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy0 5 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (18 * Sy q 9 ^ 2 + 18 * Sy q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy1 3 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (14 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 3642 := by
    convert chainVal_zero_le_dpList yq sy2 3642 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_28, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (320 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq43, Yf_28]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (256 * Sy q 15 ^ 2 + 128 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 2796 := by
    convert chainVal_zero_le_dpList yq sy7 2796 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_7, Yf_41, Yf_7]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_13, Xf_42, Yf_13, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) + (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) + (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a34 (xq 9) + b34 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + 0 + (a37 (xq 12) + b37 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (a3 (xq 14) + a11 (xq 14) + a32 (xq 14) + b3 (yq 14) + b11 (yq 14) + b32 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a29 (xq 21) + b29 (yq 21)) + (m12 (q 22)) + 0 + (a35 (xq 24) + b35 (yq 24)) + (a38 (xq 25) + b38 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a31 (xq 32) + b5 (yq 32) + b12 (yq 32) + b31 (yq 32)) + (m8 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a36 (xq 34) + b22 (yq 34) + b27 (yq 34) + b36 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a39 (xq 38) + b6 (yq 38) + b13 (yq 38) + b39 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (169 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 241 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 218 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 11 * Sx q 6 ^ 2 + 22 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2 + 14 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 192 * Sx q 7 ^ 2 + 320 * Sx q 11 ^ 2 + 256 * Sx q 15 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 64 * Sy q 6 ^ 2 + 45 * Sy q 3 ^ 2 + 18 * Sy q 9 ^ 2 + 18 * Sy q 3 ^ 2 + 14 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 320 * Sy q 11 ^ 2 + 256 * Sy q 15 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 2816 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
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
  g 11 = (5, 0) → g 17 = (6, 1) →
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
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (6, 5) → g 19 = (5, 6) → g 29 = (0, 5) → g 39 = (1, 0) →
  g 20 = (1, 6) → g 43 ≠ (0, 1) → g 43 ≠ (4, 0) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
        have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
        have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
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
    have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
    have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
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

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
