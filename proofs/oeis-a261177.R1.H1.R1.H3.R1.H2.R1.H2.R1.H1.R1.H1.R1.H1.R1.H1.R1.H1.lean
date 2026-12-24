import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: closes g 44 = (5, 6) and g 44 = (0, 1) via 11 coupled-chain LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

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
private def U : Fin 49 → ℤ := f49 (f7 (-17860) (-16324) (-15812) (-13508) 1 38720 1) (f7 (-7963) (-11780) 1 (-15607) 66976 0 1) (f7 1 1 (-15492) 67808 (-15108) 68640 1) (f7 1 (-14404) 115776 1 (-7203) (-10500) 50240) (f7 (-17860) 15767 (-17860) (-6184) 34848 (-13060) 1) (f7 116928 (-17860) (-12164) (-9668) 78624 (-17860) 118080) (f7 (-17860) 1 71136 (-9668) (-17860) 129600 (-14436))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 42596 0 62213 0) (f7 60878 39236 29028 26415 29028 38916 62213) (f7 46724 29028 20996 19428 20996 29028 47141) (f7 43236 26180 19428 17860 19428 26180 43077) (f7 47364 29284 20996 19428 20996 29284 47759) (f7 0 39428 29284 26372 29284 39172 0) (f7 0 0 47311 0 47198 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1024 0 256 0) (f7 3072 2240 1536 960 512 192 0) (f7 3136 2304 1600 1024 576 256 64) (f7 3328 2496 1792 1216 768 448 256) (f7 3648 2816 2112 1536 1088 768 576) (f7 0 3264 2560 1984 1536 1216 0) (f7 0 0 3136 0 2112 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 1152 0 2688 0) (f7 (-2922) 960 768 (-427) 512 2496 (-4257)) (f7 704 512 576 768 (-2112) 512 159) (f7 512 320 512 (-6080) (-4096) 2496 671) (f7 (-64) 256 (-2112) (-4096) (-2112) 256 (-458)) (f7 0 1088 1280 1728 256 3264 0) (f7 0 0 2240 0 3264 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-128) 0 (-5537) 0) (f7 (-768) (-320) (-512) (-1707) (-768) 0 0) (f7 (-576) (-768) (-704) (-512) (-3392) 1024 0) (f7 (-768) (-960) (-768) (-320) 256 (-1472) (-609)) (f7 (-960) (-768) (-3392) 0 (-3392) 1792 0) (f7 0 (-192) 0 0 (-1024) 2752 0) (f7 0 0 960 0 (-1178) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-36482) 0 (-31031) 0) (f7 (-36790) (-35255) (-37154) (-38434) (-36941) (-33143) (-31330)) (f7 (-36642) (-39053) (-43127) (-45453) (-42914) (-37261) (-37059)) (f7 (-36919) (-39970) (-45325) (-47650) (-45111) (-38178) (-36761)) (f7 (-37303) (-39330) (-43149) (-45474) (-42935) (-37538) (-37698)) (f7 0 (-37602) (-39565) (-40546) (-39351) (-35554) 0) (f7 0 0 (-37602) 0 (-37276) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2048) 0 0 0) (f7 (-4352) (-4224) (-3840) (-3200) (-2347) (-1451) (-299)) (f7 (-5248) (-5120) (-4736) (-4139) (-3499) (-2603) (-1451)) (f7 (-5888) (-5760) (-5419) (-5035) (-4395) (-3499) (-2347)) (f7 (-6272) (-6187) (-6059) (-5675) (-5035) (-4139) (-2987)) (f7 0 (-6571) (-6443) (-6059) (-5419) (-4523) 0) (f7 0 0 (-6571) 0 (-5547) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 4800 0 2496 0) (f7 10176 7680 5568 3840 2496 1536 960) (f7 9600 7104 4992 3264 1920 960 384) (f7 9408 6912 4800 3072 1728 768 192) (f7 9600 7104 4992 3264 1920 960 384) (f7 0 7680 5568 3840 2496 1536 0) (f7 0 0 6528 0 3456 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1658) 0 14502 0) (f7 (-2222) (-506) (-3727) (-8047) 1280 (-2500) 15153) (f7 (-1732) (-3962) (-9359) (-14724) (-4352) (-6276) 13052) (f7 (-2255) (-5124) (-11802) (-17167) (-6794) (-7439) 13105) (f7 (-2511) (-4356) (-9498) (-14863) (-4490) (-6671) 12296) (f7 0 (-975) (-4260) (-8282) 747 (-3034) 0) (f7 0 0 1585 0 6705 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4006) 0 3535 0) (f7 (-11825) (-10033) (-8102) (-5798) (-2982) 346 4186) (f7 (-12593) (-11174) (-9382) (-7078) (-4262) (-934) 2906) (f7 (-13222) (-11942) (-10150) (-7846) (-5030) (-1702) 2138) (f7 (-13478) (-12198) (-10406) (-8102) (-5286) (-1958) 1882) (f7 0 (-11942) (-10150) (-7846) (-5030) (-1702) 0) (f7 0 0 (-9382) 0 (-4262) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 15862 0 14692 0) (f7 13841 13845 15862 6574 13885 13638 13885) (f7 13817 9876 2354 (-617) 2241 8230 13144) (f7 12994 8413 (-389) (-3360) (-502) 12650 12897) (f7 15824 10237 13848 0 13144 12897 13144) (f7 0 14342 8932 7305 13391 13638 0) (f7 0 0 13848 0 13848 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 4043 0 5653 0) (f7 5739 8086 397 (-1528) 285 4418 4148) (f7 4597 6851 (-6867) 4665 (-6980) 3677 3924) (f7 7345 (-2269) (-9610) (-12581) (-9723) 3429 3677) (f7 6604 5368 (-6250) 3886 (-6362) 3677 3924) (f7 0 4062 113 (-1514) 0 4133 0) (f7 0 0 4627 0 4627 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-576) 0 (-13025) 0) (f7 (-11690) (-3008) (-576) (-555) (-576) (-512) 0) (f7 (-320) (-576) (-64) (-1344) (-64) (-576) (-5729)) (f7 (-832) (-320) (-1344) (-2368) 192 (-320) (-4257)) (f7 (-320) (-832) (-320) 192 (-320) (-832) (-6346)) (f7 0 (-1344) (-832) (-320) (-832) (-2944) 0) (f7 0 0 (-5899) 0 (-320) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 832 0 1856 0) (f7 (-4138) 1344 832 320 832 1344 (-5473)) (f7 1344 832 320 (-3008) (-1216) 832 320) (f7 832 320 (-3008) (-4800) (-3008) 320 832) (f7 512 576 (-1216) 576 (-1216) 576 320) (f7 0 512 576 128 576 1088 0) (f7 0 0 1088 0 1088 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3008) 0 (-11745) 0) (f7 (-10410) (-2368) (-320) (-427) (-320) (-896) (-320)) (f7 0 (-320) 256 (-1600) 0 (-320) (-896)) (f7 (-576) 0 0 0 576 0 (-576)) (f7 (-1152) (-576) 0 576 0 (-576) (-5450)) (f7 0 (-1152) (-576) (-384) (-576) (-832) 0) (f7 0 0 (-1152) 0 (-384) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 960 0 1728 0) (f7 (-3370) 832 576 0 576 1152 1728) (f7 1152 576 (-1856) (-3776) 0 576 (-97)) (f7 576 0 (-3776) (-5696) (-3776) 0 576) (f7 896 320 0 (-3776) (-1856) 320 0) (f7 0 896 320 427 320 896 0) (f7 0 0 (-267) 0 (-154) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 384 0) (f7 0 0 0 0 0 768 384) (f7 0 0 0 0 0 0 1536) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 640 0 640 0) (f7 640 320 (-2935) 320 0 320 640) (f7 320 0 320 0 320 0 320) (f7 0 (-320) 0 320 0 (-320) 0) (f7 (-398) 0 (-7946) 0 (-320) (-640) (-687)) (f7 0 (-47) (-367) (-5198) (-367) (-687) 0) (f7 0 0 (-47) 0 (-47) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-640) 0 (-640) 0) (f7 0 (-320) (-8055) (-10544) (-640) (-960) (-640)) (f7 (-687) (-367) (-14864) (-1007) (-687) (-1007) (-687)) (f7 (-2532) (-687) (-18629) (-687) (-1007) (-687) (-1007)) (f7 (-1327) (-1007) (-1327) (-1007) (-15239) (-1007) (-1327)) (f7 0 (-1327) (-1007) (-10657) (-1007) (-1327) 0) (f7 0 0 (-1327) 0 (-1327) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1408) 0 (-9121) 0) (f7 256 (-448) 256 960 512 (-704) 512) (f7 (-448) 256 960 1664 1216 512 (-192)) (f7 (-2048) 417 0 2368 1728 128 (-1889)) (f7 (-704) 0 (-640) 0 1024 320 (-384)) (f7 0 (-704) 0 (-64) 320 (-384) 0) (f7 0 0 (-64) 0 (-64) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 768 0 (-3873) 0) (f7 (-2538) 384 (-320) (-1771) 0 704 1408) (f7 384 (-320) (-1024) (-6016) (-3840) 0 704) (f7 576 (-1024) (-6016) (-1024) (-6016) (-417) 287) (f7 192 (-896) (-3840) (-6016) (-960) (-256) 448) (f7 0 192 (-896) (-960) (-256) 448 0) (f7 0 0 192 0 448 0 0)
private def a0 : Fin 7 → ℤ := f7 (-2560) (-290) (-33) (-362) (-650) (-979) (-722)
private def a1 : Fin 7 → ℤ := f7 1419 (-29) 1348 1019 730 0 659
private def a2 : Fin 7 → ℤ := f7 143 128 (-169) (-489) (-617) (-489) (-715)
private def b0 : Fin 7 → ℤ := f7 (-14109) (-15671) (-14037) (-14138) (-13924) (-14026) (-13853)
private def b1 : Fin 7 → ℤ := f7 (-83) (-184) (-12) (-113) 101 0 173
private def b2 : Fin 7 → ℤ := f7 128 0 87 72 200 256 384
private def a3 : Fin 7 → ℤ := f7 53 0 (-139) (-277) (-384) (-480) (-619)
private def a4 : Fin 7 → ℤ := f7 192 107 0 (-96) (-235) (-288) (-427)
private def a5 : Fin 7 → ℤ := f7 96 0 (-139) (-192) (-331) (-427) (-533)
private def a6 : Fin 7 → ℤ := f7 533 395 341 203 107 0 (-85)
private def a7 : Fin 7 → ℤ := f7 (-555) (-139) 0 (-96) (-235) (-288) (-427)
private def b3 : Fin 7 → ℤ := f7 (-4016) (-4016) (-4016) (-4016) (-4016) (-1520) (-1520)
private def b4 : Fin 7 → ℤ := f7 (-16986) (-14490) (-14490) (-14490) (-14490) (-14490) (-14490)
private def b5 : Fin 7 → ℤ := f7 6415 6415 6415 6415 6415 6415 6415
private def b6 : Fin 7 → ℤ := f7 (-6415) (-6415) (-6415) (-6415) (-6415) (-6415) (-6415)
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 (-14397) (-12819) (-11242) (-11188) (-11667) (-12648) (-13976)
private def a9 : Fin 7 → ℤ := f7 (-1609) (-32) 21 53 0 53 0
private def a10 : Fin 7 → ℤ := f7 21 75 21 (-32) (-85) (-32) (-85)
private def a11 : Fin 7 → ℤ := f7 (-107) (-160) (-107) (-160) (-213) (-267) (-213)
private def a12 : Fin 7 → ℤ := f7 (-160) 107 53 0 (-53) 0 (-160)
private def b8 : Fin 7 → ℤ := f7 0 0 0 (-1207) 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-2337)
private def a13 : Fin 7 → ℤ := f7 (-275) (-78) 120 0 198 507 275
private def a14 : Fin 7 → ℤ := f7 (-584) (-275) (-507) (-198) 0 (-120) 78
private def a15 : Fin 7 → ℤ := f7 275 584 662 662 406 627 1366
private def b13 : Fin 7 → ℤ := f7 (-4604) (-4658) (-4735) (-4657) (-4867) (-4944) (-4709)
private def b14 : Fin 7 → ℤ := f7 4709 4344 4422 4501 4291 4370 4292
private def b15 : Fin 7 → ℤ := f7 209 157 320 0 235 157 (-2500)
private def a16 : Fin 7 → ℤ := f7 (-11) 0 128 (-373) 267 277 (-1035)
private def a17 : Fin 7 → ℤ := f7 (-139) (-128) (-1440) (-1429) (-1419) (-1408) (-1397)
private def a18 : Fin 7 → ℤ := f7 (-15556) (-15428) (-15418) (-15407) (-15396) (-15386) (-15375)
private def a19 : Fin 7 → ℤ := f7 15172 13306 15311 15076 15332 15460 15471
private def a20 : Fin 7 → ℤ := f7 (-416) (-288) (-395) (-267) (-395) (-245) (-235)
private def a21 : Fin 7 → ℤ := f7 75 85 96 84 (-203) 128 256
private def b16 : Fin 7 → ℤ := f7 0 (-2635) (-2741) (-320) (-7749) (-320) (-15201)
private def b17 : Fin 7 → ℤ := f7 (-1045) (-1152) (-2101) (-939) (-2101) 320 213
private def b18 : Fin 7 → ℤ := f7 0 107 0 (-107) 0 107 0
private def b19 : Fin 7 → ℤ := f7 14607 14714 14820 14714 14607 12922 14607
private def b20 : Fin 7 → ℤ := f7 (-16186) (-15034) (-15140) (-15247) (-15140) (-15034) (-15140)
private def b21 : Fin 7 → ℤ := f7 0 (-107) (-213) (-107) 0 (-107) (-213)
private def a22 : Fin 7 → ℤ := f7 715 459 256 384 0 256 0
private def a23 : Fin 7 → ℤ := f7 (-437) (-640) (-896) (-1024) (-1152) (-896) (-1280)
private def a24 : Fin 7 → ℤ := f7 896 512 640 384 0 256 53
private def b22 : Fin 7 → ℤ := f7 (-15812) (-15684) (-15556) (-15748) (-15556) (-15428) (-18981)
private def b23 : Fin 7 → ℤ := f7 (-3617) (-3425) (-3617) (-3489) (-3361) (-3169) (-3361)
private def b24 : Fin 7 → ℤ := f7 (-256) (-64) (-256) (-128) 0 192 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 13 => m5 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m6 s + a16 (xIdx s) + b16 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => m14 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m17 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m11 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m13 s
  | 38 => a24 (xIdx s) + b24 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m18 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ -64 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 48 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -37730 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 64 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 61 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 17332 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 96 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 80 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -1007 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 2 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 15 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun s => 34 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -371 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 13 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -11218 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 6, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 507 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun _ => 0), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 2 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -13752 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -16010 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun _ => 0), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -18981 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 639253 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1272413 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1911666 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -64 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -37730 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m5 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 61 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 17332 := by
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
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m14 (q 20) - 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -1007 := by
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
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (2 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList xq sx0 15 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (34 * Sx q 7 ^ 2) ≤ -371 := by
    convert chainVal_zero_le_dpList xq sx1 (-371) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (13 * Sx q 7 ^ 2) ≤ -11218 := by
    convert chainVal_zero_le_dpList xq sx2 (-11218) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (80 * Sx q 11 ^ 2) ≤ 507 := by
    convert chainVal_zero_le_dpList xq sx3 507 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq32, Xf_45]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (2 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ -13752 := by
    convert chainVal_zero_le_dpList yq sy0 (-13752) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (0) ≤ -16010 := by
    convert chainVal_zero_le_dpList yq sy1 (-16010) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (80 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_45]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -18981 := by
    convert chainVal_zero_le_dpList yq sy5 (-18981) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 13)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 20)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b18 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a19 (xq 9) + b19 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + (m5 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m6 (q 14) + a16 (xq 14) + b16 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (m14 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m17 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m7 (q 29) + a17 (xq 29) + b17 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m11 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a24 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 61 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 34 * Sx q 7 ^ 2 + 13 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 29648 31184 31696 33944 32056 38720 0) (f7 39288 36424 0 84126 66976 0 0) (f7 0 0 27840 67808 32456 68640 0) (f7 34338 32528 115776 33272 0 36040 50240) (f7 29648 72024 29648 44886 30976 38624 40560) (f7 116928 29648 35288 38376 78624 29648 118080) (f7 29648 1 71136 38416 29648 129600 33008)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 (-4768) 0 13512 0) (f7 12792 (-8200) (-18424) (-21168) (-18424) (-8536) 13232) (f7 (-696) (-18224) (-26512) (-28080) (-26512) (-18424) (-504)) (f7 (-4072) (-21328) (-28080) (-29648) (-28080) (-21328) (-4512)) (f7 (-192) (-18280) (-26512) (-28080) (-26512) (-18424) 0) (f7 0 (-7936) (-18280) (-21280) (-18280) 0 0) (f7 0 0 (-472) (-4880) (-904) 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1024 0 256 0) (f7 3072 2240 1536 960 512 192 0) (f7 3136 2304 1600 1024 576 256 64) (f7 3328 2496 1792 1216 768 448 256) (f7 3648 2816 2112 1536 1088 768 576) (f7 0 3264 2560 1984 1536 0 0) (f7 0 0 3136 2560 2112 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 384 0 (-3760) 0) (f7 0 192 (-240) (-1048) 768 528 (-3480)) (f7 (-192) (-384) (-2808) (-4792) 576 1536 (-400)) (f7 (-384) (-576) (-4792) (-192) 384 (-888) 56) (f7 (-576) (-384) (-192) (-4792) (-2808) (-240) (-904)) (f7 0 192 384 (-936) (-384) 0 0) (f7 0 0 (-432) 424 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 768 0 (-3376) 0) (f7 384 576 384 576 144 912 0) (f7 192 0 (-2424) 384 (-2424) 144 (-16)) (f7 0 (-504) 0 0 (-4408) (-504) 440) (f7 (-192) 0 0 0 (-2424) 144 0) (f7 0 576 0 0 1536 0 0) (f7 0 0 (-48) 1920 384 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 40544 0 46256 0) (f7 41064 42032 40176 38896 40280 42368 46096) (f7 40544 38048 34256 31800 34360 38248 40248) (f7 39992 37224 31896 29440 32000 37224 40328) (f7 39984 38048 34200 31744 34304 38192 39688) (f7 0 39824 38088 37064 38192 0 0) (f7 0 0 39824 40208 40360 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2048) 0 0 0) (f7 (-4352) (-4224) (-3840) (-3200) (-2304) (-1312) (-160)) (f7 (-5248) (-5120) (-4736) (-4096) (-3360) (-2464) (-1312)) (f7 (-5888) (-5760) (-5376) (-4896) (-4256) (-3360) (-2208)) (f7 (-6272) (-6144) (-5920) (-5536) (-4896) (-4000) (-2848)) (f7 0 (-6432) (-6304) (-5920) (-5280) 0 0) (f7 0 0 (-6432) (-6048) (-5408) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 4800 0 2496 0) (f7 10176 7680 5568 3840 2496 1536 960) (f7 9600 7104 4992 3264 1920 960 384) (f7 9408 6912 4800 3072 1728 768 192) (f7 9600 7104 4992 3264 1920 960 384) (f7 0 7680 5568 3840 2496 0 0) (f7 0 0 6528 4800 3456 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 42136 0 58568 0) (f7 43208 44384 38432 36640 43120 55424 59264) (f7 42440 40152 32264 29296 36952 51056 57168) (f7 41856 39296 29872 26904 34560 50000 57216) (f7 41600 39872 31928 28960 36616 50720 56328) (f7 0 43136 37304 35768 41992 0 0) (f7 0 0 45696 45568 50816 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-7496) 0 0 0) (f7 (-15360) (-13568) (-11592) (-9288) (-6472) (-3144) 696) (f7 (-16128) (-14664) (-12872) (-10568) (-7752) (-4424) (-584)) (f7 (-16712) (-15432) (-13640) (-11336) (-8520) (-5192) (-1352)) (f7 (-16968) (-15688) (-13896) (-11592) (-8776) (-5448) (-1608)) (f7 0 (-15432) (-13640) (-11336) (-8520) 0 0) (f7 0 0 (-12872) (-10568) (-7752) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 47874 0 47066 0) (f7 48930 45752 41658 39728 41226 45224 46258) (f7 49692 41434 47268 32298 34972 45450 45652) (f7 48682 40328 32762 46056 32330 39464 45450) (f7 48076 41994 46460 32802 35476 45450 45652) (f7 0 46864 42890 41216 46258 0 0) (f7 0 0 46460 46258 46460 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 5416 0 4024 0) (f7 5536 3294 5416 (-2730) 3800 2766 3800) (f7 7234 (-1024) 4810 3800 3194 2992 3194) (f7 3848 (-2130) 4608 (-12802) (-10128) 2790 2992) (f7 5618 (-464) (-6550) 3800 3194 2992 3194) (f7 0 4406 432 3598 0 0 0) (f7 0 0 4002 3800 4002 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 256 0 (-7656) 0) (f7 (-6936) 3912 3544 3904 3544 1432 (-7376)) (f7 3856 3400 3912 4416 4056 3544 3032) (f7 3344 3856 2832 5904 4368 3856 0) (f7 (-1728) 3400 3912 4424 3856 3544 (-1920)) (f7 0 832 3400 3912 3400 0 0) (f7 0 0 (-1448) 3400 (-1016) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3400) 0 (-8456) 0) (f7 (-7736) (-3032) (-3400) (-4016) (-3400) (-2888) (-2376)) (f7 (-3032) (-3544) (-4880) (-7184) (-4880) (-3400) (-2888)) (f7 (-3344) (-3856) (-7184) (-8976) (-7184) (-3856) (-3344)) (f7 (-3032) (-3544) (-5392) (-5392) (-5392) (-3400) (-3856)) (f7 0 (-3032) (-3544) (-3904) (-3544) 0 0) (f7 0 0 (-3032) (-3504) (-3032) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-984) 0 (-10608) 0) (f7 520 (-56) (-432) (-408) (-432) (-2160) (-432)) (f7 (-248) (-632) (-248) 328 (-504) (-432) (-4752)) (f7 (-824) (-248) (-824) (-2808) 576 (-248) (-3464)) (f7 (-248) (-576) (-248) (-1656) 0 (-432) (-5256)) (f7 0 (-2760) (-576) (-296) (-576) 0 0) (f7 0 0 (-296) (-872) (-296) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 872 0 (-3456) 0) (f7 (-2736) 1008 576 296 576 1152 (-3176)) (f7 1008 432 0 576 248 576 96) (f7 824 0 (-3720) 0 824 248 824) (f7 (-216) 432 0 (-3720) 248 632 56) (f7 0 1008 432 0 432 0 0) (f7 0 0 1008 984 1008 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 8738 0 6928 0) (f7 9461 8991 5223 8485 8738 8485 8738) (f7 9208 5212 8991 8738 0 8738 8207) (f7 9461 9208 (-1870) 8991 (-2358) 8991 8290) (f7 9208 5543 763 (-2169) 275 5367 7979) (f7 0 9208 9461 4130 8738 0 0) (f7 0 0 9208 8955 8991 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-470) 0 (-470) 0) (f7 759 (-2957) (-8049) (-10573) (-8537) (-723) (-470)) (f7 0 (-7675) 0 (-470) (-723) (-470) (-723)) (f7 (-253) (-8060) (-16624) (-20324) (-470) (-9036) (-976)) (f7 0 (-7343) (-14427) (-253) (-14915) (-470) (-723)) (f7 0 0 (-253) 0 (-253) 0 0) (f7 0 0 0 (-253) (-56) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-976) 0 (-7352) 0) (f7 1680 1480 776 544 1208 (-184) (-7072)) (f7 (-2072) 1272 1480 (-1472) 1912 1208 704) (f7 (-1672) 704 (-1472) 1344 2616 704 (-1232)) (f7 (-2576) 632 (-64) (-1472) (-64) 968 264) (f7 0 (-72) 632 656 968 0 0) (f7 0 0 656 (-864) 656 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 48 0 (-3256) 0) (f7 440 (-264) (-968) (-2272) (-632) 72 0) (f7 (-264) (-1208) (-1912) (-6592) 64 (-632) 0) (f7 0 (-1912) (-2616) (-1912) (-776) (-704) 0) (f7 (-704) (-1208) (-1912) (-6592) (-4416) (-1272) (-976)) (f7 0 (-504) (-1208) (-2160) (-776) 0 0) (f7 0 0 (-504) 160 (-72) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-106) 0 422 (-8) (-82) (-1376) 446
private def a1 : Fin 7 → ℤ := f7 (-1792) (-1686) (-1264) (-1694) (-1768) (-3062) (-1240)
private def a2 : Fin 7 → ℤ := f7 (-104) (-112) 0 (-496) (-504) (-376) 8
private def b0 : Fin 7 → ℤ := f7 (-1402) (-432) (-34) 0 398 432 830
private def b1 : Fin 7 → ℤ := f7 (-1208) (-1174) (-776) (-742) (-344) (-310) 88
private def b2 : Fin 7 → ℤ := f7 128 0 (-104) 432 560 336 568
private def a3 : Fin 7 → ℤ := f7 (-384) 0 1152 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 80 0 (-32) 80 80 80 80
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 (-5272) 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 52296 50712 49576 48600 48008 47688 47640
private def b4 : Fin 7 → ℤ := f7 30424 30512 30488 30576 30488 30576 30552
private def b5 : Fin 7 → ℤ := f7 (-504) (-416) (-504) (-416) (-440) (-352) (-264)
private def b6 : Fin 7 → ℤ := f7 112 24 0 88 176 152 176
private def b7 : Fin 7 → ℤ := f7 (-2672) 24 0 88 0 88 (-176)
private def a8 : Fin 7 → ℤ := f7 (-1728) 0 1544 1488 1040 1376 (-952)
private def a9 : Fin 7 → ℤ := f7 (-2288) (-112) (-168) (-224) (-280) (-336) (-392)
private def a10 : Fin 7 → ℤ := f7 336 280 (-1248) 168 112 56 0
private def a11 : Fin 7 → ℤ := f7 224 168 112 56 0 (-56) (-112)
private def a12 : Fin 7 → ℤ := f7 112 56 0 (-56) (-112) (-168) (-224)
private def b8 : Fin 7 → ℤ := f7 41400 41400 41400 40416 41400 41400 41400
private def b9 : Fin 7 → ℤ := f7 0 2608 2608 2608 2608 2608 312
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 551 220 275 (-55) 0 (-330) (-275)
private def a14 : Fin 7 → ℤ := f7 51782 51837 51507 49972 51231 51286 50956
private def a15 : Fin 7 → ℤ := f7 (-52831) (-51231) (-51495) (-51239) (-51439) (-51119) (-50799)
private def b13 : Fin 7 → ℤ := f7 (-564) (-320) (-77) 167 411 0 244
private def b14 : Fin 7 → ℤ := f7 (-77) (-488) (-244) 0 244 488 732
private def b15 : Fin 7 → ℤ := f7 (-411) (-167) (-15) (-335) (-91) 33 397
private def a16 : Fin 7 → ℤ := f7 3320 2656 3376 2824 3712 3640 0
private def a17 : Fin 7 → ℤ := f7 (-3840) (-3712) (-7352) (-7424) (-7296) (-7168) (-7240)
private def a18 : Fin 7 → ℤ := f7 (-192) 16 (-56) 72 (-56) 128 256
private def a19 : Fin 7 → ℤ := f7 96 (-1856) 152 80 208 88 544
private def a20 : Fin 7 → ℤ := f7 (-1248) (-1040) (-1112) (-984) (-1056) (-928) (-800)
private def a21 : Fin 7 → ℤ := f7 496 424 552 480 160 736 944
private def b16 : Fin 7 → ℤ := f7 0 (-2744) (-104) (-80) (-4792) (-13448) (-14920)
private def b17 : Fin 7 → ℤ := f7 (-288) (-264) (-184) (-160) (-80) 0 (-128)
private def b18 : Fin 7 → ℤ := f7 0 80 (-48) (-24) 0 80 (-3136)
private def b19 : Fin 7 → ℤ := f7 0 24 104 128 0 24 104
private def b20 : Fin 7 → ℤ := f7 (-160) (-80) (-208) (-184) (-160) (-80) (-208)
private def b21 : Fin 7 → ℤ := f7 0 (-464) (-280) (-24) 0 (-128) (-184)
private def a22 : Fin 7 → ℤ := f7 32176 32048 31720 32104 32032 32160 32032
private def a23 : Fin 7 → ℤ := f7 36232 36616 36288 36160 36288 36216 36344
private def a24 : Fin 7 → ℤ := f7 (-112) 16 (-312) (-440) (-768) (-384) 0
private def b22 : Fin 7 → ℤ := f7 (-3552) 104 232 0 232 304 128
private def b23 : Fin 7 → ℤ := f7 (-200) (-376) (-304) (-72) (-304) (-176) 0
private def b24 : Fin 7 → ℤ := f7 72 (-104) (-184) 200 (-32) 96 272
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 13 => m5 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m6 s + a16 (xIdx s) + b16 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m14 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m16 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 33 => m11 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b21 (yIdx s)
  | 37 => m13 s
  | 38 => a24 (xIdx s) + b24 (yIdx s)
  | 43 => m15 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m17 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 40 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ -64 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 48 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 39696 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 64 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 40576 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 50 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 49286 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 63 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 8490 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 13 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -1366 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 96 * s ^ 2), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -304 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 14 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1432 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun s => 16 * s ^ 2), (10, a15, 4, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 287 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a16, 4, fun _ => 0), (29, a17, 0, fun _ => 0), (4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 68336 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 13 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 450 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 34 * s ^ 2), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 22 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 78064 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 44008 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 4, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b16, 6, fun _ => 0), (29, b17, 0, fun _ => 0), (4, b18, 0, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 128 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1987415 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -486016 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq32 : q 32 = 40) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1501399 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -64 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 39696 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m5 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 40576 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 50 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 49286 := by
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
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 63 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 8490 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (13 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -1366 := by
    convert chainVal_zero_le_dpList xq sx0 (-1366) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (96 * Sx q 21 ^ 2) ≤ -304 := by
    convert chainVal_zero_le_dpList xq sx1 (-304) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (14 * Sx q 7 ^ 2) ≤ 1432 := by
    convert chainVal_zero_le_dpList xq sx2 1432 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) - (16 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 287 := by
    convert chainVal_zero_le_dpList xq sx3 287 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq32, Xf_40]; ring
  have hcx_4 : (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 68336 := by
    convert chainVal_zero_le_dpList xq sx5 68336 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (13 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 450 := by
    convert chainVal_zero_le_dpList yq sy0 450 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (34 * Sy q 21 ^ 2 + 22 * Sy q 7 ^ 2) ≤ 78064 := by
    convert chainVal_zero_le_dpList yq sy1 78064 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ 44008 := by
    convert chainVal_zero_le_dpList yq sy2 44008 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) - (80 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq32, Yf_40]; ring
  have hcy_4 : (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 128 := by
    convert chainVal_zero_le_dpList yq sy5 128 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 13)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10)) + (a16 (xq 14) + a17 (xq 29) + a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10)) + (b16 (yq 14) + b17 (yq 29) + b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a18 (xq 4) + b18 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a19 (xq 9) + b19 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + (m5 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m6 (q 14) + a16 (xq 14) + b16 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m14 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m16 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m7 (q 29) + a17 (xq 29) + b17 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + 0 + (m11 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a21 (xq 34) + b6 (yq 34) + b11 (yq 34) + b21 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a24 (xq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + (m15 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 50 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 63 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 13 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 96 * Sx q 21 ^ 2 + 14 * Sx q 7 ^ 2 + 16 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 13 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 34 * Sy q 21 ^ 2 + 22 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 21), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-14393) (-11321) (-10297) (-5901) 0 77440 (-8320)) (f7 3951 (-1789) 1 (-7749) 133952 (-9256) 1) (f7 1 1 (-10024) 135616 (-10040) 137280 0) (f7 3032 (-7283) 231552 (-9249) 610 (-1180) 100480) (f7 (-14393) (-1) (-14393) 8802 5140 (-4636) 8255) (f7 233856 (-14393) (-2060) 1 157248 (-14393) 236160) (f7 (-14393) 26774 142272 1211 (-14393) 259200 (-7604))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 64633 0 102010 0) (f7 99950 57913 37025 31092 36941 57088 100999) (f7 73234 37025 20665 17529 20665 36941 73430) (f7 65441 31291 17529 14393 17529 31033 65117) (f7 73520 37241 20665 17529 20665 37157 73629) (f7 0 57945 37241 31232 37157 57305 0) (f7 0 0 73496 64774 73349 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 69758 0 68222 0) (f7 73854 72190 70782 69630 68734 68094 67710) (f7 73982 72318 70910 69758 68862 68222 67838) (f7 74366 72702 71294 70142 69246 68606 68222) (f7 75006 73342 71934 70782 69886 69246 68862) (f7 0 74238 72830 71678 70782 70142 0) (f7 0 0 73982 72830 71934 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 1092 0 (-7868) 0) (f7 285 708 324 708 1860 3780 6468) (f7 669 285 (-4667) (-8635) (-4667) 369 (-600)) (f7 285 (-99) (-8635) (-12603) 1860 (-827) 6468) (f7 (-99) 285 (-4667) (-8635) (-4667) 153 7620) (f7 0 1437 69 (-1026) 153 6852 0) (f7 0 0 3741 952 6813 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 483 0 (-8477) 0) (f7 (-1860) 99 (-285) 99 1251 924 0) (f7 60 (-324) (-5276) (-9244) (-5276) (-240) 0) (f7 (-324) (-708) (-9244) 99 (-9244) 3171 0) (f7 (-708) (-324) (-5276) (-9244) (-5276) (-456) (-1408)) (f7 0 828 1212 0 (-456) 708 0) (f7 0 0 (-1275) 3555 (-1128) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 16022 0 20118 0) (f7 8932 11014 7728 5707 9518 15295 19483) (f7 7790 4045 (-3770) (-8588) (-2064) 7585 9831) (f7 7618 1814 (-8599) (-13417) (-6893) 5528 10179) (f7 7574 3899 (-3700) (-8518) (-1994) 7439 9702) (f7 0 6939 3468 1523 5258 11035 0) (f7 0 0 6939 7707 8792 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-10779) 0 (-6683) 0) (f7 (-15387) (-15131) (-14363) (-13083) (-11414) (-9622) (-7318)) (f7 (-17179) (-16923) (-16155) (-14998) (-13718) (-11926) (-9622)) (f7 (-18459) (-18203) (-17558) (-16790) (-15510) (-13718) (-11414)) (f7 (-19227) (-19094) (-18838) (-18070) (-16790) (-14998) (-12694)) (f7 0 (-19862) (-19606) (-18838) (-17558) (-15766) 0) (f7 0 0 (-19862) (-19094) (-17814) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 9600 0 4992 0) (f7 20352 15360 11136 7680 4992 3072 1920) (f7 19200 14208 9984 6528 3840 1920 768) (f7 18816 13824 9600 6144 3456 1536 384) (f7 19200 14208 9984 6528 3840 1920 768) (f7 0 15360 11136 7680 4992 3072 0) (f7 0 0 13056 9600 6912 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 16364 0 16364 0) (f7 16364 15397 6700 3365 (-8938) 14744 16364) (f7 16364 9570 (-3656) (-9788) (-19378) 8176 16277) (f7 15489 6636 (-9188) (-15320) (-24910) 5416 15922) (f7 16364 9640 (-3370) (-9502) (-19092) 8246 16364) (f7 0 16364 7482 4223 (-8156) 15526 0) (f7 0 0 16364 15818 789 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 558 0) (f7 5592 1308 (-8819) (-11995) (-8882) 388 775) (f7 6591 3877 1938 775 (-388) (-8642) (-388)) (f7 2668 (-9502) 775 (-32729) (-26903) (-11435) (-775)) (f7 3489 1551 388 (-26966) (-21139) (-775) (-388)) (f7 0 1163 (-9149) (-388) (-9212) (-388) 0) (f7 0 0 388 0 388 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 16126 0 13537 0) (f7 17558 18840 16126 (-29) 13025 12637 13025) (f7 15825 5714 14963 13025 (-9089) 11474 11862) (f7 14918 14963 13800 (-20480) (-14653) 11086 11474) (f7 15738 5697 (-8743) (-14716) 11862 4319 11862) (f7 0 13412 12249 0 3038 12637 0) (f7 0 0 12637 12249 12637 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-7953) 0 (-24593) 0) (f7 (-22533) (-6417) (-1080) (-285) (-996) (-5592) (-996)) (f7 (-11369) (-1080) (-272) (-2320) (-272) (-996) (-11565)) (f7 0 (-484) 540 (-4368) 540 (-272) (-8436)) (f7 (-11655) (-1296) (-272) (-2320) (-272) (-1212) (-11764)) (f7 0 (-6448) (-1296) (-425) (-1212) (-2236) 0) (f7 0 0 (-11631) (-8093) (-11484) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 483 0 3344 0) (f7 (-7953) 2236 1212 425 1296 2320 0) (f7 (-1397) 1212 (-2588) 1296 272 1296 0) (f7 (-324) 272 (-6172) 484 (-6172) 484 0) (f7 (-1683) 996 272 1296 (-2588) 1080 0) (f7 0 2020 996 285 1080 2104 0) (f7 0 0 (-1659) 343 (-1512) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-5633) 0 (-21249) 0) (f7 (-19189) (-4353) 216 1081 300 (-852) 300) (f7 (-8793) 216 1068 0 1452 300 1452) (f7 (-84) 1068 2220 0 1408 768 596) (f7 (-1152) 0 1152 0 256 84 (-9188)) (f7 0 (-1152) 0 569 84 (-3744) 0) (f7 0 0 (-9055) (-5773) 569 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 583 0 (-9261) 0) (f7 (-7201) (-45) (-84) (-569) 0 1152 (-8250)) (f7 556 (-84) (-256) 0 (-4652) 0 1152) (f7 (-596) (-768) (-8492) (-12332) (-2220) (-1068) 84) (f7 (-1452) (-300) (-1452) (-8492) (-1068) (-216) 936) (f7 0 852 (-300) (-1081) (-216) 936 0) (f7 0 0 852 71 936 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 9149 0 4821 0) (f7 10087 9447 9149 (-335) 1751 8509 9149) (f7 8509 2346 8509 9149 (-6808) 9149 8509) (f7 7869 8509 (-12479) 8509 (-12626) (-763) 9149) (f7 8509 7869 8509 9149 8509 7869 7229) (f7 0 8509 8378 0 2010 7229 0) (f7 0 0 9018 9658 9789 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2262) 0 131 0) (f7 1920 (-6096) (-640) (-19172) 131 (-5418) 640) (f7 0 640 0 (-35113) (-28473) 640 (-1295)) (f7 (-640) (-18597) 640 0 640 0 640) (f7 0 (-14371) 0 (-34557) 0 (-298) (-938)) (f7 0 0 (-13774) 0 (-13837) (-938) 0) (f7 0 0 0 (-640) 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1408) 0 (-17350) 0) (f7 19 (-3014) 19 0 659 (-749) 659) (f7 (-41) 19 (-1477) (-1408) 0 103 (-6626)) (f7 (-1449) (-41) 1408 (-7109) 1408 59 (-4265)) (f7 (-6716) (-197) 0 (-4293) (-1477) (-113) (-6825)) (f7 0 (-1605) (-197) (-140) (-113) (-2405) 0) (f7 0 0 (-140) (-3922) (-140) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 1548 0 (-5876) 0) (f7 (-3816) 780 (-795) 140 197 1605 3013) (f7 436 113 (-6899) 1408 0 197 1605) (f7 741 (-2549) (-11251) 0 (-11251) (-2291) 1449) (f7 749 (-103) 0 1408 (-6899) (-19) 41) (f7 0 749 (-659) 0 (-927) 1389 0) (f7 0 0 749 1408 1389 0 0)
private def a0 : Fin 7 → ℤ := f7 18072 17209 18101 17522 17902 17323 17932
private def a1 : Fin 7 → ℤ := f7 (-315) (-894) (-285) (-865) (-484) (-1064) (-455)
private def a2 : Fin 7 → ℤ := f7 965 256 0 49 (-199) 57 825
private def b0 : Fin 7 → ℤ := f7 (-2111) (-2191) 985 815 1132 0 1657
private def b1 : Fin 7 → ℤ := f7 (-4775) (-4855) (-1679) (-1850) (-1532) (-3393) (-1008)
private def b2 : Fin 7 → ℤ := f7 256 0 (-831) 147 (-684) 1171 580
private def a3 : Fin 7 → ℤ := f7 (-768) 0 (-271) (-469) 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-115) (-115) 0 0 0 0 (-4038)
private def a5 : Fin 7 → ℤ := f7 (-390) (-3102) 0 0 0 (-2987) 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-3461) 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 25177 23780 22637 21748 21113 20731 20604
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 (-8004) 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 11222 11407 11107 11292 10908 11076 10692
private def a9 : Fin 7 → ℤ := f7 345 530 230 314 14 199 (-185)
private def a10 : Fin 7 → ℤ := f7 415 600 216 (-168) 0 (-384) (-199)
private def a11 : Fin 7 → ℤ := f7 (-269) (-653) (-468) (-768) (-684) (-984) (-799)
private def a12 : Fin 7 → ℤ := f7 (-1152) 0 (-300) (-216) (-516) (-331) (-3019)
private def b8 : Fin 7 → ℤ := f7 (-639) (-454) (-269) (-454) (-269) (-370) (-185)
private def b9 : Fin 7 → ℤ := f7 0 185 0 185 84 269 84
private def b10 : Fin 7 → ℤ := f7 (-639) (-538) (-639) (-454) (-269) (-84) 101
private def b11 : Fin 7 → ℤ := f7 0 (-185) 0 (-101) 0 (-101) 84
private def b12 : Fin 7 → ℤ := f7 (-185) 0 (-185) 0 (-101) 84 (-101)
private def a13 : Fin 7 → ℤ := f7 47 259 (-442) 0 212 (-216) (-856)
private def a14 : Fin 7 → ℤ := f7 1412 1624 984 556 428 0 211
private def a15 : Fin 7 → ℤ := f7 (-809) (-1237) (-1068) (-856) (-1284) (-1412) (-2052)
private def a16 : Fin 7 → ℤ := f7 1412 772 74 216 (-212) 0 169
private def b13 : Fin 7 → ℤ := f7 787 599 430 0 577 746 1018
private def b14 : Fin 7 → ℤ := f7 357 169 0 (-125) 147 316 588
private def b15 : Fin 7 → ℤ := f7 0 272 441 713 525 356 231
private def b16 : Fin 7 → ℤ := f7 (-1007) (-1132) (-1364) (-1489) (-1217) (-1048) (-776)
private def a17 : Fin 7 → ℤ := f7 (-423) 998 642 286 356 0 (-17)
private def a18 : Fin 7 → ℤ := f7 356 0 (-356) (-373) (-642) (-659) (-1015)
private def a19 : Fin 7 → ℤ := f7 (-204) 70 (-35) 0 (-35) (-70) (-699)
private def a20 : Fin 7 → ℤ := f7 (-8140) (-4282) (-425) (-460) (-495) (-239) 35
private def a21 : Fin 7 → ℤ := f7 (-274) 0 (-35) (-70) (-278) (-140) (-105)
private def a22 : Fin 7 → ℤ := f7 35 0 (-35) (-70) (-105) 151 425
private def b17 : Fin 7 → ℤ := f7 0 (-2117) 397 641 16119 (-639) (-109)
private def b18 : Fin 7 → ℤ := f7 (-17830) (-16119) (-13605) (-15722) (-5284) 0 2514
private def b19 : Fin 7 → ℤ := f7 (-9706) (-9531) (-9750) (-9402) (-9750) (-9273) (-10409)
private def b20 : Fin 7 → ℤ := f7 (-599) (-645) (-470) (-516) (-2176) (-4101) (-2835)
private def b21 : Fin 7 → ℤ := f7 (-7162) (-212) (-258) (-83) (-129) 46 0
private def b22 : Fin 7 → ℤ := f7 295 39 295 599 553 728 682
private def a23 : Fin 7 → ℤ := f7 354 (-76) (-294) 0 (-218) (-81) (-6558)
private def a24 : Fin 7 → ℤ := f7 (-3366) (-3072) (-3345) (-3720) (-3426) (-3288) (-3506)
private def a25 : Fin 7 → ℤ := f7 3212 2994 2554 2859 2641 2778 3072
private def b23 : Fin 7 → ℤ := f7 (-7225) (-275) (-138) 0 179 316 454
private def b24 : Fin 7 → ℤ := f7 454 591 729 907 1045 1182 778
private def b25 : Fin 7 → ℤ := f7 (-907) (-770) (-1222) (-454) (-947) (-179) 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 13 => m5 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m6 s + a17 (xIdx s) + b17 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m14 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m16 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m7 s + a18 (xIdx s) + b18 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a16 (xIdx s) + b16 (yIdx s)
  | 33 => m11 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 37 => m13 s
  | 38 => a25 (xIdx s) + b25 (yIdx s)
  | 43 => m15 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m17 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (!(i.val == 32 && s.val == 40)) && (!(i.val == 32 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((4 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 67582 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 96 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 96 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 16364 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 96 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 11548 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 160 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 8509 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 31 * s ^ 2), (7, a2, 0, fun s => 64 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 17326 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 192 * s ^ 2), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -768 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 96 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 11107 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 0, fun _ => 0), (32, a16, 0, fun s => 160 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 768 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, 4, fun _ => 0), (29, a18, 0, fun s => 51 * s ^ 2), (4, a19, 0, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 64 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 712 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 192 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -293 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 31 * s ^ 2), (7, b2, 2, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 1 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 31 * s ^ 2), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 20713 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun s => 46 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun _ => 0), (32, b16, 0, fun s => 160 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 599 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b17, 6, fun _ => 0), (29, b18, 0, fun s => 128 * s ^ 2), (4, b19, 0, fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 64 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -11579 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 192 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 454 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1695375 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1822378 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hne_32_40 : q 32 ≠ 40) (hne_32_45 : q 32 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 32 && (q i).val == 40)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 40) = false := beq_false_of_ne (fun e => hne_32_40 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 32 && (q i).val == 45)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 45) = false := beq_false_of_ne (fun e => hne_32_45 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3517753 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 67582 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m5 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 16364 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 96 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 11548 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 160 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 8509 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (31 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ 17326 := by
    convert chainVal_zero_le_dpList xq sx0 17326 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (192 * Sx q 21 ^ 2) ≤ -768 := by
    convert chainVal_zero_le_dpList xq sx1 (-768) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ 11107 := by
    convert chainVal_zero_le_dpList xq sx2 11107 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) - (160 * Sx q 11 ^ 2) ≤ 768 := by
    convert chainVal_zero_le_dpList xq sx3 768 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11]; ring
  have hcx_4 : (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (51 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2) ≤ 712 := by
    convert chainVal_zero_le_dpList xq sx4 712 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -293 := by
    convert chainVal_zero_le_dpList xq sx5 (-293) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (31 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy0 1 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (31 * Sy q 21 ^ 2) ≤ 20713 := by
    convert chainVal_zero_le_dpList yq sy1 20713 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (46 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) - (160 * Sy q 11 ^ 2) ≤ 599 := by
    convert chainVal_zero_le_dpList yq sy3 599 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2) ≤ -11579 := by
    convert chainVal_zero_le_dpList yq sy4 (-11579) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 454 := by
    convert chainVal_zero_le_dpList yq sy5 454 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 13)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) + (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) + (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a19 (xq 4) + b19 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a20 (xq 9) + b20 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + (m5 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m6 (q 14) + a17 (xq 14) + b17 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m14 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m16 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m7 (q 29) + a18 (xq 29) + b18 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a16 (xq 32) + b16 (yq 32)) + (m11 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a22 (xq 34) + b6 (yq 34) + b11 (yq 34) + b22 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a25 (xq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + (m15 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 96 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 160 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 31 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 192 * Sx q 21 ^ 2 + 96 * Sx q 7 ^ 2 + 160 * Sx q 11 ^ 2 + 51 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 31 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 31 * Sy q 21 ^ 2 + 46 * Sy q 7 ^ 2 + 160 * Sy q 11 ^ 2 + 128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 640 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 21)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-25993) (-13705) (-9609) 8621 (-22424) 247808 1) (f7 69385 50788 1 (-2048) 535808 19246 1) (f7 1 64143 (-8274) 542464 (-3145) 549120 1) (f7 82107 (-3072) 926208 (-5276) 0 2295 401920) (f7 (-25993) 0 (-25993) 105277 48110 14336 0) (f7 935424 (-25993) 19447 41783 628992 (-25993) 944640) (f7 (-25993) 153289 569088 42606 (-25993) 1036800 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 226451 256915 375659 0) (f7 361745 199251 115539 94675 115539 0 374906) (f7 257289 115539 51081 38537 51081 115539 259593) (f7 229203 92553 38537 25993 38537 92553 227081) (f7 259904 116480 51081 38537 51081 116480 262208) (f7 0 197952 116480 93184 116480 197952 0) (f7 0 0 260891 227008 259934 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 350937 348377 346841 0) (f7 365273 359641 355033 351449 348889 0 346841) (f7 366809 361177 356569 352985 350425 348889 348377) (f7 369369 363737 359129 355545 352985 351449 350937) (f7 372953 367321 362713 359129 356569 355033 354521) (f7 0 371929 367321 363737 361177 359641 0) (f7 0 0 372953 369369 366809 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-21495) (-16887) (-9207) 0) (f7 (-27319) (-22711) (-24247) (-22711) (-18103) 0 329) (f7 (-22711) (-24247) (-45037) (-60909) (-45037) (-24247) 0) (f7 (-24247) (-25783) (-60909) (-21504) (-60909) (-29677) 1536) (f7 (-25783) (-24247) (-22711) (-18103) (-45037) (-25188) 0) (f7 0 (-19639) (-25188) (-13495) (-25188) (-21412) 0) (f7 0 0 (-10423) (-22052) (-26562) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 27319 31927 (-8546) 0) (f7 5368 25783 24247 25783 30391 0 48823) (f7 24576 24247 3456 (-12416) 28855 36535 22272) (f7 24247 22711 24247 (-28288) 30391 18816 48823) (f7 23031 24247 25783 30391 3456 23305 19657) (f7 0 27081 23305 34999 23305 27081 0) (f7 0 0 20974 26441 21932 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 94912 97051 111296 0) (f7 56605 58203 45019 35072 46811 0 107355) (f7 64064 44919 12480 (-5787) 14272 59332 88795) (f7 59986 35739 (-7141) (-25408) (-5349) 50153 89143) (f7 61120 43648 12151 (-6117) 13943 58062 85851) (f7 0 57179 41755 34240 43547 71593 0) (f7 0 0 57179 60251 59929 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-72539) (-65371) (-56155) 0) (f7 (-90971) (-89947) (-86875) (-81755) (-76480) 0 (-60096)) (f7 (-98139) (-97115) (-94043) (-90816) (-85696) (-78528) (-69312)) (f7 (-103259) (-102235) (-101056) (-97984) (-92864) (-85696) (-76480)) (f7 (-106331) (-107200) (-106176) (-103104) (-97984) (-90816) (-81600)) (f7 0 (-110272) (-109248) (-106176) (-101056) (-93888) 0) (f7 0 0 (-110272) (-107200) (-102080) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 91777 94239 100536 0) (f7 100536 89517 67483 54464 66526 0 100536) (f7 100536 68773 27485 6145 26527 68773 96111) (f7 100536 63672 11942 (-9398) 10984 63672 100536) (f7 100536 70447 30099 8760 29142 70447 96111) (f7 0 100536 76262 65674 75304 100536 0) (f7 0 0 100536 100536 100536 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 35552 50703 41107 0) (f7 77974 29269 54835 46847 (-1602) 0 35032) (f7 40454 (-2087) (-51256) 39409 (-52213) 3239 35277) (f7 34100 (-13542) (-73152) 33624 0 (-8216) 33349) (f7 40454 (-414) 37480 (-71909) (-49599) 31695 35277) (f7 0 32154 0 33624 31695 37480 0) (f7 0 0 37480 35552 37480 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1928) 2462 3627 0) (f7 42147 28649 (-32096) 9366 (-33053) 0 3582) (f7 2974 (-30384) (-88736) (-112004) (-89694) (-4132) (-2203)) (f7 21211 11570 3582 (-2203) (-111590) (-45696) (-4132)) (f7 15426 5785 0 (-109389) (-87079) (-4132) (-2203)) (f7 0 3857 (-37480) (-49996) (-4132) 1653 0) (f7 0 0 0 (-1928) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-31552) (-41280) (-97816) 0) (f7 (-83903) (-25088) (-3584) 0 (-3584) 0 (-3584)) (f7 (-41655) (-3584) 512 (-9527) (-1335) (-3584) (-43959)) (f7 (-34304) (-631) 3465 7561 (-9527) (-631) (-32183)) (f7 (-44269) (-4525) (-1335) 3465 (-429) (-4525) (-46573)) (f7 0 (-23789) (-4525) (-429) (-4525) (-23789) 0) (f7 0 0 (-45257) (-32109) (-44299) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 1133 8621 (-40555) 0) (f7 (-26641) 8621 4525 429 4525 0 (-39802)) (f7 (-2825) 4525 (-11657) (-25993) 631 4525 8621) (f7 (-1619) 631 (-25993) (-40329) (-3465) 631 4727) (f7 7680 3584 (-11657) (-3465) (-512) 3584 (-7744)) (f7 0 7680 3584 0 3584 7680 0) (f7 0 0 (-6427) 4096 7680 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-9097) (-36169) (-89634) 0) (f7 (-75720) (-22025) (-3593) (-4489) (-3593) 0 (-3593)) (f7 (-36544) (-3593) (-4416) 119 (-2304) (-3593) (-2304)) (f7 (-30217) 0 (-4608) 0 2304 (-2304) (-28096)) (f7 (-39159) (-4535) 0 0 73 (-4535) (-2304)) (f7 0 73 (-4535) (-631) (-4535) (-9143) 0) (f7 0 0 (-40146) (-28023) (-39188) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 5239 9143 (-32354) 0) (f7 6912 9143 4535 (-2505) 4535 0 (-31601)) (f7 2304 4535 (-14720) (-30080) (-14720) 4535 9143) (f7 6912 2304 (-2304) (-45440) 4608 0 4608) (f7 2304 3593 2304 (-30080) (-14720) 3593 8201) (f7 0 8201 3593 4489 3593 8201 0) (f7 0 0 8201 9097 8201 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 27648 12288 3072 0) (f7 113664 79872 52224 30720 15360 0 3072) (f7 122880 89088 61440 39936 24576 15360 12288) (f7 138240 104448 76800 55296 39936 30720 27648) (f7 159744 125952 98304 76800 61440 52224 49152) (f7 0 153600 125952 104448 89088 79872 0) (f7 0 0 159744 138240 122880 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 2402 0 2402 0) (f7 2402 0 2402 4803 2402 0 2402) (f7 0 2402 (-65662) 2402 (-63763) (-2402) 0) (f7 2402 0 2402 (-107257) 2402 0 (-2402)) (f7 0 2402 (-66142) 2402 4803 (-2402) (-4803)) (f7 0 4803 2402 4803 2402 (-4803) 0) (f7 0 0 4803 2402 4803 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-2402) 0 0) (f7 9607 (-25956) 0 (-82581) (-63309) 0 0) (f7 7205 0 (-115967) 0 2402 0 2402) (f7 4803 2402 0 (-170188) 0 2402 0) (f7 2402 4803 2402 0 2402 0 2402) (f7 0 2402 (-59192) (-77091) 0 2402 0) (f7 0 0 2402 0 2402 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2003) 941 (-63083) 0) (f7 (-49169) (-5715) 6573 3629 6573 0 0) (f7 (-16137) 6573 12205 17837 (-393) 6573 0) (f7 (-11859) 5751 17837 (-22921) 17837 5751 119) (f7 (-18752) 8311 11264 16896 11264 5632 0) (f7 0 (-4416) 5632 5120 5632 0 0) (f7 0 0 (-19739) (-512) (-18782) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 512 0 (-28888) 0) (f7 5632 0 (-5632) (-17472) (-5632) 0 2953) (f7 0 (-6573) (-33783) (-51191) (-33783) (-8311) (-2679)) (f7 (-119) (-15351) (-51191) (-68599) (-51191) (-12205) (-119)) (f7 (-941) (-6573) (-12205) (-51191) (-33783) (-6573) (-5293)) (f7 0 (-941) (-6573) (-12205) (-6573) (-941) 0) (f7 0 0 (-941) 2003 (-941) 0 0)
private def a0 : Fin 7 → ℤ := f7 1651 (-1029) 2680 0 65 (-2615) 1094
private def a1 : Fin 7 → ℤ := f7 (-2003) (-10712) (-974) (-3654) (-3589) (-6268) (-2560)
private def a2 : Fin 7 → ℤ := f7 (-71) (-2889) 0 (-1591) (-2615) (-1591) (-628)
private def b0 : Fin 7 → ℤ := f7 6635 5326 7592 6284 8550 0 9508
private def b1 : Fin 7 → ℤ := f7 6635 (-3857) 7592 6284 8550 0 9508
private def b2 : Fin 7 → ℤ := f7 (-16914) (-17938) (-16914) (-16980) (-16468) (-15065) (-16091)
private def a3 : Fin 7 → ℤ := f7 109976 110136 110136 110136 110136 110136 110136
private def a4 : Fin 7 → ℤ := f7 621 781 941 1101 1101 1101 1101
private def a5 : Fin 7 → ℤ := f7 (-18568) (-18408) 0 0 (-1079) (-13033) 0
private def a6 : Fin 7 → ℤ := f7 67447 67447 67447 67447 67447 67447 67447
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 (-593) 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 92740 84589 79351 77815 77815 81321 89001
private def a9 : Fin 7 → ℤ := f7 1536 160 0 (-471) (-1101) (-1101) (-18445)
private def a10 : Fin 7 → ℤ := f7 1101 1101 (-435) (-17779) (-17779) (-19315) (-20416)
private def a11 : Fin 7 → ℤ := f7 0 (-1536) (-1536) (-2167) (-2637) (-4173) (-4173)
private def a12 : Fin 7 → ℤ := f7 (-1971) 2637 941 631 0 0 (-4608)
private def b8 : Fin 7 → ℤ := f7 75264 55296 38400 24576 13824 6144 1536
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 2788 842 0 (-842) 481 (-1598) (-3999)
private def a14 : Fin 7 → ℤ := f7 (-1059) 264 (-2138) (-4216) (-10015) (-3735) (-4578)
private def a15 : Fin 7 → ℤ := f7 (-4554) (-1491) 55 256 (-887) 0 (-2560)
private def a16 : Fin 7 → ℤ := f7 4736 (-1097) 256 1143 (-2359) 201 1747
private def b13 : Fin 7 → ℤ := f7 1085 1140 570 0 (-1329) (-1273) 489
private def b14 : Fin 7 → ℤ := f7 (-2409) (-5311) (-5881) (-4878) (-4822) (-5392) (-5962)
private def b15 : Fin 7 → ℤ := f7 (-531) 375 1920 0 1920 375 (-2185)
private def b16 : Fin 7 → ℤ := f7 4105 1545 0 1920 0 1545 2451
private def a17 : Fin 7 → ℤ := f7 11391 0 (-3832) (-11841) (-6447) (-9720) 2075
private def a18 : Fin 7 → ℤ := f7 1563 0 (-9243) (-15223) (-16274) (-17837) (-7753)
private def a19 : Fin 7 → ℤ := f7 2067 3063 3228 3393 2241 4554 4719
private def a20 : Fin 7 → ℤ := f7 (-32942) (-1326) (-329) (-165) 0 997 1161
private def a21 : Fin 7 → ℤ := f7 (-1691) (-695) (-530) (-365) (-201) 796 961
private def a22 : Fin 7 → ℤ := f7 (-137) (-2445) 1024 1189 (-489) 1491 2515
private def b17 : Fin 7 → ℤ := f7 6967 0 (-2542) (-4755) (-1584) 0 9088
private def b18 : Fin 7 → ℤ := f7 (-11616) (-14158) (-21124) (-22276) (-19332) (-12292) (-2948)
private def b19 : Fin 7 → ℤ := f7 12622 13518 12622 11726 12622 13518 0
private def b20 : Fin 7 → ℤ := f7 (-1024) (-128) 768 (-421) (-1024) (-14542) (-28059)
private def b21 : Fin 7 → ℤ := f7 (-27721) 128 (-768) (-1664) (-768) 128 (-25600)
private def b22 : Fin 7 → ℤ := f7 896 (-2620) (-1559) (-188) 896 0 (-942)
private def a23 : Fin 7 → ℤ := f7 (-24512) (-25280) (-25472) (-24247) (-26103) (-24173) (-49197)
private def a24 : Fin 7 → ℤ := f7 23981 24173 23981 24247 23040 25280 23424
private def a25 : Fin 7 → ℤ := f7 823 (-1225) 192 0 (-768) 73 265
private def b23 : Fin 7 → ℤ := f7 (-1408) (-512) (-704) (-1216) (-320) (-512) (-1024)
private def b24 : Fin 7 → ℤ := f7 512 0 (-192) 704 (-192) 0 896
private def b25 : Fin 7 → ℤ := f7 256 (-192) (-384) 512 0 (-192) 704
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m1 s
  | 9 => m3 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 13 => a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m5 s + a17 (xIdx s) + b17 (yIdx s)
  | 15 => m7 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => m13 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m14 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m16 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m2 s
  | 29 => m0 s + m4 s + m6 s + a18 (xIdx s) + b18 (yIdx s)
  | 31 => m8 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a16 (xIdx s) + b16 (yIdx s)
  | 33 => m10 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 37 => m12 s
  | 38 => a25 (xIdx s) + b25 (yIdx s)
  | 43 => m15 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m17 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 64 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 128 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 346329 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 384 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 100536 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 482 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 31427 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 1152 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 768 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 600 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 2410 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 1408 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 29 * s ^ 2), (7, a2, 0, fun s => 256 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -2581 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 178684 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun s => 384 * s ^ 2), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 384 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 76279 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun s => 39 * s ^ 2), (10, a15, 0, fun _ => 0), (32, a16, 0, fun s => 640 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 899 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, 4, fun _ => 0), (29, a18, 0, fun s => 512 * s ^ 2), (4, a19, 0, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 256 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 768 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 29 * s ^ 2), (7, b2, 2, fun s => 256 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 34 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun s => 384 * s ^ 2), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun s => 39 * s ^ 2), (10, b15, 0, fun _ => 0), (32, b16, 0, fun s => 640 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 36 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b17, 6, fun _ => 0), (29, b18, 0, fun s => 512 * s ^ 2), (4, b19, 0, fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 256 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 768 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 7790206 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 6119448 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 64 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 64 * (∑ i : Fin 49, W i * R (q i)) ≤ 13909654 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 64 * W i * R (q i)) = 64 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 29) - 128 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 346329 := by
    have hb := b2_6_ok (q 29) (hokS 29 (by decide))
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 384 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m3 (q 9) + m4 (q 29)) - 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_15 : (m5 (q 14) + m6 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 100536 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 482 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 31427 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m13 (q 20) - 768 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 600 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 2410 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (29 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2) ≤ -2581 := by
    convert chainVal_zero_le_dpList xq sx0 (-2581) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (0) ≤ 178684 := by
    convert chainVal_zero_le_dpList xq sx1 178684 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (384 * Sx q 14 ^ 2 + 384 * Sx q 7 ^ 2) ≤ 76279 := by
    convert chainVal_zero_le_dpList xq sx2 76279 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) - (39 * Sx q 22 ^ 2 + 640 * Sx q 11 ^ 2) ≤ 899 := by
    convert chainVal_zero_le_dpList xq sx3 899 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (512 * Sx q 15 ^ 2 + 256 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (768 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (29 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2) ≤ 34 := by
    convert chainVal_zero_le_dpList yq sy0 34 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (384 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) - (39 * Sy q 22 ^ 2 + 640 * Sy q 11 ^ 2) ≤ 36 := by
    convert chainVal_zero_le_dpList yq sy3 36 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (512 * Sy q 15 ^ 2 + 256 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (768 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 29)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9) + m4 (q 29)) + (m5 (q 14) + m6 (q 29)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 20)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) + (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) + (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a19 (xq 4) + b19 (yq 4)) + 0 + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m1 (q 8)) + (m3 (q 9) + a20 (xq 9) + b20 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + (a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m5 (q 14) + a17 (xq 14) + b17 (yq 14)) + (m7 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (m13 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m14 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m16 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m2 (q 26)) + 0 + 0 + (m0 (q 29) + m4 (q 29) + m6 (q 29) + a18 (xq 29) + b18 (yq 29)) + 0 + (m8 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a16 (xq 32) + b16 (yq 32)) + (m10 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a22 (xq 34) + b6 (yq 34) + b11 (yq 34) + b22 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a25 (xq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + (m15 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (128 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 384 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 482 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 768 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 600 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 29 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 384 * Sx q 14 ^ 2 + 384 * Sx q 7 ^ 2 + 39 * Sx q 22 ^ 2 + 640 * Sx q 11 ^ 2 + 512 * Sx q 15 ^ 2 + 256 * Sx q 5 ^ 2 + 768 * Sx q 13 ^ 2 + 29 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 384 * Sy q 14 ^ 2 + 39 * Sy q 22 ^ 2 + 640 * Sy q 11 ^ 2 + 512 * Sy q 15 ^ 2 + 256 * Sy q 5 ^ 2 + 768 * Sy q 13 ^ 2) + 2560 ≤ 64 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-3208) (-2440) (-2184) (-1000) 320 0 0) (f7 1624 200 0 0 33488 0 0) (f7 1 2686 (-2280) 33904 (-4184) 34320 0) (f7 3847 (-952) 57888 496 72 200 25120) (f7 (-3208) 19808 (-3208) 5460 1 (-520) 0) (f7 58464 (-3208) 2024 1176 39312 (-3208) 59040) (f7 (-3208) 3535 35568 392 (-3208) 64800 (-1576))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 15688 17448 25048 0) (f7 24344 13816 8824 7368 8760 13704 25000) (f7 17672 8840 4776 3992 4776 8760 17928) (f7 15880 7400 3992 3208 3992 7368 15880) (f7 17784 8920 4776 3992 4776 8840 18008) (f7 0 13880 8920 7432 8856 13800 0) (f7 0 0 17880 15784 17800 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1736 1576 1655 0) (f7 824 1672 856 376 920 1448 168) (f7 1688 840 (-904) (-2056) (-904) 920 1432) (f7 1544 344 (-2056) (-3208) (-2056) 376 1544) (f7 1576 760 (-904) (-2056) (-904) 840 1352) (f7 0 1608 760 312 824 1688 0) (f7 0 0 1480 1640 1560 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 320 160 239 0) (f7 1151 800 512 288 128 32 0) (f7 1184 832 544 320 160 64 32) (f7 1280 928 640 416 256 160 128) (f7 1440 1088 800 576 416 320 288) (f7 0 1312 1024 800 640 544 0) (f7 0 0 1312 1088 928 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 288 576 1056 0) (f7 (-96) 192 96 (-464) 480 304 (-2112)) (f7 0 (-96) 0 (-2416) (-1424) (-80) (-368)) (f7 (-96) (-192) (-2416) (-3408) (-2416) (-464) (-96)) (f7 0 (-96) (-1424) (-2416) 768 (-160) 1920) (f7 0 192 (-240) (-528) 1056 1728 0) (f7 0 0 (-320) 0 (-240) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 96 384 864 0) (f7 (-480) 192 96 192 480 304 (-2112)) (f7 0 (-96) 0 (-2416) (-1424) 864 1536) (f7 (-96) (-192) (-2416) (-3408) (-2416) 960 (-96)) (f7 (-192) (-240) 0 (-2416) (-1424) (-160) (-448)) (f7 0 128 288 (-528) (-176) 208 0) (f7 0 0 768 0 (-240) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 2 242 3200 0) (f7 (-665) (-154) (-1178) (-1722) (-1114) (-74) 2944) (f7 3 (-1181) (-3133) (-4349) (-3133) (-1133) (-301)) (f7 (-208) (-1744) (-4352) (-5568) (-4352) (-1744) (-256)) (f7 64 (-1088) (-2960) (-4176) (-2960) (-1040) (-208)) (f7 0 (-192) (-1248) (-1760) (-1184) (-144) 0) (f7 0 0 (-192) (-96) (-112) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-768) (-320) 256 0) (f7 (-1920) (-1856) (-1664) (-1344) (-1024) (-576) 0) (f7 (-2368) (-2304) (-2112) (-1920) (-1600) (-1152) (-576)) (f7 (-2688) (-2624) (-2560) (-2368) (-2048) (-1600) (-1024)) (f7 (-2880) (-2944) (-2880) (-2688) (-2368) (-1920) (-1344)) (f7 0 (-3136) (-3072) (-2880) (-2560) (-2112) 0) (f7 0 0 (-3136) (-2944) (-2624) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1842) (-4034) 0 0) (f7 0 (-1393) (-4065) (-4705) (-6529) (-5345) 0) (f7 0 (-3088) (-6688) (-8000) (-9216) (-7072) (-7968)) (f7 0 (-3440) (-7696) (-9008) (-10224) (-7472) (-7712)) (f7 0 (-3056) (-6576) (-7888) (-9104) (-7040) (-7936)) (f7 0 (-1151) (-3855) (-4463) (-6319) (-5135) 0) (f7 0 0 0 0 (-2448) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 3452 3098 2656 0) (f7 3861 4278 (-92) (-850) 2508 2390 2508) (f7 4394 588 3098 2508 (-3174) 0 2154) (f7 3804 (-138) (-4476) (-5906) (-4556) (-774) 2036) (f7 3450 588 (-3014) 2388 2154 2036 2154) (f7 0 2742 2388 2270 (-60) 2390 0) (f7 0 0 2506 2388 2506 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 1298 944 54 0) (f7 2830 (-92) (-2246) (-3004) (-2262) 236 (-22)) (f7 496 (-2166) (-5248) (-6678) (-5328) (-118) 0) (f7 122 1060 (-6630) (-8060) (-118) (-236) (-118)) (f7 464 (-2166) (-5168) (-2) (-5248) (-118) 0) (f7 0 588 234 (-2924) (-2) 0 0) (f7 0 0 352 234 352 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1744) (-2208) (-5920) 0) (f7 (-5215) (-160) (-64) 192 0 (-1056) 176) (f7 (-2432) (-80) 176 (-416) 96 0 (-2688)) (f7 (-1936) 96 (-416) (-928) 256 96 (-1936)) (f7 (-2544) (-160) 96 (-416) 160 (-80) (-2768)) (f7 0 (-1232) (-160) 96 (-96) (-1152) 0) (f7 0 0 (-2640) (-1840) 160 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-48) 416 672 0) (f7 (-1983) 144 96 (-96) 160 416 0) (f7 (-352) 80 (-160) 96 (-896) 160 0) (f7 (-240) (-96) (-1792) 0 (-1792) (-96) (-240)) (f7 80 0 (-96) 64 (-896) 80 0) (f7 0 80 0 (-192) 64 160 0) (f7 0 0 (-560) (-144) (-480) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 736 336 (-3184) 0) (f7 (-2479) 1872 2160 2256 2224 1360 (-3136)) (f7 1856 2144 2432 2544 2128 2224 (-144)) (f7 544 2352 2640 3344 2720 2256 544) (f7 0 2064 2352 2480 2416 2144 0) (f7 0 1776 2064 2192 2128 1264 0) (f7 0 0 (-96) 640 (-16) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1904) (-1776) (-4400) 0) (f7 (-3695) (-1856) (-2128) (-2192) (-2064) (-1776) (-4352)) (f7 (-1856) (-2144) (-3312) (-3056) (-2768) (-2064) (-1776)) (f7 (-2208) (-2448) (-4272) (-5232) (-4272) (-2352) (-2064)) (f7 (-2368) (-2224) (-3312) (-3056) (-2768) (-2144) (-1856)) (f7 0 (-1952) (-2224) (-2256) (-2160) (-1872) 0) (f7 0 0 (-2464) (-1968) (-1872) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 768 192 0) (f7 0 0 0 0 0 384 192) (f7 0 0 0 0 0 0 768) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 159 198 357 0) (f7 478 318 159 318 357 198 357) (f7 318 (-1808) 318 (-5393) (-4077) 106 198) (f7 159 (-2508) (-5426) 318 425 (-53) (-212)) (f7 0 159 (-4096) 159 266 (-212) (-371)) (f7 0 0 (-1839) 0 106 (-371) 0) (f7 0 0 0 159 266 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 3800 3959 4118 0) (f7 4489 4012 3852 3959 0 2614 4118) (f7 4330 168 3693 3800 (-3393) 3800 3959) (f7 3920 3693 3534 3693 (-5104) 3959 3800) (f7 3761 3852 (-3246) 3800 (-3303) 3800 3640) (f7 0 3761 163 (-890) 170 3640 0) (f7 0 0 3761 3800 3959 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1344) (-464) (-4752) 0) (f7 (-4047) (-784) (-432) (-464) (-368) (-704) (-352)) (f7 (-784) (-432) (-784) (-1552) 0 (-352) (-2096)) (f7 (-848) (-496) (-1552) (-2256) (-416) (-224) (-576)) (f7 (-880) (-528) (-848) (-416) (-768) (-448) (-2176)) (f7 0 (-1024) (-528) (-528) (-416) (-768) 0) (f7 0 0 (-2048) (-768) (-1968) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 768 880 1232 0) (f7 (-399) 768 416 528 208 880 1232) (f7 800 448 768 416 (-1424) 208 400) (f7 576 224 (-2512) (-3600) (-2512) (-272) 848) (f7 704 352 0 (-2512) 784 432 784) (f7 0 704 352 464 112 784 0) (f7 0 0 464 816 784 0 0)
private def a0 : Fin 7 → ℤ := f7 (-230) 64 154 0 74 (-80) 10
private def a1 : Fin 7 → ℤ := f7 64 (-90) 0 (-154) (-80) (-234) (-144)
private def a2 : Fin 7 → ℤ := f7 144 64 0 (-16) (-80) (-16) (-64)
private def b0 : Fin 7 → ℤ := f7 (-794) (-668) 118 12 198 0 278
private def b1 : Fin 7 → ℤ := f7 (-428) (-534) (-348) (-454) (-268) (-466) (-188)
private def b2 : Fin 7 → ℤ := f7 64 0 (-80) 80 144 96 (-64)
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-2328) (-1336) (-1336) (-1336) (-1336) (-1336) (-1336)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 48 48 48 48 48 0 48
private def a7 : Fin 7 → ℤ := f7 (-832) 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 4136 4136 4136 4136 5320 5320 5320
private def b4 : Fin 7 → ℤ := f7 (-1184) 0 0 0 0 0 (-1280)
private def b5 : Fin 7 → ℤ := f7 0 0 0 (-1936) 0 (-496) 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 (-1120) 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 720 208 0 (-80) (-80) 112 608
private def a9 : Fin 7 → ℤ := f7 (-224) (-144) (-176) (-176) (-256) (-240) (-336)
private def a10 : Fin 7 → ℤ := f7 0 16 (-544) (-352) (-448) (-432) (-512)
private def a11 : Fin 7 → ℤ := f7 224 128 144 64 64 (-16) 0
private def a12 : Fin 7 → ℤ := f7 (-144) 144 64 64 (-16) 0 (-1072)
private def b8 : Fin 7 → ℤ := f7 7816 6600 5528 4696 4056 3608 3352
private def b9 : Fin 7 → ℤ := f7 (-80) (-48) (-64) (-32) 0 32 16
private def b10 : Fin 7 → ℤ := f7 (-160) (-128) (-144) (-112) (-16) 16 48
private def b11 : Fin 7 → ℤ := f7 (-16) (-32) 0 32 64 48 16
private def b12 : Fin 7 → ℤ := f7 (-144) (-48) (-64) (-32) 0 32 (-64)
private def a13 : Fin 7 → ℤ := f7 (-202) (-189) (-290) (-278) (-265) (-282) (-441)
private def a14 : Fin 7 → ℤ := f7 252 266 106 90 17 0 14
private def a15 : Fin 7 → ℤ := f7 (-1607) (-1623) (-1607) (-1591) (-1687) (-1687) (-1855)
private def a16 : Fin 7 → ℤ := f7 1863 1703 1622 1607 1510 1607 1623
private def b13 : Fin 7 → ℤ := f7 24 52 (-6) (-28) 0 30 61
private def b14 : Fin 7 → ℤ := f7 24 (-89) (-58) (-28) 0 (-22) (-80)
private def b15 : Fin 7 → ℤ := f7 0 (-113) (-81) (-49) (-17) (-33) (-98)
private def b16 : Fin 7 → ℤ := f7 66 0 (-16) 16 48 80 (-33)
private def a17 : Fin 7 → ℤ := f7 97 0 (-97) (-561) (-209) (-306) (-1841)
private def a18 : Fin 7 → ℤ := f7 97 0 (-97) (-194) (-209) (-306) (-161)
private def a19 : Fin 7 → ℤ := f7 101 144 109 112 96 80 64
private def a20 : Fin 7 → ℤ := f7 (-34) 10 13 16 (-160) (-16) (-32)
private def a21 : Fin 7 → ℤ := f7 16 0 (-16) (-32) (-48) (-64) (-80)
private def a22 : Fin 7 → ℤ := f7 64 48 32 (-128) 0 (-16) (-32)
private def b17 : Fin 7 → ℤ := f7 4984 5624 6520 6360 9048 9688 12696
private def b18 : Fin 7 → ℤ := f7 (-11544) (-10648) (-9496) (-8120) (-7480) (-4472) (-3832)
private def b19 : Fin 7 → ℤ := f7 (-2408) (-2392) (-2392) (-2392) (-2424) (-2360) (-2360)
private def b20 : Fin 7 → ℤ := f7 2312 2328 2344 2344 2344 2360 2360
private def b21 : Fin 7 → ℤ := f7 (-2440) (-2424) (-2424) (-2424) (-2408) (-2392) (-2392)
private def b22 : Fin 7 → ℤ := f7 2440 2440 2424 2456 2472 2440 2408
private def a23 : Fin 7 → ℤ := f7 (-1864) (-1928) (-2120) (-2056) (-2120) (-1992) (-3544)
private def a24 : Fin 7 → ℤ := f7 96 160 (-128) (-96) (-208) 64 0
private def a25 : Fin 7 → ℤ := f7 96 32 (-48) (-128) (-160) (-64) 0
private def b23 : Fin 7 → ℤ := f7 (-1584) 96 144 0 64 160 (-16)
private def b24 : Fin 7 → ℤ := f7 (-160) (-64) (-208) (-160) (-96) 16 (-160)
private def b25 : Fin 7 → ℤ := f7 (-80) (-16) (-160) (-112) 0 64 (-80)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 13 => a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m6 s + a17 (xIdx s) + b17 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 20 => m14 s + a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m17 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m7 s + a18 (xIdx s) + b18 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a16 (xIdx s) + b16 (yIdx s)
  | 33 => m11 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 37 => m13 s
  | 38 => a25 (xIdx s) + b25 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m18 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 2 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (!(i.val == 5 && s.val == 4)) && (!(i.val == 5 && s.val == 12))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 1655 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 24 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 29 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2320 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 48 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 39 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 3975 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 2 * s ^ 2), (7, a2, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -62 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun _ => 0), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -1288 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun s => 24 * s ^ 2), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 24 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -176 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 0, fun _ => 0), (32, a16, 0, fun s => 40 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 13 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, 4, fun _ => 0), (29, a18, 0, fun s => 5 * s ^ 2), (4, a19, 0, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 16 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 48 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -1960 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 2 * s ^ 2), (7, b2, 2, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 18 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, (-2), fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 5320 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-8), fun s => 24 * s ^ 2), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 3256 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun _ => 0), (32, b16, 0, fun s => 40 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 65 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b17, 6, fun _ => 0), (29, b18, 0, fun s => 32 * s ^ 2), (4, b19, 0, fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 16 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 48 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 446154 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 455912 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hne_5_4 : q 5 ≠ 4) (hne_5_12 : q 5 ≠ 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 5 && (q i).val == 4)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 4) = false := beq_false_of_ne (fun e => hne_5_4 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 5 && (q i).val == 12)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 12) = false := beq_false_of_ne (fun e => hne_5_12 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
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
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 902066 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 1655 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 29 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 2320 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m14 (q 20) - 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 39 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 3975 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (2 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ -62 := by
    convert chainVal_zero_le_dpList xq sx0 (-62) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (0) ≤ -1288 := by
    convert chainVal_zero_le_dpList xq sx1 (-1288) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2) ≤ -176 := by
    convert chainVal_zero_le_dpList xq sx2 (-176) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) - (40 * Sx q 11 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList xq sx3 13 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11]; ring
  have hcx_4 : (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (5 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -1960 := by
    convert chainVal_zero_le_dpList xq sx5 (-1960) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (2 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 18 := by
    convert chainVal_zero_le_dpList yq sy0 18 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (0) ≤ 5320 := by
    convert chainVal_zero_le_dpList yq sy1 5320 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (24 * Sy q 14 ^ 2 + 8 * Sy q 7 ^ 2) ≤ 3256 := by
    convert chainVal_zero_le_dpList yq sy2 3256 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) - (40 * Sy q 11 ^ 2) ≤ 65 := by
    convert chainVal_zero_le_dpList yq sy3 65 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 20)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) + (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) + (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a19 (xq 4) + b19 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a20 (xq 9) + b20 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + (a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m6 (q 14) + a17 (xq 14) + b17 (yq 14)) + (m8 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + (m14 (q 20) + a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m17 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m7 (q 29) + a18 (xq 29) + b18 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a16 (xq 32) + b16 (yq 32)) + (m11 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a22 (xq 34) + b6 (yq 34) + b11 (yq 34) + b22 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a25 (xq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 29 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 39 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 24 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2 + 40 * Sx q 11 ^ 2 + 5 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 24 * Sy q 14 ^ 2 + 8 * Sy q 7 ^ 2 + 40 * Sy q 11 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 160 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-15808) (-14272) (-13760) (-11456) (-13322) 0 (-12389)) (f7 (-5583) (-9216) 1 (-12735) 66976 0 0) (f7 (-2026) 1 (-13248) 67808 (-14208) 68640 1) (f7 1 0 115776 (-12917) (-9152) (-9216) 50240) (f7 (-15808) 16227 (-15808) 1 (-6021) (-11200) (-4145)) (f7 116928 (-15808) (-8960) (-7424) 78624 (-15808) 118080) (f7 (-15808) 5286 71136 37440 (-15808) 129600 (-12519))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 40800 0 60967 0) (f7 57600 37440 26976 24309 26976 37376 60274) (f7 44736 27093 18944 17376 18944 26976 45237) (f7 41184 24128 17376 15808 17376 24128 41056) (f7 45280 27232 18944 17376 18944 27115 45483) (f7 0 37237 27232 24160 27360 37120 0) (f7 0 0 45099 40928 44981 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 (-5952) 0 (-10631) 0) (f7 (-7264) (-6464) (-7616) (-8821) (-7616) (-6400) (-6464)) (f7 (-6016) (-7733) (-11200) (-13504) (-11200) (-7616) (-6517)) (f7 (-6336) (-8640) (-13504) (-15808) (-13504) (-8640) (-6208)) (f7 (-6560) (-7872) (-11200) (-13504) (-11200) (-7755) (-6763)) (f7 0 (-6261) (-7872) (-8672) (-8000) (-6144) 0) (f7 0 0 (-6379) (-6080) (-6261) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 512 0 256 0) (f7 1920 1344 896 576 384 320 0) (f7 2112 1536 1088 768 576 384 64) (f7 2432 1856 1408 1088 896 576 256) (f7 2880 2304 1856 1536 1344 896 576) (f7 0 2880 2432 2112 1792 1344 0) (f7 0 0 3136 2816 2368 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 384 0 (-5575) 0) (f7 384 192 0 (-885) 768 256 (-4882)) (f7 192 0 (-192) (-4608) (-2624) 1536 (-501)) (f7 0 (-192) (-4608) 192 (-4608) (-704) 128) (f7 (-192) (-256) (-2624) (-4608) (-2624) 2304 (-747)) (f7 0 395 (-256) 1344 (-384) 512 0) (f7 0 0 1728 2304 2880 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 384 0 (-5575) 0) (f7 (-384) 192 0 192 768 1728 3072) (f7 192 0 (-192) (-4608) 576 1536 (-501)) (f7 0 (-704) (-384) (-192) 384 (-704) 128) (f7 (-192) 0 (-192) 0 0 (-139) (-747)) (f7 0 576 384 0 (-384) 512 0) (f7 0 0 (-363) 1536 (-245) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4800) 0 896 0) (f7 (-3456) (-3349) (-4939) (-6219) (-4832) (-3179) 896) (f7 (-4757) (-7168) (-11072) (-13451) (-10965) (-6944) (-5152)) (f7 (-5195) (-8192) (-13493) (-15872) (-13387) (-8085) (-4960)) (f7 (-5376) (-7381) (-11147) (-13525) (-11040) (-7157) (-5472)) (f7 0 (-5376) (-7424) (-8299) (-7445) (-5152) 0) (f7 0 0 (-5376) (-5152) (-5152) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 3456 0 5504 0) (f7 1152 1280 1664 2304 3200 4352 5504) (f7 256 384 768 1408 2304 3200 4352) (f7 (-384) (-256) 128 768 1408 2304 3456) (f7 (-768) (-640) (-256) 128 768 1664 2816) (f7 0 (-768) (-640) (-256) 384 1280 0) (f7 0 0 (-768) (-384) 256 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 2496 0 1728 0) (f7 5568 3840 2496 1536 960 768 960) (f7 4992 3264 1920 960 384 192 384) (f7 4800 3072 1728 768 192 0 192) (f7 4992 3264 1920 960 384 192 384) (f7 0 3840 2496 1536 960 768 0) (f7 0 0 3456 2496 1920 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 11413 0 18688 0) (f7 3317 3424 405 2635 6837 1248 19605) (f7 2560 149 (-5184) (-4053) 1248 (-1973) 17621) (f7 1611 (-1387) (-8117) (-6987) (-1685) (-3627) 17301) (f7 1941 (-64) (-5259) (-4128) 1173 (-2187) 17301) (f7 0 3477 0 2635 6304 1355 0) (f7 0 0 4608 8341 11157 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-8192) 0 (-917) 0) (f7 (-16277) (-14485) (-12288) (-9984) (-7168) (-3840) 0) (f7 (-17045) (-15360) (-13568) (-11264) (-8448) (-5120) (-1280)) (f7 (-17408) (-16128) (-14336) (-12032) (-9216) (-5888) (-2048)) (f7 (-17664) (-16384) (-14592) (-12288) (-9472) (-6144) (-2304)) (f7 0 (-16128) (-14336) (-12032) (-9216) (-5888) 0) (f7 0 0 (-13568) (-11264) (-8448) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 3448 0 2491 0) (f7 6880 5123 (-3611) (-5354) (-3728) 22 1533) (f7 5205 4008 (-9777) (-12619) (-9894) 576 815) (f7 4008 (-4193) (-12629) (-15471) (-12747) (-5349) 576) (f7 3290 2093 (-9531) (-12373) (-9649) (-3669) 815) (f7 0 1854 1136 897 1136 815 0) (f7 0 0 1375 1136 1375 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 2633 0 (-1404) 0) (f7 4381 4308 (-3154) (-4897) 718 479 434) (f7 1775 3193 (-10592) (-13434) (-10709) (-4591) 0) (f7 3193 1996 (-13445) 479 (-13562) (-6164) (-239)) (f7 1476 (-3446) (-10347) (-13189) (-10464) (-239) 0) (f7 0 1039 321 81 321 0 0) (f7 0 0 560 321 560 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-768) 0 (-14023) 0) (f7 (-448) (-3456) (-768) (-480) (-768) (-1280) (-13330)) (f7 (-5568) (-885) (-373) 32 (-256) (-768) (-256)) (f7 (-4608) (-512) 0 (-2560) 0 (-512) (-907)) (f7 (-512) (-1024) (-512) 0 (-512) (-907) (-6315)) (f7 0 (-1536) (-1024) (-512) (-1024) (-3136) 0) (f7 0 0 (-5931) (-4352) (-5813) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 1024 0 (-6087) 0) (f7 1931 1419 1024 512 1024 1536 (-5394)) (f7 1419 907 (-1024) (-2816) 512 1024 (-437)) (f7 256 512 0 (-4608) 0 512 1024) (f7 256 768 (-1024) (-2816) (-1024) 885 960) (f7 0 1280 768 480 768 960 0) (f7 0 0 1280 768 1280 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 576 0 832 0) (f7 (-8032) (-1472) 832 1152 832 (-1408) 832) (f7 139 715 1248 1824 704 832 256) (f7 576 1152 1728 1856 (-448) 1216 (-2368)) (f7 (-3872) 576 1152 (-448) 704 693 117) (f7 0 0 576 1024 448 117 0) (f7 0 0 0 448 1024 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 (-448) 0 576 0) (f7 (-3296) (-117) (-448) (-1024) (-576) 0 576) (f7 (-117) (-693) (-704) (-4928) (-1152) (-576) 0) (f7 (-640) (-1216) (-1280) (-1248) (-4928) (-1152) (-576)) (f7 (-256) (-832) (-3008) (-4928) (-1248) (-715) (-139)) (f7 0 (-256) (-832) (-1248) (-832) (-256) 0) (f7 0 0 (-1259) (-576) (-256) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 640 0) (f7 640 320 640 320 0 320 640) (f7 320 640 960 640 320 (-3115) 320) (f7 640 960 (-10459) (-13269) 0 320 0) (f7 960 640 320 0 320 (-3680) (-960)) (f7 0 320 0 320 0 (-960) 0) (f7 0 0 320 0 320 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 640 0 640 0) (f7 1920 960 (-7184) 320 640 320 0) (f7 960 640 (-13904) 640 (-13973) 0 (-320)) (f7 640 (-8960) 640 320 0 (-9275) (-1205)) (f7 320 640 320 (-16720) (-13141) 0 320) (f7 0 320 640 320 (-7291) 320 0) (f7 0 0 320 640 320 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 12864 0 12864 0) (f7 15680 10752 7232 5120 4416 5120 7232) (f7 9344 4416 896 (-1216) (-1920) (-1216) 896) (f7 4416 (-512) (-4032) (-6144) (-6848) (-6144) (-4032)) (f7 896 (-4032) (-7552) (-9664) (-10368) (-9664) (-7552)) (f7 0 (-6144) (-9664) (-11776) (-12480) (-11776) 0) (f7 0 0 (-10368) (-12480) (-13184) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-59) (-278) 0 (-219) (-245) (-815) (-187)
private def a1 : Fin 7 → ℤ := f7 757 (-735) 815 596 570 0 629
private def a2 : Fin 7 → ℤ := f7 75 128 0 (-117) (-245) (-117) (-53)
private def b0 : Fin 7 → ℤ := f7 (-926) (-1156) 113 (-117) 230 0 347
private def b1 : Fin 7 → ℤ := f7 (-926) (-1156) 113 (-117) 230 0 347
private def b2 : Fin 7 → ℤ := f7 (-433) (-561) (-433) (-443) (-315) (-193) (-65)
private def a3 : Fin 7 → ℤ := f7 (-402) 0 1099 2965 5636 9038 13209
private def a4 : Fin 7 → ℤ := f7 36 53 0 (-53) (-71) (-53) (-107)
private def a5 : Fin 7 → ℤ := f7 (-18) 0 18 36 (-153) (-71) (-89)
private def a6 : Fin 7 → ℤ := f7 18 0 18 (-36) (-89) (-107) (-89)
private def a7 : Fin 7 → ℤ := f7 53 71 18 (-36) (-53) (-36) (-89)
private def b3 : Fin 7 → ℤ := f7 377 377 377 377 377 377 377
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 (-1920) 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 (-3358) (-3941) (-3159) (-3060) (-3234) (-3408) (-3415)
private def a9 : Fin 7 → ℤ := f7 (-100) 0 (-174) (-75) (-249) (-149) (-324)
private def a10 : Fin 7 → ℤ := f7 124 224 50 (-124) (-25) (-199) (-100)
private def a11 : Fin 7 → ℤ := f7 0 (-174) (-75) (-249) (-149) (-324) (-224)
private def a12 : Fin 7 → ℤ := f7 (-722) 149 (-25) 75 (-100) 0 (-2155)
private def b8 : Fin 7 → ℤ := f7 (-80) (-240) (-2491) (-1616) 0 (-155) 80
private def b9 : Fin 7 → ℤ := f7 (-160) 37 (-80) 80 (-80) 155 0
private def b10 : Fin 7 → ℤ := f7 117 (-32) 160 43 203 85 277
private def b11 : Fin 7 → ℤ := f7 (-203) (-352) (-160) (-277) (-117) (-235) (-43)
private def b12 : Fin 7 → ℤ := f7 (-576) 0 (-117) 43 (-75) 117 (-75)
private def a13 : Fin 7 → ℤ := f7 (-2304) (-2261) (-2581) (-2539) (-2155) (-2112) (-2432)
private def a14 : Fin 7 → ℤ := f7 0 384 64 107 (-768) 37 (-75)
private def a15 : Fin 7 → ℤ := f7 (-117) (-75) 0 144 (-69) 75 (-245)
private def a16 : Fin 7 → ℤ := f7 277 (-128) 0 (-112) (-544) 75 149
private def b13 : Fin 7 → ℤ := f7 272 (-245) (-123) 0 (-123) 0 192
private def b14 : Fin 7 → ℤ := f7 123 (-464) (-341) (-149) (-272) (-149) (-27)
private def b15 : Fin 7 → ℤ := f7 (-240) (-117) 75 (-107) 75 0 (-320)
private def b16 : Fin 7 → ℤ := f7 5 (-315) (-389) (-208) (-389) (-197) (-75)
private def a17 : Fin 7 → ℤ := f7 (-2944) (-235) (-149) (-160) (-75) (-85) 0
private def a18 : Fin 7 → ℤ := f7 (-85) 0 (-11) (-21) 64 53 139
private def a19 : Fin 7 → ℤ := f7 (-85) 0 (-11) 75 64 149 139
private def a20 : Fin 7 → ℤ := f7 0 (-2091) 75 64 149 139 224
private def a21 : Fin 7 → ℤ := f7 (-544) (-459) (-469) (-384) (-395) (-309) (-320)
private def a22 : Fin 7 → ℤ := f7 235 (-203) 309 100 (-53) 373 437
private def b17 : Fin 7 → ℤ := f7 0 (-2507) (-2560) (-6635) (-8992) (-267) (-15563)
private def b18 : Fin 7 → ℤ := f7 (-3456) (-3509) (-3563) (-3509) (-3456) 0 (-53)
private def b19 : Fin 7 → ℤ := f7 (-3456) 0 (-53) (-107) (-53) 0 (-53)
private def b20 : Fin 7 → ℤ := f7 (-53) 0 53 0 (-53) (-107) (-160)
private def b21 : Fin 7 → ℤ := f7 0 53 0 (-53) 0 53 0
private def b22 : Fin 7 → ℤ := f7 0 (-53) (-107) (-53) 0 (-53) (-107)
private def a23 : Fin 7 → ℤ := f7 (-13184) (-13248) (-13376) (-13184) (-13504) (-13120) (-13312)
private def a24 : Fin 7 → ℤ := f7 (-320) (-384) (-448) (-320) (-512) (-128) (-448)
private def a25 : Fin 7 → ℤ := f7 320 0 192 64 0 256 192
private def b23 : Fin 7 → ℤ := f7 (-320) (-64) 0 (-64) 0 0 0
private def b24 : Fin 7 → ℤ := f7 (-256) 0 0 64 0 64 64
private def b25 : Fin 7 → ℤ := f7 (-64) (-64) (-64) 0 (-309) 0 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m17 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a18 (xIdx s) + b18 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a16 (xIdx s) + b16 (yIdx s)
  | 33 => m12 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 37 => m14 s
  | 38 => a25 (xIdx s) + b25 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b14 (yIdx s)
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 4 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 2 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -6208 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 48 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 48 * ((0 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 64 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 59 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 980 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 80 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 640 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m17 s0 - 176 * ((-6 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ -13184 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 4 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 373 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 96 * s ^ 2), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -429 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 43 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -3157 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 0, fun _ => 0), (32, a16, 0, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -1696 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, 4, fun _ => 0), (29, a18, 0, fun _ => 0), (4, a19, 0, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -9 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -13312 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 4 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 6 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, 2, fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 377 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-4), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun s => 48 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 118 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun _ => 0), (32, b16, 0, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b17, 6, fun _ => 0), (29, b18, 0, fun _ => 0), (4, b19, 0, fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 628341 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1237571 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 4) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq45 : q 45 = 2) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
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
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1865912 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -6208 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_4, Xf_42, Yf_4, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 59 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 980 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 640 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : m17 (q 22) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -13184 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_2, Yf_2]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (4 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 373 := by
    convert chainVal_zero_le_dpList xq sx0 373 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (96 * Sx q 21 ^ 2 + 4 * Sx q 7 ^ 2) ≤ -429 := by
    convert chainVal_zero_le_dpList xq sx1 (-429) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, Sx_7, hq27, hq41, Xf_4, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (43 * Sx q 7 ^ 2) ≤ -3157 := by
    convert chainVal_zero_le_dpList xq sx2 (-3157) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_4, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ -1696 := by
    convert chainVal_zero_le_dpList xq sx3 (-1696) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11]; ring
  have hcx_4 : (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ -9 := by
    convert chainVal_zero_le_dpList xq sx4 (-9) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -13312 := by
    convert chainVal_zero_le_dpList xq sx5 (-13312) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (4 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy0 6 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (0) ≤ 377 := by
    convert chainVal_zero_le_dpList yq sy1 377 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (48 * Sy q 7 ^ 2) ≤ 118 := by
    convert chainVal_zero_le_dpList yq sy2 118 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_4, Yf_42]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) - (80 * Sy q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) + (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) + (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a19 (xq 4) + b19 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a20 (xq 9) + b20 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m7 (q 14) + a17 (xq 14) + b17 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m17 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a18 (xq 29) + b18 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a16 (xq 32) + b16 (yq 32)) + (m12 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a22 (xq 34) + b6 (yq 34) + b11 (yq 34) + b22 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a25 (xq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + 0 + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 59 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 96 * Sx q 21 ^ 2 + 4 * Sx q 7 ^ 2 + 43 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 4 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 48 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 21)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-28827) (-22683) (-20635) (-10993) 0 0 1) (f7 11164 (-752) 1 (-17082) 267904 1 1) (f7 1 0 (-21574) 271232 (-21830) 274560 0) (f7 1 0 463104 0 (-1218) (-1939) 200960) (f7 (-28827) 158438 (-28827) 38931 13281 (-6384) 1) (f7 467712 (-28827) (-1008) 5268 314496 (-28827) 472320) (f7 (-28827) 57451 284544 134784 (-28827) 518400 (-15515))
private def V : Fin 49 → ℤ := f49 (f7 0 0 143081 0 0 206336 0) (f7 196864 114417 73073 62705 73073 114114 204800) (f7 143205 73414 41371 35099 41371 73073 145090) (f7 129043 62107 35099 28827 35099 62107 129005) (f7 144795 73926 41371 35099 41371 73585 146681) (f7 0 113819 73926 63558 73926 113478 0) (f7 0 0 145228 128283 144795 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 11799 0 0 (-4992) 0) (f7 4480 9487 4367 (-753) 4367 9790 9534) (f7 11675 4026 (-10395) (-19611) (-10395) 4367 9790) (f7 10349 (-155) (-19611) (-28827) (-19611) (-155) 10387) (f7 10085 3514 (-10395) (-19611) (-10395) 3855 8199) (f7 0 10085 3514 (-1606) 3514 10426 0) (f7 0 0 9652 11109 10085 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-7230) 0 0 (-9534) 0) (f7 (-2878) (-5182) (-6974) (-8254) (-9022) (-9278) (-9534)) (f7 (-2110) (-4414) (-6206) (-7486) (-8254) (-8510) (-9239)) (f7 (-830) (-3134) (-4926) (-6206) (-6974) (-7230) (-8471)) (f7 962 (-1342) (-3134) (-4414) (-5182) (-5438) (-7191)) (f7 0 962 (-830) (-2110) (-2878) (-3607) 0) (f7 0 0 1986 706 (-62) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-248) 0 0 (-20879) 0) (f7 768 0 (-768) 0 (-1280) 6144 11520) (f7 0 (-768) (-12203) (-20139) (-12203) (-1280) (-2257)) (f7 (-419) (-1187) (-768) 0 (-20139) (-4523) (-380)) (f7 (-939) (-2133) (-12203) (-20139) (-12203) (-1792) 12637) (f7 0 597 2653 (-5973) 5725 9565 0) (f7 0 0 5205 341 (-1963) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 939 0 0 7851 0) (f7 419 1187 419 1187 3491 7331 0) (f7 1536 768 0 768 3072 (-93) (-1071)) (f7 768 0 (-18952) 0 (-18952) (-3336) 11520) (f7 248 (-947) 0 0 0 (-605) 0) (f7 0 1784 (-947) (-4787) (-947) 2125 0) (f7 0 0 (-1209) 6912 (-776) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 35904 0 0 46656 0) (f7 27824 29760 22592 17551 23656 31087 44913) (f7 25664 14942 (-1527) (-10664) (-463) 16308 22755) (f7 21399 7823 (-13681) (-22818) (-12617) 8847 20414) (f7 21568 11925 (-4032) (-13169) (-2968) 13291 18659) (f7 0 19825 11206 6165 12270 21190 0) (f7 0 0 19825 21361 21321 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 (-30065) 0 0 (-19313) 0) (f7 (-36721) (-36209) (-34673) (-32113) (-29248) (-25664) (-21056)) (f7 (-40305) (-39793) (-38257) (-36416) (-33856) (-30272) (-25664)) (f7 (-42865) (-42353) (-41536) (-40000) (-37440) (-33856) (-29248)) (f7 (-44401) (-44608) (-44096) (-42560) (-40000) (-36416) (-31808)) (f7 0 (-46144) (-45632) (-44096) (-41536) (-37952) 0) (f7 0 0 (-46144) (-44608) (-42048) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 13824 0 0 6912 0) (f7 22272 15360 9984 6144 3840 3072 3840) (f7 19968 13056 7680 3840 1536 768 1536) (f7 19200 12288 6912 3072 768 0 768) (f7 19968 13056 7680 3840 1536 768 1536) (f7 0 15360 9984 6144 3840 3072 0) (f7 0 0 13824 9984 7680 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 42096 0 0 67130 0) (f7 38970 36846 21785 585 1652 7032 68069) (f7 37562 22781 (-1582) (-26877) (-21714) (-6994) 65722) (f7 33596 15960 (-13437) (-38732) (-33570) (-14156) 63680) (f7 35685 21982 (-1868) (-27163) (-22001) (-7793) 63845) (f7 0 38501 21989 789 1856 8725 0) (f7 0 0 43194 28571 23494 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-52111) 0 0 (-33807) 0) (f7 (-61967) (-58682) (-55397) (-51173) (-46010) (-39909) (-32869)) (f7 (-63375) (-61029) (-57743) (-53519) (-48357) (-42255) (-35215)) (f7 (-64783) (-62437) (-59151) (-54927) (-49765) (-43663) (-36623)) (f7 (-65253) (-62906) (-59621) (-55397) (-50234) (-44133) (-37093)) (f7 0 (-62437) (-59151) (-54927) (-49765) (-43663) 0) (f7 0 0 (-57743) (-53519) (-48357) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 15157 0 0 6631 0) (f7 23683 17051 (-12979) (-20503) (-13412) 1895 2842) (f7 17051 (-14604) 7578 (-55450) 0 (-947) 0) (f7 12315 (-20330) (-54590) (-66211) (-55023) (-1895) (-947)) (f7 9473 4737 1895 (-53859) 0 (-947) 0) (f7 0 3789 (-17586) 0 (-18019) 0 0) (f7 0 0 1895 947 1895 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 2483 0 0 (-4857) 0) (f7 22735 1143 (-18781) 4737 1895 947 1895) (f7 16104 (-15551) (-44777) (-56397) (-45210) (-1895) (-947)) (f7 5654 (-21277) 3789 947 (-1895) (-2842) (-1895)) (f7 8526 (-14472) (-43186) 0 (-947) (-1895) (-947)) (f7 0 2842 0 (-26058) 0 (-2170) 0) (f7 0 0 947 0 947 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-17827) 0 0 (-49978) 0) (f7 341 (-1707) 341 341 341 (-1707) 341) (f7 (-17950) 0 939 341 2389 341 (-19836)) (f7 (-14157) 1536 (-3157) 2048 (-3157) 1877 (-14119)) (f7 (-19541) (-512) 1536 0 939 (-171) (-2219)) (f7 0 (-9301) (-512) (-512) (-512) (-2219) 0) (f7 0 0 (-19974) (-512) (-19541) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 2560 0 0 4608 0) (f7 4267 2219 512 (-2560) 512 2560 0) (f7 2219 171 (-939) 0 (-1536) 512 2560) (f7 (-1699) (-1877) (-341) 0 (-15275) (-1536) 0) (f7 1707 (-341) (-2389) (-341) (-939) 0 0) (f7 0 1707 (-341) (-341) (-341) 1707 0) (f7 0 0 0 1707 1707 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-12451) 0 0 3157 0) (f7 3157 853 3157 4011 3157 853 3157) (f7 4608 2816 2219 3157 5461 3157 (-14460)) (f7 2304 4608 (-2389) 6827 (-2389) 3243 (-9255)) (f7 0 2304 2219 (-2389) 2219 2645 (-16051)) (f7 0 0 2304 1792 2304 341 0) (f7 0 0 (-14598) (-8533) (-14165) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 2304 0) (f7 (-14480) (-341) (-2304) (-5888) (-2304) 0 2304) (f7 (-341) (-2645) (-2219) (-4523) (-2219) (-2304) 0) (f7 (-939) (-5291) (-20139) (-853) (-20139) (-4608) (-2304)) (f7 (-853) (-3157) (-12459) (-20139) (-2219) (-2816) (-4608)) (f7 0 (-853) (-3157) (-4011) (-3157) (-853) 0) (f7 0 0 (-853) (-1707) (-853) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 44236 0 0 45444 0) (f7 46368 45160 45444 46653 45444 44236 45444) (f7 45160 46368 46653 45444 44236 30824 44236) (f7 43952 42743 0 (-10403) 796 41819 43028) (f7 42743 41535 10766 363 44236 43028 41819) (f7 0 42743 43952 22847 44494 41819 0) (f7 0 0 45160 46911 45703 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-1467) 0 0 284 0) (f7 3625 950 (-32068) (-41842) (-31765) 1493 2701) (f7 2417 (-27924) (-56651) (-70521) (-56347) 2701 1493) (f7 1208 2417 1208 (-86976) (-1208) (-924) 284) (f7 0 1208 0 (-73138) (-58965) (-30541) (-924)) (f7 0 0 (-1208) (-40865) (-1208) (-924) 0) (f7 0 0 0 (-1208) 0 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 85434 0 0 93882 0) (f7 76986 62906 54458 51642 54458 62906 76986) (f7 51642 37562 29114 26298 29114 37562 51642) (f7 31930 17850 9402 6586 9402 17850 31930) (f7 17850 3770 (-4678) (-7494) (-4678) 3770 17850) (f7 0 (-4678) (-13126) (-15942) (-13126) (-4678) 0) (f7 0 0 (-15942) (-18758) (-15942) 0 0)
private def a0 : Fin 7 → ℤ := f7 1101 (-5281) 1591 64 0 (-1527) 490
private def a1 : Fin 7 → ℤ := f7 2629 1101 3118 1591 1527 0 2017
private def a2 : Fin 7 → ℤ := f7 124 (-1676) 0 (-1079) (-1591) (-1079) (-488)
private def b0 : Fin 7 → ℤ := f7 33067 32399 37988 37320 38420 37752 38919
private def b1 : Fin 7 → ℤ := f7 (-8179) (-7112) (-1523) (-2191) (-1090) (-1758) (-591)
private def b2 : Fin 7 → ℤ := f7 512 0 512 433 (-591) 341 2057
private def a3 : Fin 7 → ℤ := f7 (-1536) 0 3813 5558 16310 30134 47030
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-5935)
private def a5 : Fin 7 → ℤ := f7 19020 22722 22722 22722 21852 19813 22722
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-5943)
private def b3 : Fin 7 → ℤ := f7 38613 38784 38613 38784 38955 39125 39296
private def b4 : Fin 7 → ℤ := f7 (-16027) (-15857) (-15686) (-16966) (-15686) (-15515) (-24514)
private def b5 : Fin 7 → ℤ := f7 (-512) (-341) (-6747) (-341) (-171) 0 171
private def b6 : Fin 7 → ℤ := f7 (-512) (-683) (-512) (-341) (-171) 0 (-171)
private def b7 : Fin 7 → ℤ := f7 (-8867) (-171) 0 (-171) 0 171 0
private def a8 : Fin 7 → ℤ := f7 1063 892 721 551 0 (-171) (-4787)
private def a9 : Fin 7 → ℤ := f7 1024 853 683 341 171 0 (-551)
private def a10 : Fin 7 → ℤ := f7 683 512 (-39) (-589) (-760) (-931) (-1272)
private def a11 : Fin 7 → ℤ := f7 1233 683 512 341 0 (-171) (-341)
private def a12 : Fin 7 → ℤ := f7 (-969) 683 512 171 0 (-171) (-1822)
private def a13 : Fin 7 → ℤ := f7 (-129) 0 (-929) (-1372) (-1386) (-1257) (-2759)
private def a14 : Fin 7 → ℤ := f7 1243 1372 (-2632) 0 (-14) (-458) (-1386)
private def a15 : Fin 7 → ℤ := f7 110 311 512 427 0 (-427) (-1605)
private def a16 : Fin 7 → ℤ := f7 0 (-2513) (-1605) (-2032) (-3196) (-1916) (-1715)
private def b8 : Fin 7 → ℤ := f7 (-15912) (-16262) (-16703) (-17052) (-17499) (-17849) (-16874)
private def b9 : Fin 7 → ℤ := f7 1936 171 653 699 349 0 (-441)
private def b10 : Fin 7 → ℤ := f7 39 116 658 (-366) 658 457 (-823)
private def b11 : Fin 7 → ℤ := f7 0 (-1280) (-1481) (-457) (-1481) (-939) (-861)
private def a17 : Fin 7 → ℤ := f7 (-1289) (-1210) (-286) (-207) 0 (-2267) (-4535)
private def a18 : Fin 7 → ℤ := f7 (-79) 0 (-2267) (-4535) (-6802) (-8338) (-8259)
private def a19 : Fin 7 → ℤ := f7 4464 5388 4882 4962 4456 4535 2267
private def a20 : Fin 7 → ℤ := f7 (-17961) (-14641) (-6821) (-4395) (-4315) (-4108) (-4029)
private def a21 : Fin 7 → ℤ := f7 (-32233) (-16625) (-17131) (-17051) (-17557) (-17478) (-19014)
private def a22 : Fin 7 → ℤ := f7 16198 15692 15771 15205 14693 15205 15631
private def b12 : Fin 7 → ℤ := f7 0 (-5669) (-3407) 10112 16725 24448 (-30045)
private def b13 : Fin 7 → ℤ := f7 1320 3581 (-2088) 5635 12248 25768 28029
private def b14 : Fin 7 → ℤ := f7 (-24146) (-23549) (-24061) (-24573) (-24061) (-23549) (-36046)
private def b15 : Fin 7 → ℤ := f7 (-2048) (-1536) (-1024) (-1615) (-2088) (-2560) (-1024)
private def b16 : Fin 7 → ℤ := f7 (-3072) (-1536) (-2048) (-2560) (-2048) (-1536) (-2048)
private def b17 : Fin 7 → ℤ := f7 3584 3072 2560 3072 2645 1536 2560
private def a23 : Fin 7 → ℤ := f7 605 815 0 388 (-124) 1272 457
private def a24 : Fin 7 → ℤ := f7 (-1528) (-1319) (-1955) (-1745) (-2645) (-683) (-1497)
private def a25 : Fin 7 → ℤ := f7 1412 900 1288 473 (-303) 1536 1745
private def b18 : Fin 7 → ℤ := f7 (-19488) (-18976) (-19488) (-18976) (-19488) (-18673) (-19449)
private def b19 : Fin 7 → ℤ := f7 (-512) (-264) (-776) 0 (-776) 39 (-473)
private def b20 : Fin 7 → ℤ := f7 0 (-776) 0 (-512) (-2009) (-473) 39
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a19 (xIdx s) + b14 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a20 (xIdx s) + b15 (yIdx s)
  | 10 => a15 (xIdx s) + b10 (yIdx s)
  | 12 => a23 (xIdx s) + b18 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s)
  | 14 => m7 s + a17 (xIdx s) + b12 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b8 (yIdx s)
  | 22 => m17 s
  | 24 => a21 (xIdx s) + b16 (yIdx s)
  | 25 => a24 (xIdx s) + b19 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a18 (xIdx s) + b13 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a16 (xIdx s) + b11 (yIdx s)
  | 33 => m12 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b17 (yIdx s)
  | 37 => m14 s
  | 38 => a25 (xIdx s) + b20 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b9 (yIdx s)
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 4 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 3 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 192 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 192 * ((0 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 117 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 98 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 236 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -864 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 302 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 44237 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m17 s0 - 704 * ((-6 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -18758 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 19 * s ^ 2), (7, a2, 0, fun s => 128 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1947 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 384 * s ^ 2), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 21186 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 137 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1577 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun s => 17 * s ^ 2), (10, a15, 0, fun _ => 0), (32, a16, 0, fun s => 320 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -1431 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, 4, fun _ => 0), (29, a18, 0, fun _ => 0), (4, a19, 0, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 128 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 384 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 606 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 19 * s ^ 2), (7, b2, 2, fun s => 128 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 37759 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, 2, fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 42 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 23101 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b8, 0, fun _ => 0), (43, b9, 0, fun s => 12 * s ^ 2), (10, b10, 0, fun _ => 0), (32, b11, 0, fun s => 320 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -15738 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b12, 6, fun _ => 0), (29, b13, 0, fun s => 138 * s ^ 2), (4, b14, 0, fun _ => 0), (9, b15, 0, fun _ => 0), (24, b16, 0, fun _ => 0), (34, b17, 0, fun s => 128 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 131 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b18, 0, fun _ => 0), (25, b19, 0, fun _ => 0), (38, b20, 0, fun s => 384 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -19449 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 3611154 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 3636214 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 4) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq45 : q 45 = 3) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7247368 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 64 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 192 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_4, Xf_42, Yf_4, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 117 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 98 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 236 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -864 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 302 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 44237 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : m17 (q 22) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -18758 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_3, Yf_3]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (19 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2) ≤ 1947 := by
    convert chainVal_zero_le_dpList xq sx0 1947 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (384 * Sx q 21 ^ 2) ≤ 21186 := by
    convert chainVal_zero_le_dpList xq sx1 21186 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (137 * Sx q 7 ^ 2) ≤ 1577 := by
    convert chainVal_zero_le_dpList xq sx2 1577 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_4, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) - (17 * Sx q 22 ^ 2 + 320 * Sx q 11 ^ 2) ≤ -1431 := by
    convert chainVal_zero_le_dpList xq sx3 (-1431) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 606 := by
    convert chainVal_zero_le_dpList xq sx5 606 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (19 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2) ≤ 37759 := by
    convert chainVal_zero_le_dpList yq sy0 37759 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (42 * Sy q 7 ^ 2) ≤ 23101 := by
    convert chainVal_zero_le_dpList yq sy1 23101 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_4, Yf_42]; ring
  have hcy_3 : (b8 (yq 21) + b9 (yq 43) + b10 (yq 10) + b11 (yq 32)) - (12 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2) ≤ -15738 := by
    convert chainVal_zero_le_dpList yq sy3 (-15738) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b12 (yq 14) + b13 (yq 29) + b14 (yq 4) + b15 (yq 9) + b16 (yq 24) + b17 (yq 34)) - (138 * Sy q 15 ^ 2 + 128 * Sy q 5 ^ 2) ≤ 131 := by
    convert chainVal_zero_le_dpList yq sy4 131 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b18 (yq 12) + b19 (yq 25) + b20 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ -19449 := by
    convert chainVal_zero_le_dpList yq sy5 (-19449) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) + (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 21) + b9 (yq 43) + b10 (yq 10) + b11 (yq 32)) + (b12 (yq 14) + b13 (yq 29) + b14 (yq 4) + b15 (yq 9) + b16 (yq 24) + b17 (yq 34)) + (b18 (yq 12) + b19 (yq 25) + b20 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a19 (xq 4) + b14 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a20 (xq 9) + b15 (yq 9)) + (a15 (xq 10) + b10 (yq 10)) + 0 + (a23 (xq 12) + b18 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13)) + (m7 (q 14) + a17 (xq 14) + b12 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (a3 (xq 20) + a10 (xq 20) + b3 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b8 (yq 21)) + (m17 (q 22)) + 0 + (a21 (xq 24) + b16 (yq 24)) + (a24 (xq 25) + b19 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a18 (xq 29) + b13 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a16 (xq 32) + b11 (yq 32)) + (m12 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a22 (xq 34) + b6 (yq 34) + b17 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a25 (xq 38) + b20 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b9 (yq 43)) + 0 + 0 + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 192 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 117 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 236 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 302 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 19 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 384 * Sx q 21 ^ 2 + 137 * Sx q 7 ^ 2 + 17 * Sx q 22 ^ 2 + 320 * Sx q 11 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 19 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 42 * Sy q 7 ^ 2 + 12 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2 + 138 * Sy q 15 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 1280 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 15), sq_nonneg (Sy q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 21), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_3, hcy_4, hcy_5]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-3755) (-2219) (-1707) 698 (-1286) 0 0) (f7 6101 3008 1 347 66976 0 0) (f7 1 1 (-1605) 67808 (-1333) 68640 1) (f7 10080 (-859) 115776 0 2501 3179 50240) (f7 (-3755) 35157 (-3755) 12093 5216 1467 6565) (f7 116928 (-3755) 2474 3909 78624 (-3755) 118080) (f7 (-3755) 18826 71136 4907 (-3755) 129600 (-410))
private def V : Fin 49 → ℤ := f49 (f7 0 0 32134 28363 0 47760 0) (f7 45394 25003 14822 12075 14822 25003 47435) (f7 32491 14822 6891 5323 6891 14822 32747) (f7 29003 12075 5323 3755 5323 12133 28790) (f7 33055 15078 6891 5323 6891 15078 33259) (f7 0 25259 15136 12214 15078 25259 0) (f7 0 0 33317 29030 33122 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 6586 6485 0 2576 0) (f7 4942 5973 4538 3413 4538 5973 2901) (f7 6229 4538 853 (-1451) 853 4538 5973) (f7 5845 3413 (-1451) (-3755) (-1451) 3355 6058) (f7 5665 4282 853 (-1451) 853 4282 5461) (f7 0 5717 4224 3274 4282 5717 0) (f7 0 0 5403 5818 5598 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-5333) (-5653) 0 (-5909) 0) (f7 (-4117) (-4693) (-5141) (-5461) (-5653) (-5909) (-6229)) (f7 (-3797) (-4373) (-4821) (-5141) (-5461) (-5845) (-6165)) (f7 (-3349) (-3925) (-4373) (-4821) (-5205) (-5653) (-5973)) (f7 (-2773) (-3349) (-3925) (-4373) (-4885) (-5333) (-5653)) (f7 0 (-2773) (-3349) (-3861) (-4437) (-4885) 0) (f7 0 0 (-2645) (-3285) (-3861) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 405 597 0 (-4592) 0) (f7 (-43) 405 213 405 (-69) 1941 (-4267)) (f7 149 (-43) (-2795) (-4779) (-2795) (-69) (-235)) (f7 (-43) (-875) (-43) (-6763) (-4779) (-933) 3285) (f7 (-235) (-43) (-2795) (-4779) 1557 (-325) (-747)) (f7 0 176 (-384) (-1013) (-325) 149 0) (f7 0 0 1328 2261 (-609) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 208 427 0 (-4763) 0) (f7 (-2396) 235 (-240) (-1045) (-240) 235 3115) (f7 (-21) (-213) (-2965) (-4949) 619 (-240) 2923) (f7 (-213) (-1045) (-4949) 235 811 (-1104) 0) (f7 (-405) (-213) (-2965) (-4949) (-2965) (-496) (-917)) (f7 0 (-21) (-555) (-1184) (-496) (-21) 0) (f7 0 0 1131 1963 2539 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 10780 10582 0 13468 0) (f7 6824 7183 5391 4169 5454 7270 13202) (f7 7758 5396 1353 (-1048) 1416 5483 7555) (f7 7277 4174 (-1048) (-3448) (-984) 4203 7544) (f7 7196 5141 1355 (-1046) 1418 5229 7045) (f7 0 6930 5080 4034 5201 7018 0) (f7 0 0 6930 7249 7189 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 (-2688) (-2048) 0 0 0) (f7 (-4352) (-4224) (-3840) (-3200) (-2313) (-1417) (-265)) (f7 (-5248) (-5120) (-4736) (-4105) (-3465) (-2569) (-1417)) (f7 (-5888) (-5760) (-5385) (-5001) (-4361) (-3465) (-2313)) (f7 (-6272) (-6153) (-6025) (-5641) (-5001) (-4105) (-2953)) (f7 0 (-6537) (-6409) (-6025) (-5385) (-4489) 0) (f7 0 0 (-6537) (-6153) (-5513) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 3456 2496 0 1728 0) (f7 5568 3840 2496 1536 960 768 960) (f7 4992 3264 1920 960 384 192 384) (f7 4800 3072 1728 768 192 0 192) (f7 4992 3264 1920 960 384 192 384) (f7 0 3840 2496 1536 960 768 0) (f7 0 0 3456 2496 1920 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 11071 8020 0 15802 0) (f7 15802 12384 7300 3226 7105 2265 15802) (f7 15802 9663 2328 (-2924) 2133 (-456) 339) (f7 15802 8921 408 (-4844) 213 (-1256) 808) (f7 15802 9971 2892 (-2360) 2697 (-148) 391) (f7 0 15802 10660 6761 10523 5683 0) (f7 0 0 15802 13268 15802 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 3673 2516 0 (-750) 0) (f7 3291 439 (-3452) 1358 (-3648) 432 663) (f7 811 (-4763) (-10904) (-14020) (-11100) (-263) (-32)) (f7 68 (-6248) (-13568) (-16683) (-13764) (-6313) (-263)) (f7 759 (-4507) (-10392) 200 (-32) (-263) (-32)) (f7 0 926 (-3974) 0 (-4111) (-32) 0) (f7 0 0 463 232 463 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 580 (-333) 0 1358 0) (f7 1844 3905 (-4900) (-6836) 432 200 (-784)) (f7 3936 2779 (-11136) 432 (-263) (-495) (-263)) (f7 (-164) (-6479) (-13800) (-16915) (-13995) (-726) (-495)) (f7 2084 (-4738) 232 0 (-263) (-4745) (-263)) (f7 0 695 0 (-232) 0 (-232) 0) (f7 0 0 232 0 232 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-4608) (-256) 0 (-12459) 0) (f7 (-10092) (-768) (-256) 240 (-256) (-2661) (-12133)) (f7 (-4965) (-256) 256 (-1125) (-101) (-256) (-5221)) (f7 (-4069) 0 (-1125) (-2149) (-1125) 0 (-3856)) (f7 (-5529) (-512) 0 512 (-101) (-512) (-5733)) (f7 0 (-2917) (-571) 0 (-512) (-411) 0) (f7 0 0 (-5792) (-4096) (-5596) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 1024 411 0 (-5547) 0) (f7 (-3180) 411 512 0 512 1024 1536) (f7 1024 512 0 (-3429) 0 512 (-613)) (f7 512 0 (-3429) (-5221) (-3429) 0 512) (f7 (-921) 256 (-1637) (-3429) (-256) 256 (-1125)) (f7 0 768 256 (-240) 256 768 0) (f7 0 0 768 256 768 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-464) 112 0 (-11067) 0) (f7 112 (-1909) 112 688 112 (-464) 112) (f7 (-3957) 112 688 112 688 112 (-464)) (f7 (-3189) 139 715 0 1008 432 (-2976)) (f7 341 (-144) 139 (-144) 432 (-144) (-720)) (f7 0 (-2165) (-144) 0 (-144) (-720) 0) (f7 0 0 (-4784) (-576) (-720) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 720 576 0 1296 0) (f7 1296 720 144 0 144 720 (-4565)) (f7 (-85) 144 (-2389) 144 (-139) 144 (-341)) (f7 (-85) (-597) (-1008) (-6229) (-4309) (-139) 128) (f7 464 (-112) (-688) (-112) (-2389) (-112) (-853)) (f7 0 464 (-112) (-688) (-112) 464 0) (f7 0 0 464 (-112) 464 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 320 640 0 640 0) (f7 0 (-1195) 0 320 0 320 640) (f7 (-320) (-3637) (-8421) 640 320 595 915) (f7 0 (-320) (-10315) 320 0 275 128) (f7 (-320) 0 320 (-11147) 320 (-512) (-832)) (f7 0 320 640 320 (-3333) (-832) 0) (f7 0 0 960 543 223 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 97 (-320) 0 (-320) 0) (f7 1472 640 (-7775) (-10153) (-7743) 0 320) (f7 512 320 (-13707) 320 (-13675) 320 640) (f7 (-275) 45 320 (-21199) (-17609) 640 320) (f7 (-595) (-7279) (-14249) (-17807) 0 960 640) (f7 0 0 320 0 320 640 0) (f7 0 0 0 (-1065) 0 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 213 (-720) 0 (-8213) 0) (f7 (-5847) (-336) 917 944 917 (-336) 917) (f7 (-1872) 917 944 (-1488) 213 917 (-2128)) (f7 (-1360) 688 1648 944 (-1488) 630 (-1147)) (f7 (-2436) 661 (-80) (-1488) (-80) 661 (-43)) (f7 0 (-43) 661 1365 661 (-592) 0) (f7 0 0 (-43) 2069 1365 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 (-1365) (-2069) 0 747 0) (f7 747 43 (-1008) (-2005) (-661) 43 (-3669)) (f7 43 (-1008) (-4309) (-6485) (-4309) (-661) (-213)) (f7 74 (-2005) (-6485) (-8661) (-1648) (-2064) 0) (f7 (-213) (-917) (-213) (-240) (-944) (-917) (-725)) (f7 0 (-213) (-917) (-944) (-917) (-213) 0) (f7 0 0 (-213) (-240) (-213) 0 0)
private def a0 : Fin 7 → ℤ := f7 85 (-1540) (-77) (-485) (-589) (-1332) (-751)
private def a1 : Fin 7 → ℤ := f7 1449 1040 1287 879 775 0 613
private def a2 : Fin 7 → ℤ := f7 357 (-128) 0 (-384) (-564) (-384) (-478)
private def b0 : Fin 7 → ℤ := f7 13175 13218 13370 13413 13566 13225 13761
private def b1 : Fin 7 → ℤ := f7 (-50) (-7) 145 188 341 0 536
private def b2 : Fin 7 → ℤ := f7 128 0 128 196 324 0 341
private def a3 : Fin 7 → ℤ := f7 (-384) 0 1152 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-112) (-112) (-112) (-128) (-112) (-112) (-112)
private def a5 : Fin 7 → ℤ := f7 213 (-997) 213 213 0 213 213
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 13552 13562 13610 13658 13706 13754 13802
private def b4 : Fin 7 → ℤ := f7 (-155) (-107) (-59) (-48) 0 (-107) 96
private def b5 : Fin 7 → ℤ := f7 (-203) (-192) (-144) (-96) (-48) 0 48
private def b6 : Fin 7 → ℤ := f7 59 69 117 165 213 261 309
private def b7 : Fin 7 → ℤ := f7 (-155) (-107) (-59) (-48) 0 48 0
private def a8 : Fin 7 → ℤ := f7 9381 9274 9168 9061 8869 7808 8570
private def a9 : Fin 7 → ℤ := f7 171 64 (-43) (-192) (-299) (-405) (-597)
private def a10 : Fin 7 → ℤ := f7 21 (-85) (-661) (-853) (-960) (-1067) (-1216)
private def a11 : Fin 7 → ℤ := f7 597 405 299 107 (-43) (-149) (-256)
private def a12 : Fin 7 → ℤ := f7 (-896) 448 256 107 0 (-107) (-683)
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-2357)
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 139 192 48 (-747) 0 (-411) (-731)
private def a14 : Fin 7 → ℤ := f7 0 64 (-1145) (-667) (-603) (-923) (-859)
private def a15 : Fin 7 → ℤ := f7 (-923) (-1067) (-1013) (-1115) (-1269) (-1205) (-1616)
private def a16 : Fin 7 → ℤ := f7 1205 795 475 539 (-59) 283 336
private def b13 : Fin 7 → ℤ := f7 272 (-32) (-85) 0 (-133) (-48) 53
private def b14 : Fin 7 → ℤ := f7 (-443) (-901) (-816) (-715) (-848) (-763) (-816)
private def b15 : Fin 7 → ℤ := f7 0 85 171 37 139 85 (-2389)
private def b16 : Fin 7 → ℤ := f7 539 219 165 267 47 219 304
private def a17 : Fin 7 → ℤ := f7 2111 633 0 (-1024) (-564) (-3040) (-3804)
private def a18 : Fin 7 → ℤ := f7 594 256 (-1222) (-1855) (-2081) (-2419) (-1120)
private def a19 : Fin 7 → ℤ := f7 4 33 2 (-30) (-61) (-93) (-124)
private def a20 : Fin 7 → ℤ := f7 (-2760) (-60) (-91) (-123) (-93) (-63) (-95)
private def a21 : Fin 7 → ℤ := f7 (-1280) (-1185) (-1217) (-1248) (-1280) (-1324) (-1343)
private def a22 : Fin 7 → ℤ := f7 1343 887 1280 1185 1057 1185 1215
private def b17 : Fin 7 → ℤ := f7 (-3173) (-1924) (-196) 2113 0 8194 12034
private def b18 : Fin 7 → ℤ := f7 (-9609) (-7880) (-5571) (-2755) 510 4350 5598
private def b19 : Fin 7 → ℤ := f7 119 121 32 58 32 63 0
private def b20 : Fin 7 → ℤ := f7 (-158) (-126) (-153) (-184) (-216) (-214) (-211)
private def b21 : Fin 7 → ℤ := f7 51 53 22 (-10) (-36) (-5) (-3061)
private def b22 : Fin 7 → ℤ := f7 (-53) (-417) (-116) (-143) (-219) (-347) (-380)
private def a23 : Fin 7 → ℤ := f7 (-928) (-1078) (-1222) (-1195) (-1478) (-1334) (-1616)
private def a24 : Fin 7 → ℤ := f7 528 400 117 261 0 144 (-139)
private def a25 : Fin 7 → ℤ := f7 (-139) (-421) (-496) (-539) (-688) (-677) (-805)
private def b23 : Fin 7 → ℤ := f7 (-3328) 0 27 0 27 0 27
private def b24 : Fin 7 → ℤ := f7 (-27) 0 (-27) 0 (-27) 0 (-27)
private def b25 : Fin 7 → ℤ := f7 1536 1563 1536 1563 1536 1461 1536
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a9 (xIdx s) + b4 (yIdx s) + b9 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a20 (xIdx s) + b20 (yIdx s)
  | 10 => a15 (xIdx s) + b15 (yIdx s)
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a8 (xIdx s) + b5 (yIdx s) + b8 (yIdx s)
  | 14 => m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 15 => m9 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 20 => a3 (xIdx s) + a10 (xIdx s) + b3 (yIdx s) + b10 (yIdx s)
  | 21 => m15 s + a13 (xIdx s) + b13 (yIdx s)
  | 22 => m17 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m3 s
  | 29 => m1 s + m5 s + m8 s + a18 (xIdx s) + b18 (yIdx s)
  | 31 => m10 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a16 (xIdx s) + b16 (yIdx s)
  | 33 => m12 s
  | 34 => a6 (xIdx s) + a11 (xIdx s) + a22 (xIdx s) + b6 (yIdx s) + b11 (yIdx s) + b22 (yIdx s)
  | 37 => m14 s
  | 38 => a25 (xIdx s) + b25 (yIdx s)
  | 43 => m16 s + a14 (xIdx s) + b14 (yIdx s)
  | 45 => m18 s
  | 48 => a7 (xIdx s) + a12 (xIdx s) + b7 (yIdx s) + b12 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 27 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 4 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (!(i.val == 45 && s.val == 2)) && (!(i.val == 45 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 48 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 6803 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 48 * ((0 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 15802 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 57 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -192 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 80 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 320 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 6 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 4 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 96 * s ^ 2), (6, a4, (-6), fun _ => 0), (13, a5, 0, fun _ => 0), (34, a6, 0, fun _ => 0), (48, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -283 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a8, 0, fun _ => 0), (6, a9, 0, fun _ => 0), (20, a10, 0, fun _ => 0), (34, a11, 0, fun _ => 0), (48, a12, 0, fun s => 48 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 8870 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a13, 0, fun _ => 0), (43, a14, 0, fun _ => 0), (10, a15, 0, fun _ => 0), (32, a16, 0, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -666 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, 4, fun _ => 0), (29, a18, 0, fun s => 64 * s ^ 2), (4, a19, 0, fun _ => 0), (9, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -1472 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 6 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 14081 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun _ => 0), (6, b4, 2, fun _ => 0), (13, b5, 0, fun _ => 0), (34, b6, 0, fun _ => 0), (48, b7, 0, fun s => 12 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 13803 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b8, (-4), fun _ => 0), (6, b9, 0, fun _ => 0), (20, b10, 0, fun _ => 0), (34, b11, 0, fun _ => 0), (48, b12, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b13, 0, fun _ => 0), (43, b14, 0, fun _ => 0), (10, b15, 0, fun _ => 0), (32, b16, 0, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -85 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b17, 6, fun _ => 0), (29, b18, 0, fun s => 64 * s ^ 2), (4, b19, 0, fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1563 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 964636 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 807190 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq27 : q 27 = 4) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hne_45_2 : q 45 ≠ 2) (hne_45_3 : q 45 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 45 && (q i).val == 2)) = true := by
      by_cases hi : i = 45
      · subst hi; have : ((q 45).val == 2) = false := beq_false_of_ne (fun e => hne_45_2 (Fin.ext e)); simp [this]
      · have : (i.val == 45) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 45 && (q i).val == 3)) = true := by
      by_cases hi : i = 45
      · subst hi; have : ((q 45).val == 3) = false := beq_false_of_ne (fun e => hne_45_3 (Fin.ext e)); simp [this]
      · have : (i.val == 45) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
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
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1771826 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 6803 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_4, Xf_42, Yf_4, Yf_42]; linarith
  have h2d_15 : (m7 (q 14) + m8 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 15802 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 57 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -192 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 320 := by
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
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (6 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx0 4 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) - (96 * Sx q 21 ^ 2) ≤ -283 := by
    convert chainVal_zero_le_dpList xq sx1 (-283) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) - (48 * Sx q 7 ^ 2) ≤ 8870 := by
    convert chainVal_zero_le_dpList xq sx2 8870 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq27, hq41, Xf_4, Xf_42]; ring
  have hcx_3 : (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ -666 := by
    convert chainVal_zero_le_dpList xq sx3 (-666) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11]; ring
  have hcx_4 : (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -1472 := by
    convert chainVal_zero_le_dpList xq sx5 (-1472) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (6 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 14081 := by
    convert chainVal_zero_le_dpList yq sy0 14081 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) - (12 * Sy q 7 ^ 2) ≤ 13803 := by
    convert chainVal_zero_le_dpList yq sy1 13803 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq27, hq41, Yf_4, Yf_42]; ring
  have hcy_2 : (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) - (80 * Sy q 11 ^ 2) ≤ -85 := by
    convert chainVal_zero_le_dpList yq sy3 (-85) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 1563 := by
    convert chainVal_zero_le_dpList yq sy5 1563 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13)) + (m7 (q 14) + m8 (q 29)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 34) + a7 (xq 48)) + (a8 (xq 13) + a9 (xq 6) + a10 (xq 20) + a11 (xq 34) + a12 (xq 48)) + (a13 (xq 21) + a14 (xq 43) + a15 (xq 10) + a16 (xq 32)) + (a17 (xq 14) + a18 (xq 29) + a19 (xq 4) + a20 (xq 9) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 34) + b7 (yq 48)) + (b8 (yq 13) + b9 (yq 6) + b10 (yq 20) + b11 (yq 34) + b12 (yq 48)) + (b13 (yq 21) + b14 (yq 43) + b15 (yq 10) + b16 (yq 32)) + (b17 (yq 14) + b18 (yq 29) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a19 (xq 4) + b19 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a9 (xq 6) + b4 (yq 6) + b9 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a20 (xq 9) + b20 (yq 9)) + (a15 (xq 10) + b15 (yq 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a8 (xq 13) + b5 (yq 13) + b8 (yq 13)) + (m7 (q 14) + a17 (xq 14) + b17 (yq 14)) + (m9 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + (a3 (xq 20) + a10 (xq 20) + b3 (yq 20) + b10 (yq 20)) + (m15 (q 21) + a13 (xq 21) + b13 (yq 21)) + (m17 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m3 (q 26)) + 0 + 0 + (m1 (q 29) + m5 (q 29) + m8 (q 29) + a18 (xq 29) + b18 (yq 29)) + 0 + (m10 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a16 (xq 32) + b16 (yq 32)) + (m12 (q 33)) + (a6 (xq 34) + a11 (xq 34) + a22 (xq 34) + b6 (yq 34) + b11 (yq 34) + b22 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a25 (xq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a14 (xq 43) + b14 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a7 (xq 48) + a12 (xq 48) + b7 (yq 48) + b12 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 57 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 6 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 96 * Sx q 21 ^ 2 + 48 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 6 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 12 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 21)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L7

namespace L8
private def U : Fin 49 → ℤ := f49 (f7 (-13967) (-12431) (-11919) (-9533) (-14667) 0 (-16499)) (f7 (-4183) (-7404) 1 (-10729) 66976 0 1) (f7 1 2913 (-11781) 67808 (-12193) 68640 1) (f7 (-215) (-10373) 115776 (-11363) 0 (-7020) 0) (f7 (-13967) 22702 (-13967) 2825 (-4334) (-8840) 1) (f7 116928 (-13967) (-7148) (-5207) 78624 (-13967) 118080) (f7 (-13967) (-7054) 71136 (-5878) (-13967) 129600 (-10659))
private def V : Fin 49 → ℤ := f49 (f7 0 0 42614 38641 42539 57893 0) (f7 56766 35245 25128 22361 25053 35051 57798) (f7 43059 25165 17103 15535 17103 25053 43305) (f7 39373 22399 15535 13967 15535 22287 38841) (f7 43373 25329 17103 15535 17103 25217 43637) (f7 0 35363 25329 22507 25253 35251 0) (f7 0 0 43064 39005 42989 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-3894) (-3793) (-3819) (-3883) 0) (f7 (-6430) (-4269) (-5768) (-6873) (-5693) (-4075) (-7462)) (f7 (-4339) (-5805) (-9359) (-11663) (-9359) (-5693) (-4585)) (f7 (-4525) (-6911) (-11663) (-13967) (-11663) (-6799) (-3993)) (f7 (-4653) (-5969) (-9359) (-11663) (-9359) (-5857) (-4917)) (f7 0 (-4387) (-5969) (-7019) (-5893) (-4275) 0) (f7 0 0 (-4344) (-4157) (-4269) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 942 622 320 256 0) (f7 2286 1600 1024 576 256 64 0) (f7 2368 1664 1088 640 320 128 64) (f7 2560 1856 1280 832 512 320 256) (f7 2880 2176 1600 1152 832 640 576) (f7 0 2624 2048 1600 1280 1088 0) (f7 0 0 2624 2176 1856 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 310 732 386 (-4313) 0) (f7 (-768) 576 384 576 1152 2112 3456) (f7 192 0 192 0 960 1920 3264) (f7 0 (-192) (-4578) 0 1152 2112 532) (f7 (-192) 0 (-2594) (-4578) (-2594) 2688 4032) (f7 0 458 (-164) 0 2304 3264 0) (f7 0 0 (-139) 2304 3264 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-74) 384 960 1920 0) (f7 (-768) 192 0 192 768 1728 3072) (f7 (-192) (-384) (-2978) (-4962) (-2978) (-272) 2880) (f7 (-384) (-576) (-4962) 192 (-4962) 1728 3072) (f7 (-540) (-384) (-192) (-4962) (-2978) (-437) 3648) (f7 0 74 384 960 1920 3264 0) (f7 0 0 (-523) 1920 2880 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-1544) (-1246) (-1525) 3736 0) (f7 (-3640) (-2147) (-4058) (-4966) (-4039) (-2065) 3590) (f7 (-2204) (-4337) (-8304) (-10411) (-8360) (-4337) (-2618)) (f7 (-2152) (-5206) (-10370) (-12477) (-10426) (-5206) (-1787)) (f7 (-2536) (-4520) (-8322) (-10429) (-8378) (-4520) (-2967)) (f7 0 (-2682) (-4676) (-5529) (-4656) (-2682) 0) (f7 0 0 (-2682) (-2298) (-2662) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 122 762 1658 2810 0) (f7 (-1542) (-1414) (-1030) (-390) 506 1512 2664) (f7 (-2438) (-2310) (-1926) (-1286) (-536) 360 1512) (f7 (-3078) (-2950) (-2566) (-2072) (-1432) (-536) 616) (f7 (-3462) (-3334) (-3096) (-2712) (-2072) (-1176) (-24)) (f7 0 (-3608) (-3480) (-3096) (-2456) (-1560) 0) (f7 0 0 (-3608) (-3224) (-2584) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 532 352 532 0 0) (f7 1440 540 0 (-180) 0 180 0) (f7 1260 360 (-7673) (-10259) (-180) 0 180) (f7 1440 (-3746) 0 (-12817) (-360) (-180) 360) (f7 1980 (-2189) (-7312) 0 (-180) 0 540) (f7 0 1980 (-2332) (-3664) (-2332) 540 0) (f7 0 0 1260 1440 1260 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 13831 13651 13831 14371 0) (f7 15451 14551 14011 13831 14011 14191 14371) (f7 15631 14731 0 14011 13831 13659 13839) (f7 13258 14911 (-3076) 14191 13659 5270 13659) (f7 16351 9469 14911 (-2974) 13839 13659 13839) (f7 0 16351 9023 14911 14379 14199 0) (f7 0 0 14899 15811 15279 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 618 (-2252) 618 1747 0) (f7 1171 740 (-3584) (-7660) (-3584) 822 1747) (f7 1747 (-2310) (-8688) (-13964) (-8764) (-2310) 970) (f7 1747 (-3231) (-10807) (-16083) (-10882) (-3231) 1747) (f7 1747 (-2161) (-8375) (-13651) (-8450) (-2161) 952) (f7 0 1747 (-2658) (-6680) (-2658) 1747 0) (f7 0 0 1747 (-1037) 1747 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 640 100 640 1368 0) (f7 835 (-717) 2150 (-6468) (-4723) 391 (-423)) (f7 473 (-4706) (-10767) (-13712) (-10842) (-4745) 0) (f7 (-501) 1727 (-13859) (-16804) (-13934) (-6639) (-195)) (f7 2118 1141 (-10435) (-13380) (-227) (-195) 0) (f7 0 945 (-4735) 164 (-32) 0 0) (f7 0 0 554 359 554 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 1564 2150 1564 1368 0) (f7 835 3518 2150 1173 586 (-674) (-423)) (f7 3682 (-4706) (-10767) (-13712) 0 (-4745) 0) (f7 (-501) (-6600) 1141 (-16804) (-195) (-391) (-195)) (f7 491 1141 554 359 (-10511) (-195) 0) (f7 0 (-647) (-4735) 164 359 391 0) (f7 0 0 554 100 554 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-4913) (-3531) (-4838) (-12416) 0) (f7 (-11289) (-899) (-387) 125 (-312) (-2534) (-312)) (f7 (-5358) (-423) (-75) 437 200 (-312) 0) (f7 (-4263) (-75) 437 (-2186) (-1162) (-138) (-3732)) (f7 (-75) (-587) (-75) (-1162) 0 (-476) 36) (f7 0 (-2846) (-587) (-358) (-512) (-988) 0) (f7 0 0 (-5363) (-3896) (-5287) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-174) 870 1099 (-5373) 0) (f7 0 988 512 358 587 1099 587) (f7 (-36) 476 0 (-3335) 75 587 (-865)) (f7 (-292) (-118) 312 (-5127) (-437) 75 587) (f7 0 312 (-1543) (-437) 75 423 (-1196)) (f7 0 824 312 (-125) 387 899 0) (f7 0 0 824 75 (-548) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-3221) (-1968) 164 (-10340) 0) (f7 (-9213) (-1291) 665 1040 740 (-1098) 740) (f7 (-3666) 629 1205 1781 530 740 164) (f7 300 876 (-622) (-1774) (-622) 1152 (-2168)) (f7 (-3979) 464 676 100 676 576 (-4244)) (f7 0 (-1410) 464 676 540 0 0) (f7 0 0 (-3671) 100 (-3595) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 36 (-100) 112 688 0) (f7 (-4273) 0 (-540) (-1260) (-464) 112 688) (f7 (-1031) (-576) (-2978) (-100) (-2978) (-464) (-1277)) (f7 (-576) (-1152) (-4898) (-6818) (-4898) (-876) (-300)) (f7 (-164) (-740) (-2978) (-4898) (-1205) (-629) (-53)) (f7 0 (-164) (-740) (-1406) (-665) (-89) 0) (f7 0 0 (-164) (-464) (-960) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-126) 10 147 283 0) (f7 0 (-136) 0 147 283 147 (-1832)) (f7 (-136) (-3693) (-8390) 10 147 283 147) (f7 (-1296) (-5415) 0 147 283 147 10) (f7 (-136) 0 147 (-10986) 147 (-262) (-398)) (f7 0 (-136) (-3807) 147 10 (-398) 0) (f7 0 0 (-126) 10 147 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 14211 14347 14484 14620 0) (f7 14892 14484 14347 4644 14347 14484 14630) (f7 14484 14347 (-197) 14347 0 7309 14494) (f7 14347 14211 (-2650) (-5919) (-2453) 6054 14630) (f7 14211 6912 75 14347 272 14630 14494) (f7 0 14211 6690 4675 14347 14494 0) (f7 0 0 14211 14347 14484 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 (-2481) (-788) (-254) (-8832) 0) (f7 125 (-1063) 125 (-84) 236 (-870) (-8736)) (f7 (-121) 125 829 (-2186) (-778) 236 (-3172)) (f7 (-825) (-121) 125 (-3594) 1408 (-10) (-1684)) (f7 (-3239) (-75) 629 0 704 36 (-668)) (f7 0 (-779) (-75) (-230) 0 (-1070) 0) (f7 0 0 (-2931) (-934) (-2855) 0 0)
private def m19 : Fin 49 → ℤ := f49 (f7 0 0 704 934 779 1483 0) (f7 0 668 0 230 75 779 1483) (f7 668 (-36) (-704) 0 (-629) 75 779) (f7 714 (-704) (-1408) (-704) (-125) (-1433) 825) (f7 (-54) (-236) (-704) (-125) (-3737) (-619) (-318)) (f7 0 468 (-730) 84 (-655) 579 0) (f7 0 0 254 788 579 0 0)
private def a0 : Fin 7 → ℤ := f7 182 (-169) (-20) 0 (-351) (-357) (-182)
private def a1 : Fin 7 → ℤ := f7 (-385) 188 337 357 5 0 175
private def a2 : Fin 7 → ℤ := f7 315 100 (-284) (-469) (-331) (-203) (-49)
private def b0 : Fin 7 → ℤ := f7 (-24) (-151) 51 (-75) 127 0 202
private def b1 : Fin 7 → ℤ := f7 (-293) (-420) (-217) (-344) (-142) (-269) (-66)
private def b2 : Fin 7 → ℤ := f7 128 0 128 75 203 587 660
private def a3 : Fin 7 → ℤ := f7 0 384 1435 3254 5942 9297 13420
private def a4 : Fin 7 → ℤ := f7 6413 6248 6543 6491 6543 6543 6442
private def a5 : Fin 7 → ℤ := f7 0 (-392) 0 0 (-101) (-409) (-202)
private def a6 : Fin 7 → ℤ := f7 (-6774) (-6644) (-6644) (-6846) (-6644) (-8359) (-6745)
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 13568 9216 5888 3072 1280 0 (-256)
private def b4 : Fin 7 → ℤ := f7 0 (-128) 0 (-128) 0 (-128) 0
private def b5 : Fin 7 → ℤ := f7 (-783) (-911) (-783) (-911) (-783) (-911) (-783)
private def b6 : Fin 7 → ℤ := f7 0 (-128) 0 (-176) 0 (-128) 0
private def b7 : Fin 7 → ℤ := f7 128 0 128 0 128 0 128
private def b8 : Fin 7 → ℤ := f7 0 (-128) 0 (-128) 0 (-128) 0
private def a9 : Fin 7 → ℤ := f7 272 94 (-60) (-190) (-320) (-449) (-704)
private def a10 : Fin 7 → ℤ := f7 0 (-130) (-260) (-437) (-591) (-721) (-827)
private def a11 : Fin 7 → ℤ := f7 0 (-166) (-331) (-425) (-496) (-661) (-827)
private def a12 : Fin 7 → ℤ := f7 340 270 105 (-1167) (-1237) (-1402) (-1864)
private def a13 : Fin 7 → ℤ := f7 757 591 425 260 94 0 (-70)
private def a14 : Fin 7 → ℤ := f7 (-663) 166 295 201 131 (-34) (-532)
private def b9 : Fin 7 → ℤ := f7 (-55) (-528) (-75) (-50) 0 26 75
private def b10 : Fin 7 → ℤ := f7 (-131) (-2314) (-151) (-125) (-75) (-50) 0
private def b11 : Fin 7 → ℤ := f7 (-226) (-189) (-151) (-113) (-75) (-38) 0
private def b12 : Fin 7 → ℤ := f7 2730 2767 2805 2843 2881 2918 2956
private def b13 : Fin 7 → ℤ := f7 (-2767) (-2730) (-2692) (-2654) (-2616) (-2579) (-2541)
private def b14 : Fin 7 → ℤ := f7 (-226) (-113) (-75) (-38) 0 38 0
private def a15 : Fin 7 → ℤ := f7 90 (-46) (-182) 49 (-87) (-223) (-359)
private def a16 : Fin 7 → ℤ := f7 545 409 272 (-731) 0 231 95
private def a17 : Fin 7 → ℤ := f7 (-207) (-159) (-21) (-103) (-185) (-305) (-625)
private def a18 : Fin 7 → ℤ := f7 440 10 0 (-82) (-313) (-117) 21
private def b15 : Fin 7 → ℤ := f7 394 207 197 10 0 (-366) (-376)
private def b16 : Fin 7 → ℤ := f7 300 (-66) (-75) (-263) (-272) (-459) (-469)
private def b17 : Fin 7 → ℤ := f7 (-348) (-174) 0 (-80) 75 (-62) (-2376)
private def b18 : Fin 7 → ℤ := f7 (-5) 64 0 156 75 249 423
private def a19 : Fin 7 → ℤ := f7 1592 720 313 (-512) 0 (-406) 13
private def a20 : Fin 7 → ℤ := f7 406 0 (-872) (-1278) (-1186) (-1592) (-1173)
private def a21 : Fin 7 → ℤ := f7 0 271 271 289 289 289 (-2773)
private def a22 : Fin 7 → ℤ := f7 (-1126) (-1126) (-855) (-1221) (-837) (-709) (-438)
private def a23 : Fin 7 → ℤ := f7 (-724) (-453) (-435) (-435) (-435) (-435) (-435)
private def a24 : Fin 7 → ℤ := f7 0 0 18 18 36 79 435
private def b19 : Fin 7 → ℤ := f7 0 (-608) 296 2628 371 (-496) 532
private def b20 : Fin 7 → ℤ := f7 (-8654) (-8370) (-6039) (-6027) (-5743) (-2115) (-1211)
private def b21 : Fin 7 → ℤ := f7 0 2860 2868 2916 2944 2971 18
private def b22 : Fin 7 → ℤ := f7 0 28 56 (-269) 112 139 167
private def b23 : Fin 7 → ℤ := f7 251 279 307 335 363 391 418
private def b24 : Fin 7 → ℤ := f7 (-223) (-200) (-167) (-139) (-112) (-240) (-112)
private def a25 : Fin 7 → ℤ := f7 (-14207) (-11473) (-11555) (-11509) (-11719) (-11673) (-14571)
private def a26 : Fin 7 → ℤ := f7 (-7304) (-7258) (-7725) (-7423) (-7505) (-7459) (-7669)
private def a27 : Fin 7 → ℤ := f7 364 154 (-189) 118 164 (-46) 0
private def b25 : Fin 7 → ℤ := f7 0 (-10) 56 46 112 102 167
private def b26 : Fin 7 → ℤ := f7 (-66) 0 (-10) 56 46 112 102
private def b27 : Fin 7 → ℤ := f7 (-223) (-158) (-167) (-102) (-112) (-46) (-56)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a21 (xIdx s) + b21 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a11 (xIdx s) + b4 (yIdx s) + b11 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a22 (xIdx s) + b22 (yIdx s)
  | 10 => a17 (xIdx s) + b17 (yIdx s)
  | 12 => a25 (xIdx s) + b25 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 14 => m8 s + a19 (xIdx s) + b19 (yIdx s)
  | 15 => m10 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m12 s
  | 18 => m14 s
  | 20 => a3 (xIdx s) + a12 (xIdx s) + b3 (yIdx s) + b12 (yIdx s)
  | 21 => m16 s + a15 (xIdx s) + b15 (yIdx s)
  | 22 => m18 s
  | 24 => a23 (xIdx s) + b23 (yIdx s)
  | 25 => a26 (xIdx s) + b26 (yIdx s)
  | 26 => m3 s
  | 27 => m7 s + a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | 29 => m1 s + m5 s + m9 s + a20 (xIdx s) + b20 (yIdx s)
  | 31 => m11 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a18 (xIdx s) + b18 (yIdx s)
  | 33 => m13 s
  | 34 => a7 (xIdx s) + a13 (xIdx s) + a24 (xIdx s) + b7 (yIdx s) + b13 (yIdx s) + b24 (yIdx s)
  | 37 => m15 s
  | 38 => a27 (xIdx s) + b27 (yIdx s)
  | 43 => m17 s + a16 (xIdx s) + b16 (yIdx s)
  | 45 => m19 s
  | 48 => a8 (xIdx s) + a14 (xIdx s) + b8 (yIdx s) + b14 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (!(i.val == 27 && s.val == 2)) && (!(i.val == 27 && s.val == 4))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -3883 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 48 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 45 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 14011 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 1747 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 48 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 232 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 34 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 14359 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m18 s0 + m19 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 15 * s ^ 2), (7, a2, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -232 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 96 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -101 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun s => 2 * s ^ 2), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 41 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 35 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun s => 45 * s ^ 2), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 80 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 5 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, 4, fun _ => 0), (29, a20, 0, fun s => 44 * s ^ 2), (4, a21, 0, fun _ => 0), (9, a22, 0, fun _ => 0), (24, a23, 0, fun _ => 0), (34, a24, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -159 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a25, 0, fun _ => 0), (25, a26, 0, fun _ => 0), (38, a27, 0, fun s => 96 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -18813 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 15 * s ^ 2), (7, b2, 2, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 2 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 96 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -1039 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun s => 2 * s ^ 2), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun s => 9 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 27 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun s => 45 * s ^ 2), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 80 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 4 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 6, fun _ => 0), (29, b20, 0, fun s => 64 * s ^ 2), (4, b21, 0, fun _ => 0), (9, b22, 0, fun _ => 0), (24, b23, 0, fun _ => 0), (34, b24, 0, fun s => 32 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b25, 0, fun _ => 0), (25, b26, 0, fun _ => 0), (38, b27, 0, fun s => 96 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 574814 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1249407 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) (hne_27_2 : q 27 ≠ 2) (hne_27_4 : q 27 ≠ 4) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 27 && (q i).val == 4)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 4) = false := beq_false_of_ne (fun e => hne_27_4 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1824221 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -3883 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (0 + X (q 9) + X (q 29)) ^ 2 + (0 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : (m6 (q 13) + m7 (q 27)) - 45 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 14011 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : (m8 (q 14) + m9 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 1747 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m10 (q 15) + m11 (q 31)) - 48 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 232 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m12 (q 16) + m13 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m14 (q 18) + m15 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m16 (q 21) + m17 (q 43)) - 34 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 14359 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m18 (q 22) + m19 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (15 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -232 := by
    convert chainVal_zero_le_dpList xq sx0 (-232) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_1, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (96 * Sx q 21 ^ 2) ≤ -101 := by
    convert chainVal_zero_le_dpList xq sx1 (-101) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (2 * Sx q 14 ^ 2 + 41 * Sx q 7 ^ 2) ≤ 35 := by
    convert chainVal_zero_le_dpList xq sx2 35 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (45 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx3 5 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 29) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24) + a24 (xq 34)) - (44 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ -159 := by
    convert chainVal_zero_le_dpList xq sx4 (-159) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq39, hq44, Xf_47, Xf_1, Xf_41]; ring
  have hcx_5 : (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -18813 := by
    convert chainVal_zero_le_dpList xq sx5 (-18813) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (15 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy0 2 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_1, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (96 * Sy q 21 ^ 2 + 32 * Sy q 7 ^ 2) ≤ -1039 := by
    convert chainVal_zero_le_dpList yq sy1 (-1039) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (2 * Sy q 14 ^ 2 + 9 * Sy q 7 ^ 2) ≤ 27 := by
    convert chainVal_zero_le_dpList yq sy2 27 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (45 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy3 4 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 29) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24) + b24 (yq 34)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_1, Yf_41]; ring
  have hcy_5 : (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13) + m7 (q 27)) + (m8 (q 14) + m9 (q 29)) + (m10 (q 15) + m11 (q 31)) + (m12 (q 16) + m13 (q 33)) + (m14 (q 18) + m15 (q 37)) + (m16 (q 21) + m17 (q 43)) + (m18 (q 22) + m19 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 29) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24) + a24 (xq 34)) + (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 29) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24) + b24 (yq 34)) + (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a21 (xq 4) + b21 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a22 (xq 9) + b22 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a25 (xq 12) + b25 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (m8 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m10 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m12 (q 16)) + 0 + (m14 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m16 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m18 (q 22)) + 0 + (a23 (xq 24) + b23 (yq 24)) + (a26 (xq 25) + b26 (yq 25)) + (m3 (q 26)) + (m7 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + (m1 (q 29) + m5 (q 29) + m9 (q 29) + a20 (xq 29) + b20 (yq 29)) + 0 + (m11 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m13 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a24 (xq 34) + b7 (yq 34) + b13 (yq 34) + b24 (yq 34)) + 0 + 0 + (m15 (q 37)) + (a27 (xq 38) + b27 (yq 38)) + 0 + 0 + 0 + 0 + (m17 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m19 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 45 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 48 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 34 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 15 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 96 * Sx q 21 ^ 2 + 2 * Sx q 14 ^ 2 + 41 * Sx q 7 ^ 2 + 45 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 44 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 15 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 96 * Sy q 21 ^ 2 + 32 * Sy q 7 ^ 2 + 2 * Sy q 14 ^ 2 + 9 * Sy q 7 ^ 2 + 45 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L8

namespace L9
private def U : Fin 49 → ℤ := f49 (f7 (-4224) (-3840) (-3712) (-3152) (-3552) 0 (-3392)) (f7 (-1808) (-2544) 0 0 16744 (-3584) (-1520)) (f7 0 0 (-3920) 16952 (-3520) 17160 0) (f7 (-818) (-3317) 28944 (-3584) (-2560) (-2544) 977) (f7 (-4224) 3728 (-4224) (-160) (-1789) (-2704) (-1312)) (f7 29232 (-4224) (-2784) (-2160) 19656 (-4224) 29520) (f7 (-4224) (-2260) 17784 (-2240) (-4224) 32400 (-3392))
private def V : Fin 49 → ℤ := f49 (f7 0 15096 11472 10488 11472 15459 0) (f7 0 9600 7032 6304 7032 9600 15288) (f7 11472 7032 5008 4616 5008 7032 11536) (f7 10536 6304 4616 4224 4616 6304 10520) (f7 11472 7032 5008 4616 5008 7032 11536) (f7 0 9557 7032 6304 7032 9557 0) (f7 0 0 11525 10493 11541 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-2512) (-1792) (-1776) (-1792) (-2875) 0) (f7 0 (-1856) (-2192) (-2432) (-2192) (-1856) (-2704)) (f7 (-1792) (-2192) (-3072) (-3648) (-3072) (-2192) (-1856)) (f7 (-1824) (-2432) (-3648) (-4224) (-3648) (-2432) (-1808)) (f7 (-1792) (-2192) (-3072) (-3648) (-3072) (-2192) (-1856)) (f7 0 (-1813) (-2192) (-2432) (-2192) (-1813) 0) (f7 0 0 (-1845) (-1781) (-1861) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 256 144 64 16 0 0) (f7 0 304 192 112 64 (-16) (-64)) (f7 528 384 272 192 80 0 (-48)) (f7 640 496 384 240 128 48 0) (f7 784 640 464 320 208 128 80) (f7 0 752 576 432 320 240 0) (f7 0 0 720 576 464 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-192) (-48) 96 240 480 0) (f7 0 48 0 (-208) 192 432 (-1200)) (f7 48 0 48 96 240 (-48) 816) (f7 0 (-48) 0 0 (-1184) (-208) 864) (f7 (-48) 0 0 0 (-688) 672 1008) (f7 0 91 192 0 576 912 0) (f7 0 0 379 576 816 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 (-192) 5 96 240 480 0) (f7 0 48 0 48 192 432 (-1200)) (f7 (-48) 0 (-48) 0 144 (-48) 720) (f7 0 (-48) (-1184) 48 (-1184) (-208) 16) (f7 (-48) 0 (-688) (-1184) (-688) (-48) (-112)) (f7 0 144 (-48) (-208) (-48) 816 0) (f7 0 0 432 43 816 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 (-2128) (-1504) (-1520) (-1504) (-512) 0) (f7 0 (-1248) (-1680) (-1952) (-1680) (-1248) (-565)) (f7 (-1504) (-2064) (-3040) (-3648) (-3040) (-2064) (-1045)) (f7 (-1536) (-2304) (-3616) (-4224) (-3616) (-2304) (-997)) (f7 (-1504) (-2064) (-3040) (-3648) (-3040) (-2064) (-1045)) (f7 0 (-1557) (-2032) (-2304) (-2032) (-1557) 0) (f7 0 0 (-1557) (-1525) (-1573) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 1077 1109 1205 1365 1589 0) (f7 0 853 885 981 1141 1312 1536) (f7 725 693 725 821 928 1088 1312) (f7 629 597 629 672 768 928 1152) (f7 597 565 544 576 672 832 1056) (f7 0 544 512 544 640 800 0) (f7 0 0 544 576 672 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 832 688 640 688 (-107) 0) (f7 0 784 0 592 576 624 576) (f7 976 (-192) (-1360) (-2000) 528 576 624) (f7 1024 784 (-2032) 528 480 528 576) (f7 1168 (-192) 720 576 (-1360) 576 624) (f7 0 1104 864 720 672 720 0) (f7 0 0 928 960 912 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 256 112 64 112 160 0) (f7 0 208 64 16 (-1696) 112 96) (f7 496 256 112 (-4112) (-3472) (-1461) 48) (f7 544 304 160 112 (-4144) (-48) 0) (f7 688 448 (-3472) 192 48 0 48) (f7 0 688 544 (-1669) 192 144 0) (f7 0 0 816 576 432 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-80) (-928) (-1488) 0 0) (f7 0 0 (-1136) (-2240) (-2544) 0 0) (f7 0 (-1520) (-3200) (-4640) (-4608) (-1520) (-3904)) (f7 0 (-1728) (-3744) (-5184) (-5152) (-1728) (-3824)) (f7 0 (-1520) (-3200) (-4640) (-4608) (-1520) (-3904)) (f7 0 (-629) (-1808) (-2912) (-3216) (-629) 0) (f7 0 0 0 (-800) (-1424) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 384 128 768 144 (-299) 0) (f7 0 160 (-1152) (-1520) 256 192 256) (f7 144 (-832) 331 (-3392) (-2672) 0 64) (f7 0 459 139 (-4080) (-117) (-64) 0) (f7 587 (-832) 75 (-117) (-2672) (-117) 64) (f7 0 203 11 (-53) (-1136) 192 0) (f7 0 0 75 11 75 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 1419 128 768 576 (-299) 0) (f7 0 (-160) 651 448 256 (-160) 256) (f7 1099 651 331 (-3392) (-2672) (-1152) 64) (f7 0 (-1504) 139 (-4080) (-117) (-64) 0) (f7 587 (-1152) 75 (-3392) (-181) (-1152) 64) (f7 0 203 11 (-53) (-1136) 192 0) (f7 0 0 75 11 75 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 261 (-1072) (-736) (-1072) (-3115) 0) (f7 0 (-496) 128 208 128 133 (-2944)) (f7 (-1072) 128 240 112 240 128 0) (f7 112 240 368 240 368 240 (-768)) (f7 0 128 256 (-48) 256 128 (-1136)) (f7 0 (-453) 128 240 128 (-453) 0) (f7 0 0 (-1125) (-741) 256 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-128) (-256) (-128) 0 128 0) (f7 0 0 (-128) (-240) (-128) 0 (-1664)) (f7 0 (-128) (-624) (-128) (-624) (-128) 0) (f7 (-112) (-240) (-368) (-240) (-1072) (-240) (-112)) (f7 0 (-128) (-240) (-112) (-240) (-128) (-432)) (f7 0 (-133) (-128) (-208) (-128) (-133) 0) (f7 0 0 0 (-80) (-437) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-112) (-256) (-139) (-1152) (-3099) 0) (f7 0 (-640) (-112) (-64) (-112) (-640) (-2928)) (f7 (-256) (-112) (-128) 16 (-128) (-112) (-32)) (f7 (-896) 32 (-112) (-704) 16 32 (-880)) (f7 (-1152) (-112) 32 16 (-128) (-112) (-1216)) (f7 0 (-597) (-112) 0 (-112) (-160) 0) (f7 0 0 (-1205) (-853) (-256) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-976) 256 144 256 (-1339) 0) (f7 0 160 112 0 112 256 (-1168)) (f7 256 112 128 (-960) (-32) 112 256) (f7 112 (-32) (-960) 128 112 (-32) 112) (f7 32 112 128 (-960) (-480) 112 256) (f7 0 256 112 (-32) 112 256 0) (f7 0 0 256 139 256 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 79 0 (-79) 0 79 0) (f7 0 0 (-858) 0 (-79) 0 (-599)) (f7 54 (-24) 0 79 0 (-79) (-10)) (f7 (-24) 54 (-24) (-3363) 79 (-1187) 24) (f7 6 (-24) (-67) 11 90 11 (-55)) (f7 0 6 (-72) (-1186) 11 (-67) 0) (f7 0 0 (-51) 11 (-67) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 (-79) (-157) (-95) (-74) 0) (f7 0 (-79) (-1866) (-79) (-74) (-664) (-74)) (f7 (-91) (-157) (-3717) (-4580) (-79) (-122) (-152)) (f7 (-170) (-2485) (-4563) (-5426) (-122) (-200) (-122)) (f7 (-136) (-67) (-146) (-4583) (-146) (-122) (-200)) (f7 0 (-146) (-67) (-2479) (-67) (-146) 0) (f7 0 0 (-146) (-67) (-146) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 5 (-171) (-187) (-171) (-2469) 0) (f7 0 (-171) 5 (-11) 5 (-171) (-2299)) (f7 (-64) 5 (-203) 0 0 5 (-171)) (f7 (-176) 0 176 (-907) 176 48 (-128)) (f7 (-64) 5 0 (-555) (-203) 48 (-128)) (f7 0 (-288) 5 0 48 (-128) 0) (f7 0 0 (-768) (-176) (-128) 0 0)
private def m19 : Fin 49 → ℤ := f49 (f7 0 304 128 176 171 (-1051) 0) (f7 0 128 (-48) 0 (-112) 128 (-880)) (f7 128 (-48) (-896) 176 0 (-5) 64) (f7 128 (-48) (-176) 0 (-176) 0 176) (f7 171 (-5) 0 0 (-896) (-112) 64) (f7 0 171 (-5) (-320) (-5) 171 0) (f7 0 0 171 187 171 0 0)
private def a0 : Fin 7 → ℤ := f7 0 (-80) 0 (-80) 0 (-80) 0
private def a1 : Fin 7 → ℤ := f7 80 0 80 0 80 0 80
private def a2 : Fin 7 → ℤ := f7 32 (-43) 32 0 32 0 32
private def b0 : Fin 7 → ℤ := f7 (-16) (-400) 0 (-64) (-16) (-80) 0
private def b1 : Fin 7 → ℤ := f7 64 0 80 16 64 0 80
private def b2 : Fin 7 → ℤ := f7 (-16) 16 0 16 (-16) (-5) 0
private def a3 : Fin 7 → ℤ := f7 0 96 384 315 987 1851 2907
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-549)
private def a5 : Fin 7 → ℤ := f7 0 (-192) 0 0 0 0 (-293)
private def a6 : Fin 7 → ℤ := f7 0 (-32) 0 0 0 (-363) (-69)
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 3360 2304 1440 768 288 0 (-96)
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-576)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 (-224) 0 (-267) 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 0 0 0 (-192) 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 (-544) 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 (-32) 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 (-15) (-37) (-18) (-42) (-21) (-43) (-17)
private def a16 : Fin 7 → ℤ := f7 6 (-111) (-3) (-21) 0 (-24) (-5)
private def a17 : Fin 7 → ℤ := f7 5 32 11 27 11 32 0
private def a18 : Fin 7 → ℤ := f7 11 (-21) 0 (-16) 0 (-21) 5
private def b15 : Fin 7 → ℤ := f7 1 0 1 0 1 0 (-1)
private def b16 : Fin 7 → ℤ := f7 3485 3487 3485 3484 3485 3484 3485
private def b17 : Fin 7 → ℤ := f7 (-3488) (-3483) (-3485) (-3488) (-3488) (-3483) (-3485)
private def b18 : Fin 7 → ℤ := f7 (-3) (-3) (-13) 3 (-13) (-3) (-3)
private def a19 : Fin 7 → ℤ := f7 (-752) (-896) (-192) (-384) (-192) (-224) (-885)
private def a20 : Fin 7 → ℤ := f7 32 0 (-789) (-1451) (-1483) (-1451) (-1483)
private def a21 : Fin 7 → ℤ := f7 (-64) (-32) (-64) (-32) (-64) (-32) (-821)
private def a22 : Fin 7 → ℤ := f7 32 (-352) 32 0 32 0 32
private def a23 : Fin 7 → ℤ := f7 (-32) 0 (-32) 0 (-32) 0 (-789)
private def a24 : Fin 7 → ℤ := f7 0 (-160) 0 (-64) 0 (-32) 0
private def b19 : Fin 7 → ℤ := f7 0 320 640 1344 2048 320 3840
private def b20 : Fin 7 → ℤ := f7 (-3840) (-3520) (-2816) (-2112) (-1280) (-320) 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-816)
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-523)
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 0 (-48) 0 (-48) 43 (-21)
private def a26 : Fin 7 → ℤ := f7 (-64) (-64) (-112) (-64) (-112) (-21) (-85)
private def a27 : Fin 7 → ℤ := f7 48 0 0 0 0 43 43
private def b25 : Fin 7 → ℤ := f7 (-16) 0 (-16) 0 (-16) 0 0
private def b26 : Fin 7 → ℤ := f7 (-64) 0 (-16) 0 0 0 (-48)
private def b27 : Fin 7 → ℤ := f7 48 48 48 48 0 48 64
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a21 (xIdx s) + b21 (yIdx s)
  | 5 => m0 s
  | 6 => a4 (xIdx s) + a11 (xIdx s) + b4 (yIdx s) + b11 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => m2 s
  | 9 => m4 s + a22 (xIdx s) + b22 (yIdx s)
  | 10 => a17 (xIdx s) + b17 (yIdx s)
  | 12 => a25 (xIdx s) + b25 (yIdx s)
  | 13 => m6 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 14 => m8 s + a19 (xIdx s) + b19 (yIdx s)
  | 15 => m10 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m12 s
  | 18 => m14 s
  | 20 => a3 (xIdx s) + a12 (xIdx s) + b3 (yIdx s) + b12 (yIdx s)
  | 21 => m16 s + a15 (xIdx s) + b15 (yIdx s)
  | 22 => m18 s
  | 24 => a23 (xIdx s) + b23 (yIdx s)
  | 25 => a26 (xIdx s) + b26 (yIdx s)
  | 26 => m3 s
  | 27 => m7 s + a6 (xIdx s) + a10 (xIdx s) + b6 (yIdx s) + b10 (yIdx s)
  | 29 => m1 s + m5 s + m9 s + a20 (xIdx s) + b20 (yIdx s)
  | 31 => m11 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a18 (xIdx s) + b18 (yIdx s)
  | 33 => m13 s
  | 34 => a7 (xIdx s) + a13 (xIdx s) + a24 (xIdx s) + b7 (yIdx s) + b13 (yIdx s) + b24 (yIdx s)
  | 37 => m15 s
  | 38 => a27 (xIdx s) + b27 (yIdx s)
  | 43 => m17 s + a16 (xIdx s) + b16 (yIdx s)
  | 45 => m19 s
  | 48 => a8 (xIdx s) + a14 (xIdx s) + b8 (yIdx s) + b14 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 48 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 41 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -1872 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 12 * ((4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 8 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 640 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 0 * ((4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 11 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 19 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -140 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m18 s0 + m19 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun _ => 0), (7, a2, 2, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 80 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a3, 6, fun s => 24 * s ^ 2), (6, a4, 0, fun _ => 0), (13, a5, 0, fun _ => 0), (27, a6, 0, fun _ => 0), (34, a7, 0, fun _ => 0), (48, a8, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a9, 6, fun _ => 0), (27, a10, 0, fun _ => 0), (6, a11, 0, fun _ => 0), (20, a12, 0, fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a15, 0, fun _ => 0), (43, a16, 0, fun _ => 0), (10, a17, 0, fun _ => 0), (32, a18, 0, fun s => 20 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 6 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, 4, fun _ => 0), (29, a20, 0, fun _ => 0), (4, a21, 2, fun _ => 0), (9, a22, 0, fun _ => 0), (24, a23, 0, fun _ => 0), (34, a24, 0, fun s => 8 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -192 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a25, 0, fun _ => 0), (25, a26, 0, fun _ => 0), (38, a27, 0, fun s => 24 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -21 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun _ => 0), (7, b2, 0, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 64 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b3, (-6), fun s => 24 * s ^ 2), (6, b4, 0, fun _ => 0), (13, b5, 0, fun _ => 0), (27, b6, 0, fun _ => 0), (34, b7, 0, fun _ => 0), (48, b8, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -96 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b9, (-6), fun _ => 0), (27, b10, 0, fun _ => 0), (6, b11, 0, fun _ => 0), (20, b12, 0, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b15, 0, fun _ => 0), (43, b16, 0, fun _ => 0), (10, b17, 0, fun _ => 0), (32, b18, 0, fun s => 20 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 7 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 6, fun _ => 0), (29, b20, 0, fun s => 16 * s ^ 2), (4, b21, (-2), fun _ => 0), (9, b22, 0, fun _ => 0), (24, b23, 0, fun _ => 0), (34, b24, 0, fun s => 8 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -576 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b25, 0, fun _ => 0), (25, b26, 0, fun _ => 0), (38, b27, 0, fun s => 24 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 48 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 117361 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 342412 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 41) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 459773 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -1872 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (8 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_41, Yf_43, Yf_6, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_10 : (m4 (q 9) + m5 (q 29)) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hne : q 9 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_10_ok (q 9) (q 29) hne (hokS 9 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 10 ^ 2 + Sy q 10 ^ 2) = (2 + X (q 9) + X (q 29)) ^ 2 + (-2 + Y (q 9) + Y (q 29)) ^ 2 := by
      rw [Sx_10, Sy_10, hq19, hq39, Xf_47, Xf_7, Yf_47, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_14 : (m6 (q 13) + m7 (q 27)) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 640 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : (m8 (q 14) + m9 (q 29)) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (4 + X (q 14) + X (q 29)) ^ 2 + (6 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_41, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m10 (q 15) + m11 (q 31)) - 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 11 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m12 (q 16) + m13 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m14 (q 18) + m15 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m16 (q 21) + m17 (q 43)) - 19 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -140 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m18 (q 22) + m19 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (8 * Sx q 8 ^ 2) ≤ 80 := by
    convert chainVal_zero_le_dpList xq sx0 80 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_8, hq23, hq39, hq47, Xf_48, Xf_7, Xf_0]; ring
  have hcx_1 : (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) - (24 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_2 : (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq]; ring
  have hcx_3 : (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) - (20 * Sx q 11 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx3 6 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_11]; ring
  have hcx_4 : (a19 (xq 14) + a20 (xq 29) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24) + a24 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ -192 := by
    convert chainVal_zero_le_dpList xq sx4 (-192) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq39, hq44, Xf_47, Xf_7, Xf_41]; ring
  have hcx_5 : (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -21 := by
    convert chainVal_zero_le_dpList xq sx5 (-21) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (8 * Sy q 8 ^ 2) ≤ 64 := by
    convert chainVal_zero_le_dpList yq sy0 64 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_8, hq23, hq39, hq47, Yf_48, Yf_7, Yf_0]; ring
  have hcy_1 : (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) - (24 * Sy q 21 ^ 2) ≤ -96 := by
    convert chainVal_zero_le_dpList yq sy1 (-96) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_2 : (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) - (20 * Sy q 11 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy3 7 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_4 : (b19 (yq 14) + b20 (yq 29) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24) + b24 (yq 34)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ -576 := by
    convert chainVal_zero_le_dpList yq sy4 (-576) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq39, hq44, Yf_47, Yf_7, Yf_41]; ring
  have hcy_5 : (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 48 := by
    convert chainVal_zero_le_dpList yq sy5 48 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 64 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_7, Yf_47, Yf_7]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9) + m5 (q 29)) + (m6 (q 13) + m7 (q 27)) + (m8 (q 14) + m9 (q 29)) + (m10 (q 15) + m11 (q 31)) + (m12 (q 16) + m13 (q 33)) + (m14 (q 18) + m15 (q 37)) + (m16 (q 21) + m17 (q 43)) + (m18 (q 22) + m19 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 20) + a4 (xq 6) + a5 (xq 13) + a6 (xq 27) + a7 (xq 34) + a8 (xq 48)) + (a9 (xq 13) + a10 (xq 27) + a11 (xq 6) + a12 (xq 20) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 21) + a16 (xq 43) + a17 (xq 10) + a18 (xq 32)) + (a19 (xq 14) + a20 (xq 29) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24) + a24 (xq 34)) + (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 20) + b4 (yq 6) + b5 (yq 13) + b6 (yq 27) + b7 (yq 34) + b8 (yq 48)) + (b9 (yq 13) + b10 (yq 27) + b11 (yq 6) + b12 (yq 20) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 21) + b16 (yq 43) + b17 (yq 10) + b18 (yq 32)) + (b19 (yq 14) + b20 (yq 29) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24) + b24 (yq 34)) + (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a21 (xq 4) + b21 (yq 4)) + (m0 (q 5)) + (a4 (xq 6) + a11 (xq 6) + b4 (yq 6) + b11 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (m2 (q 8)) + (m4 (q 9) + a22 (xq 9) + b22 (yq 9)) + (a17 (xq 10) + b17 (yq 10)) + 0 + (a25 (xq 12) + b25 (yq 12)) + (m6 (q 13) + a5 (xq 13) + a9 (xq 13) + b5 (yq 13) + b9 (yq 13)) + (m8 (q 14) + a19 (xq 14) + b19 (yq 14)) + (m10 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m12 (q 16)) + 0 + (m14 (q 18)) + 0 + (a3 (xq 20) + a12 (xq 20) + b3 (yq 20) + b12 (yq 20)) + (m16 (q 21) + a15 (xq 21) + b15 (yq 21)) + (m18 (q 22)) + 0 + (a23 (xq 24) + b23 (yq 24)) + (a26 (xq 25) + b26 (yq 25)) + (m3 (q 26)) + (m7 (q 27) + a6 (xq 27) + a10 (xq 27) + b6 (yq 27) + b10 (yq 27)) + 0 + (m1 (q 29) + m5 (q 29) + m9 (q 29) + a20 (xq 29) + b20 (yq 29)) + 0 + (m11 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a18 (xq 32) + b18 (yq 32)) + (m13 (q 33)) + (a7 (xq 34) + a13 (xq 34) + a24 (xq 34) + b7 (yq 34) + b13 (yq 34) + b24 (yq 34)) + 0 + 0 + (m15 (q 37)) + (a27 (xq 38) + b27 (yq 38)) + 0 + 0 + 0 + 0 + (m17 (q 43) + a16 (xq 43) + b16 (yq 43)) + 0 + (m19 (q 45)) + 0 + 0 + (a8 (xq 48) + a14 (xq 48) + b8 (yq 48) + b14 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 12 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 19 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 8 ^ 2 + 24 * Sx q 21 ^ 2 + 20 * Sx q 11 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 8 * Sy q 8 ^ 2 + 24 * Sy q 21 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 208 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 15), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5]
end L9

namespace L10
private def U : Fin 49 → ℤ := f49 (f7 (-6459) (-3387) (-2363) 1 (-1260) 0 21563) (f7 0 6892 1 (-4622) 133952 4570 0) (f7 1 1 (-4181) 135616 (-1470) 0 1) (f7 1 624 231552 (-226) 1 7575 2) (f7 (-6459) 71521 (-6459) 1 13514 5766 16679) (f7 233856 (-6459) 6725 11571 157248 (-6459) 236160) (f7 (-6459) 55570 142272 9682 (-6459) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 65211 56303 64276 93178 0) (f7 0 49280 29078 23099 28773 48788 93625) (f7 64509 29265 12731 9595 12731 28628 64452) (f7 56614 23446 9595 6459 9595 23150 56361) (f7 64594 29307 12731 9595 12731 28671 64494) (f7 0 49556 29162 23184 28858 48873 92363) (f7 0 0 65508 56388 64600 91595 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 12229 13393 13164 13036 0) (f7 0 12672 9642 7877 9947 13164 7047) (f7 12931 9455 2757 (-1851) 2757 10092 12988) (f7 13082 7530 (-1851) (-6459) (-1851) 7826 13335) (f7 12846 9413 2757 (-1851) 2757 10049 12946) (f7 0 12396 9558 7792 9862 13079 8309) (f7 0 0 11932 13308 12840 9077 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 1328 688 304 0 0) (f7 0 2608 1712 1072 512 128 0) (f7 4400 3248 2176 1280 640 256 128) (f7 5120 3712 2560 1664 1024 640 512) (f7 5760 4352 3200 2304 1664 1280 1152) (f7 0 5248 4096 3200 2560 2176 2048) (f7 0 0 5248 4352 3712 3328 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 4224 3072 2688 (-7717) 0) (f7 0 2688 2304 (-1575) 768 1152 2219) (f7 2688 (-636) 1152 (-9383) (-5415) 0 1067) (f7 1536 (-1921) (-9383) (-13351) (-9383) (-384) 683) (f7 1152 0 (-5415) (-768) (-384) 0 299) (f7 0 384 0 (-384) 768 1067 (-85)) (f7 0 0 (-384) 657 1041 1451 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 2005 2389 2799 (-8400) 0) (f7 0 469 85 469 879 1263 (-8848)) (f7 469 (-1319) (-6098) (-10066) (-6098) 111 1152) (f7 85 (-2605) (-10066) (-1067) (-10066) (-2309) 0) (f7 469 (-683) (-6098) (-10066) (-6098) 0 (-384)) (f7 0 (-299) (-683) (-2343) 768 384 (-768)) (f7 0 0 (-299) 768 (-1134) (-768) 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 716 347 716 (-389) 0) (f7 0 716 (-5485) (-757) (-389) 716 0) (f7 1295 347 (-757) (-20873) (-757) (-389) 368) (f7 2557 716 (-20055) (-757) (-1126) (-757) 0) (f7 1253 1821 716 (-20830) (-757) (-389) 368) (f7 0 (-803) 1821 716 347 716 1473) (f7 0 0 2216 2557 2189 2557 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 368 0 368 1126 0) (f7 0 1105 0 (-368) (-347) 757 1126) (f7 3314 1473 368 (-347) (-27672) (-347) 21) (f7 3683 (-11798) (-32060) (-39421) (-32995) (-716) (-347)) (f7 4788 (-9158) (-26695) 1126 (-27629) (-13910) 21) (f7 0 4788 3335 2230 1126 757 1126) (f7 0 0 5177 4072 2967 2599 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 55143 55444 56626 59751 0) (f7 0 47975 40999 38369 41851 50367 58135) (f7 25787 15805 5160 (-312) 5708 18342 29488) (f7 37223 25164 11836 6364 12384 27360 41119) (f7 32615 22675 12073 6601 12621 25212 36359) (f7 0 27495 20710 18081 21563 30079 33559) (f7 0 0 24423 24935 25879 27415 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-4608) (-4096) (-2560) 0 0) (f7 0 (-11776) (-12288) (-11776) (-10240) (-7680) (-1616)) (f7 (-16896) (-18432) (-18944) (-18432) (-16896) (-14336) (-10752)) (f7 (-22528) (-24064) (-24576) (-24064) (-22528) (-19968) (-16384)) (f7 (-27136) (-28672) (-29184) (-28672) (-27136) (-24576) (-21584)) (f7 0 (-32256) (-32768) (-32256) (-30720) (-28752) (-26192)) (f7 0 0 (-35328) (-34816) (-33872) (-32336) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 3348 (-1101) 1793 (-1431) 0) (f7 0 3348 (-7380) (-10618) (-150) 238 1166) (f7 4007 2064 238 (-928) (-1316) (-928) 0) (f7 2841 898 (-268) (-1316) (-27269) (-1316) (-389)) (f7 2452 509 (-657) (-1166) (-1555) (-1166) 0) (f7 0 238 (-928) (-1316) (-1166) (-2505) (-271)) (f7 0 0 (-539) (-928) (-539) 389 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 4275 3109 2721 3109 0) (f7 0 1842 2332 1166 777 1166 2094) (f7 3422 2991 1166 0 (-389) (-8973) 928) (f7 3769 1825 659 (-389) (-777) (-389) 539) (f7 3380 1437 271 (-26443) (-20956) 0 928) (f7 0 1166 (-9196) (-389) (-9485) 1166 657) (f7 0 0 389 0 389 1316 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-9190) 1024 (-8255) (-21604) 0) (f7 0 0 1024 2048 1328 (-3135) (-22051)) (f7 (-8488) 837 1861 3072 2352 1473 (-8430)) (f7 (-5776) 1818 2842 5914 3356 2332 (-5524)) (f7 (-230) 794 1818 2842 2267 1431 407) (f7 0 (-3903) 939 1818 1243 1286 1431) (f7 0 0 (-85) (-5550) 219 1243 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-219) (-794) 85 (-11584) 0) (f7 0 (-1286) (-1243) (-1818) (-939) 85 1254) (f7 (-407) (-1431) (-5057) (-8641) (-3866) (-794) 230) (f7 (-1308) (-2332) (-4890) (-2332) (-4890) (-1818) (-794)) (f7 (-449) (-1473) (-3866) (-4890) (-3866) (-837) 187) (f7 0 (-449) (-1328) (-2048) (-1024) 0 (-10769)) (f7 0 0 (-304) (-1024) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-9340) (-5872) (-8406) 42 0) (f7 0 (-1559) (-407) 371 (-102) (-1110) 42) (f7 (-1559) (-594) 558 (-594) 558 42 (-8581)) (f7 (-807) 345 0 558 1710 558 (-5930)) (f7 (-1788) (-636) 516 0 965 0 (-1152)) (f7 0 (-1788) (-492) 47 (-187) (-1152) 0) (f7 0 0 0 (-866) (-8729) (-187) 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 230 (-244) (-1241) (-9215) 0) (f7 0 42 (-922) (-1920) (-618) 534 1831) (f7 42 (-1110) (-2074) (-9344) (-1625) (-473) 679) (f7 (-516) (-1668) (-2820) (-1668) (-9344) (-1454) (-302)) (f7 0 (-1152) (-5504) (-516) (-1668) (-516) 449) (f7 0 0 (-1007) (-2005) (-703) 449 1601) (f7 0 0 0 (-328) (-1565) 1601 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 20992 17408 14848 13312 0) (f7 0 20992 16384 12800 10240 8704 8192) (f7 23040 17408 12800 9216 6656 5120 4608) (f7 20480 14848 10240 6656 4096 2560 2048) (f7 18944 13312 8704 5120 2560 1024 512) (f7 0 12800 8192 4608 2048 512 0) (f7 0 0 8704 5120 2560 1024 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-1465) (-366) 0 366 0) (f7 0 (-1465) (-1098) 0 (-366) 0 (-102)) (f7 (-732) (-366) 0 (-366) (-17111) (-366) (-468)) (f7 (-366) (-732) (-22014) (-27533) (-366) (-9951) (-366)) (f7 (-732) (-366) 0 (-366) (-732) (-366) (-732)) (f7 0 (-732) (-366) (-10210) (-366) 0 (-366)) (f7 0 0 (-1685) (-366) 0 366 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-366) 0 366 732 0) (f7 0 (-366) 0 366 0 366 732) (f7 366 0 366 0 (-29237) 0 366) (f7 0 366 0 (-42563) 0 366 0) (f7 102 0 366 0 (-29416) 0 366) (f7 0 (-366) 0 (-19352) 0 366 732) (f7 0 0 (-366) 0 366 1465 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 (-599) (-1323) (-666) 742 0) (f7 0 (-1349) 59 85 742 (-1796) 742) (f7 (-1349) 59 (-1349) (-4267) 34 742 (-5556)) (f7 (-3670) (-262) (-26) (-7083) (-4267) 34 (-1374)) (f7 (-1434) (-26) (-1434) (-1408) 0 465 (-943)) (f7 0 (-1434) (-26) 0 465 (-1881) 0) (f7 0 0 (-6611) (-1408) 0 (-14843) 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 1408 1434 2842 0) (f7 0 943 (-1319) (-2828) (-1014) 1434 2842) (f7 943 (-465) (-7436) 1408 1434 26 747) (f7 1374 (-3175) 1374 (-16140) (-11788) 262 1670) (f7 666 (-742) (-7436) (-11788) 1349 (-59) 1349) (f7 0 666 (-742) (-2913) (-59) 1349 (-4700)) (f7 0 0 666 1323 599 (-3932) 0)
private def a0 : Fin 7 → ℤ := f7 26769 22961 25292 24363 24994 25108 25764
private def a1 : Fin 7 → ℤ := f7 29428 25876 27951 27022 27653 27767 28423
private def a2 : Fin 7 → ℤ := f7 (-251) (-507) (-829) (-805) (-1170) (-1295) (-1104)
private def b0 : Fin 7 → ℤ := f7 (-698) (-305) 37 (-342) 0 (-398) (-37)
private def b1 : Fin 7 → ℤ := f7 (-163) (-542) (-200) (-579) (-237) (-635) (-275)
private def b2 : Fin 7 → ℤ := f7 1024 256 0 219 (-37) 219 912
private def a3 : Fin 7 → ℤ := f7 87954 87698 87680 87370 85394 87370 87114
private def a4 : Fin 7 → ℤ := f7 585 2560 417 275 256 0 256
private def a5 : Fin 7 → ℤ := f7 0 256 (-4608) (-8960) (-12800) (-16128) (-18944)
private def b3 : Fin 7 → ℤ := f7 (-1476) (-1465) (-1194) (-779) (-757) 256 0
private def b4 : Fin 7 → ℤ := f7 15236 14980 14991 16004 16026 16441 16712
private def b5 : Fin 7 → ℤ := f7 (-1465) (-1721) (-1525) (-1781) (-1525) (-757) 11
private def a6 : Fin 7 → ℤ := f7 27197 27515 28469 30059 32285 35147 38645
private def a7 : Fin 7 → ℤ := f7 (-24968) (-20879) (-20879) (-20879) (-20879) (-20879) (-20879)
private def a8 : Fin 7 → ℤ := f7 19737 19627 19737 19737 19737 19737 19737
private def a9 : Fin 7 → ℤ := f7 1142 1142 1142 (-1408) 0 1142 1142
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 27648 19200 12288 6912 3072 768 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 (-630) 0 0 (-1480) 0
private def b9 : Fin 7 → ℤ := f7 0 (-3484) 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 221 105 53 0 11 (-89) (-1575)
private def a13 : Fin 7 → ℤ := f7 68 (-48) (-100) (-153) (-143) (-242) (-311)
private def a14 : Fin 7 → ℤ := f7 0 (-5) (-42) (-48) (-85) (-90) (-237)
private def a15 : Fin 7 → ℤ := f7 42 (-105) (-110) (-147) (-294) (-299) (-336)
private def a16 : Fin 7 → ℤ := f7 279 132 127 90 85 48 42
private def a17 : Fin 7 → ℤ := f7 (-693) 42 5 0 (-37) (-42) (-483)
private def b12 : Fin 7 → ℤ := f7 (-474) (-304) (-134) 0 170 340 510
private def b13 : Fin 7 → ℤ := f7 (-835) (-665) (-494) (-360) (-190) (-20) 150
private def b14 : Fin 7 → ℤ := f7 (-968) (-786) (-636) (-482) (-332) (-150) 0
private def b15 : Fin 7 → ℤ := f7 (-2487) (-2237) (-2055) (-1873) (-508) 1118 1268
private def b16 : Fin 7 → ℤ := f7 (-1123) (-968) (-818) (-636) (-486) (-332) (-182)
private def b17 : Fin 7 → ℤ := f7 (-332) (-150) 0 154 304 486 636
private def a18 : Fin 7 → ℤ := f7 21404 21038 21404 20961 21327 20961 21327
private def a19 : Fin 7 → ℤ := f7 (-25411) (-25777) (-25411) (-25854) (-25487) (-25854) (-25487)
private def a20 : Fin 7 → ℤ := f7 0 4724 5103 4885 5060 4639 3999
private def a21 : Fin 7 → ℤ := f7 85 (-555) (-977) (-801) (-1061) (-640) 0
private def b18 : Fin 7 → ℤ := f7 (-61) (-174) (-30) 113 0 (-113) 30
private def b19 : Fin 7 → ℤ := f7 561 449 336 479 366 509 653
private def b20 : Fin 7 → ℤ := f7 (-1244) (-827) (-622) (-417) 0 (-629) (-5360)
private def b21 : Fin 7 → ℤ := f7 394 (-286) (-622) (-205) (-435) 205 622
private def a22 : Fin 7 → ℤ := f7 (-30424) (-25266) (-152) (-12717) (-7065) (-5062) 0
private def a23 : Fin 7 → ℤ := f7 (-38) 0 (-80) (-161) (-200) (-281) (-320)
private def a24 : Fin 7 → ℤ := f7 86 124 162 200 120 80 0
private def a25 : Fin 7 → ℤ := f7 (-125) (-114) (-76) (-38) 0 (-136) (-120)
private def a26 : Fin 7 → ℤ := f7 88 (-326) (-288) (-250) 44 82 120
private def a27 : Fin 7 → ℤ := f7 (-686) (-648) (-610) (-572) (-652) (-692) (-772)
private def a28 : Fin 7 → ℤ := f7 532 452 413 332 370 408 446
private def b22 : Fin 7 → ℤ := f7 96 202 309 (-107) (-239) (-1698) (-3548)
private def b23 : Fin 7 → ℤ := f7 (-5501) (-5395) (-5288) (-4972) (-4865) 0 107
private def b24 : Fin 7 → ℤ := f7 (-523) (-416) (-309) (-202) (-437) (-330) (-746)
private def b25 : Fin 7 → ℤ := f7 (-86) (-401) (-635) (-528) (-762) (-1178) (-1310)
private def b26 : Fin 7 → ℤ := f7 (-5564) (-5798) (-5291) (-5376) (-4507) 358 465
private def b27 : Fin 7 → ℤ := f7 (-6855) (-888) (-973) (-465) (-699) (-592) (-906)
private def b28 : Fin 7 → ℤ := f7 676 383 (-576) 234 0 (-651) (-127)
private def a29 : Fin 7 → ℤ := f7 1834 1962 2090 2218 2346 2474 2602
private def a30 : Fin 7 → ℤ := f7 (-256) (-128) 0 128 256 384 512
private def a31 : Fin 7 → ℤ := f7 0 128 256 384 512 640 768
private def a32 : Fin 7 → ℤ := f7 (-4224) (-4096) (-3968) (-3840) (-3456) (-3072) (-2944)
private def a33 : Fin 7 → ℤ := f7 0 (-816) (-630) 384 512 640 768
private def a34 : Fin 7 → ℤ := f7 (-1024) (-640) (-256) (-128) 0 128 256
private def a35 : Fin 7 → ℤ := f7 1280 1408 1536 1664 1792 1920 2048
private def b29 : Fin 7 → ℤ := f7 (-630) (-315) 0 (-230) 630 946 (-2708)
private def b30 : Fin 7 → ℤ := f7 12736 13051 13366 13681 13997 14312 14627
private def b31 : Fin 7 → ℤ := f7 946 1261 1576 1891 2207 2522 2837
private def b32 : Fin 7 → ℤ := f7 (-41819) (-41504) (-41189) (-40873) (-40558) (-40243) (-39928)
private def b33 : Fin 7 → ℤ := f7 33554 33869 34184 34500 34815 35130 35445
private def b34 : Fin 7 → ℤ := f7 (-2664) (-1576) (-1261) (-946) (-630) (-315) 0
private def b35 : Fin 7 → ℤ := f7 3349 3477 3861 4245 4541 4925 5241
private def a36 : Fin 7 → ℤ := f7 85 283 5 203 5 198 0
private def a37 : Fin 7 → ℤ := f7 85 283 5 203 5 198 0
private def a38 : Fin 7 → ℤ := f7 (-203) (-402) (-283) (-481) (-288) (-486) (-288)
private def b36 : Fin 7 → ℤ := f7 (-6736) (-6459) (-6426) (-6192) (-6426) (-5967) (-12174)
private def b37 : Fin 7 → ℤ := f7 5967 6245 5519 6396 5824 6736 6502
private def b38 : Fin 7 → ℤ := f7 (-311) (-545) (-1698) (-278) (-764) (-53) (-59)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 3 => a29 (xIdx s) + b29 (yIdx s)
  | 4 => a24 (xIdx s) + b24 (yIdx s)
  | 5 => m0 s
  | 6 => a7 (xIdx s) + a14 (xIdx s) + b7 (yIdx s) + b14 (yIdx s)
  | 7 => a2 (xIdx s) + a30 (xIdx s) + b2 (yIdx s) + b30 (yIdx s)
  | 8 => m2 s
  | 9 => a4 (xIdx s) + a25 (xIdx s) + b4 (yIdx s) + b25 (yIdx s)
  | 10 => a20 (xIdx s) + b20 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m4 s + a8 (xIdx s) + a12 (xIdx s) + b8 (yIdx s) + b12 (yIdx s)
  | 14 => m6 s + a22 (xIdx s) + b22 (yIdx s)
  | 15 => m8 s + a0 (xIdx s) + a31 (xIdx s) + b0 (yIdx s) + b31 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 19 => m14 s + a3 (xIdx s) + a26 (xIdx s) + a32 (xIdx s) + b3 (yIdx s) + b26 (yIdx s) + b32 (yIdx s)
  | 20 => a6 (xIdx s) + a15 (xIdx s) + b6 (yIdx s) + b15 (yIdx s)
  | 21 => m15 s + a18 (xIdx s) + b18 (yIdx s)
  | 22 => m17 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => m3 s
  | 27 => m5 s + a9 (xIdx s) + a13 (xIdx s) + a33 (xIdx s) + b9 (yIdx s) + b13 (yIdx s) + b33 (yIdx s)
  | 29 => m1 s + m7 s + a5 (xIdx s) + a23 (xIdx s) + b5 (yIdx s) + b23 (yIdx s)
  | 31 => m9 s + a1 (xIdx s) + a34 (xIdx s) + b1 (yIdx s) + b34 (yIdx s)
  | 32 => a21 (xIdx s) + b21 (yIdx s)
  | 33 => m11 s
  | 34 => a10 (xIdx s) + a16 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b16 (yIdx s) + b28 (yIdx s)
  | 37 => m13 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 43 => m16 s + a19 (xIdx s) + a35 (xIdx s) + b19 (yIdx s) + b35 (yIdx s)
  | 45 => m18 s
  | 48 => a11 (xIdx s) + a17 (xIdx s) + b11 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 48 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 19 then s.val == 41 || s.val == 47 else true) && (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (if i.val == 29 then s.val == 5 || s.val == 13 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 32 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 13036 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 96 * ((-6 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 92 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 4 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 128 * ((-6 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 20759 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 97 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -380 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -1109 := by decide +kernel
private lemma b2_20_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 128 * ((-4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 91 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -355 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 30 * s ^ 2), (7, a2, 2, fun s => 64 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 52817 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a3, (-4), fun _ => 0), (9, a4, 0, fun _ => 0), (29, a5, 0, fun s => 64 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 87626 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a6, 6, fun s => 79 * s ^ 2), (6, a7, 0, fun _ => 0), (13, a8, 0, fun _ => 0), (27, a9, 0, fun _ => 0), (34, a10, 0, fun _ => 0), (48, a11, 0, fun _ => 0)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 27269 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a12, 6, fun _ => 0), (27, a13, 0, fun s => 3 * s ^ 2), (6, a14, 0, fun _ => 0), (20, a15, 0, fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun s => 36 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 139 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a18, 0, fun _ => 0), (43, a19, 0, fun s => 68 * s ^ 2), (10, a20, 0, fun _ => 0), (32, a21, 0, fun s => 160 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 8 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a22, (-6), fun _ => 0), (29, a23, 0, fun _ => 0), (4, a24, (-4), fun _ => 0), (9, a25, 0, fun _ => 0), (19, a26, 0, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 81 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(3, a29, (-6), fun _ => 0), (7, a30, 0, fun _ => 0), (15, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (27, a33, 0, fun _ => 0), (31, a34, 0, fun _ => 0), (43, a35, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1706 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 30 * s ^ 2), (7, b2, 0, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -368 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b3, (-6), fun _ => 0), (9, b4, 0, fun _ => 0), (29, b5, 0, fun s => 64 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 15247 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b6, (-6), fun s => 192 * s ^ 2), (6, b7, 0, fun _ => 0), (13, b8, 0, fun _ => 0), (27, b9, 0, fun _ => 0), (34, b10, 0, fun _ => 0), (48, b11, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b12, (-6), fun _ => 0), (27, b13, 0, fun s => 3 * s ^ 2), (6, b14, 0, fun _ => 0), (20, b15, 0, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 45 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 6 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b18, 0, fun _ => 0), (43, b19, 0, fun s => 68 * s ^ 2), (10, b20, 0, fun _ => 0), (32, b21, 0, fun s => 160 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -28 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b22, (-4), fun _ => 0), (29, b23, 0, fun _ => 0), (4, b24, (-6), fun _ => 0), (9, b25, 0, fun _ => 0), (19, b26, 0, fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(3, b29, (-6), fun _ => 0), (7, b30, 0, fun _ => 0), (15, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (27, b33, 0, fun _ => 0), (31, b34, 0, fun _ => 0), (43, b35, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 13999 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1699397 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1730952 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 1) (hq47 : q 47 = 0) (hal_19 : q 19 = 41 ∨ q 19 = 47) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hal_29 : q 29 = 5 ∨ q 29 = 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 19 then (q i).val == 41 || (q i).val == 47 else true) = true := by
      by_cases hi : i = 19
      · subst hi; rcases hal_19 with h | h <;> simp [h]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases hal_29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3430349 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 13036 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-2 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_1, Yf_43, Yf_6, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 92 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 4 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : (m6 (q 14) + m7 (q 29)) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 20759 := by
    have hne : q 14 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 29) hne (hokS 14 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (-6 + X (q 14) + X (q 29)) ^ 2 + (-4 + Y (q 14) + Y (q 29)) ^ 2 := by
      rw [Sx_15, Sy_15, hq44, Xf_1, Yf_1]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 97 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -380 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -1109 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : m14 (q 19) - 128 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hb := b2_20_ok (q 19) (hokS 19 (by decide))
    rw [Sx_20, Sy_20, hq39, Xf_7, Yf_7]; linarith
  have h2d_22 : (m15 (q 21) + m16 (q 43)) - 91 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -355 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) - (30 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ 52817 := by
    convert chainVal_zero_le_dpList xq sx0 52817 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq39, hq47, Xf_48, Xf_7, Xf_0]; ring
  have hcx_1 : (a3 (xq 19) + a4 (xq 9) + a5 (xq 29)) - (64 * Sx q 10 ^ 2) ≤ 87626 := by
    convert chainVal_zero_le_dpList xq sx1 87626 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_10, hq39, Xf_7]; ring
  have hcx_2 : (a6 (xq 20) + a7 (xq 6) + a8 (xq 13) + a9 (xq 27) + a10 (xq 34) + a11 (xq 48)) - (79 * Sx q 21 ^ 2) ≤ 27269 := by
    convert chainVal_zero_le_dpList xq sx2 27269 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_3 : (a12 (xq 13) + a13 (xq 27) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48)) - (3 * Sx q 14 ^ 2 + 36 * Sx q 7 ^ 2) ≤ 139 := by
    convert chainVal_zero_le_dpList xq sx3 139 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a18 (xq 21) + a19 (xq 43) + a20 (xq 10) + a21 (xq 32)) - (68 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList xq sx4 8 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_5 : (a22 (xq 14) + a23 (xq 29) + a24 (xq 4) + a25 (xq 9) + a26 (xq 19) + a27 (xq 24) + a28 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 81 := by
    convert chainVal_zero_le_dpList xq sx5 81 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq39, hq44, Xf_7, Xf_1]; ring
  have hcx_6 : (a29 (xq 3) + a30 (xq 7) + a31 (xq 15) + a32 (xq 19) + a33 (xq 27) + a34 (xq 31) + a35 (xq 43)) - (32 * Sx q 4 ^ 2) ≤ 1706 := by
    convert chainVal_zero_le_dpList xq sx6 1706 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq11, hq23, hq35, hq39, hq47, Xf_35, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) - (30 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ -368 := by
    convert chainVal_zero_le_dpList yq sy0 (-368) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq39, hq47, Yf_48, Yf_7, Yf_0]; ring
  have hcy_1 : (b3 (yq 19) + b4 (yq 9) + b5 (yq 29)) - (64 * Sy q 10 ^ 2) ≤ 15247 := by
    convert chainVal_zero_le_dpList yq sy1 15247 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_10, hq39, Yf_7]; ring
  have hcy_2 : (b6 (yq 20) + b7 (yq 6) + b8 (yq 13) + b9 (yq 27) + b10 (yq 34) + b11 (yq 48)) - (192 * Sy q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_3 : (b12 (yq 13) + b13 (yq 27) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48)) - (3 * Sy q 14 ^ 2 + 45 * Sy q 7 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy3 6 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_4 : (b18 (yq 21) + b19 (yq 43) + b20 (yq 10) + b21 (yq 32)) - (68 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ -28 := by
    convert chainVal_zero_le_dpList yq sy4 (-28) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_5 : (b22 (yq 14) + b23 (yq 29) + b24 (yq 4) + b25 (yq 9) + b26 (yq 19) + b27 (yq 24) + b28 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq39, hq44, Yf_7, Yf_1]; ring
  have hcy_6 : (b29 (yq 3) + b30 (yq 7) + b31 (yq 15) + b32 (yq 19) + b33 (yq 27) + b34 (yq 31) + b35 (yq 43)) - (32 * Sy q 4 ^ 2) ≤ 13999 := by
    convert chainVal_zero_le_dpList yq sy6 13999 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq11, hq23, hq35, hq39, hq47, Yf_35, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14) + m7 (q 29)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 19)) + (m15 (q 21) + m16 (q 43)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7)) + (a3 (xq 19) + a4 (xq 9) + a5 (xq 29)) + (a6 (xq 20) + a7 (xq 6) + a8 (xq 13) + a9 (xq 27) + a10 (xq 34) + a11 (xq 48)) + (a12 (xq 13) + a13 (xq 27) + a14 (xq 6) + a15 (xq 20) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 21) + a19 (xq 43) + a20 (xq 10) + a21 (xq 32)) + (a22 (xq 14) + a23 (xq 29) + a24 (xq 4) + a25 (xq 9) + a26 (xq 19) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 3) + a30 (xq 7) + a31 (xq 15) + a32 (xq 19) + a33 (xq 27) + a34 (xq 31) + a35 (xq 43)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7)) + (b3 (yq 19) + b4 (yq 9) + b5 (yq 29)) + (b6 (yq 20) + b7 (yq 6) + b8 (yq 13) + b9 (yq 27) + b10 (yq 34) + b11 (yq 48)) + (b12 (yq 13) + b13 (yq 27) + b14 (yq 6) + b15 (yq 20) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 21) + b19 (yq 43) + b20 (yq 10) + b21 (yq 32)) + (b22 (yq 14) + b23 (yq 29) + b24 (yq 4) + b25 (yq 9) + b26 (yq 19) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 3) + b30 (yq 7) + b31 (yq 15) + b32 (yq 19) + b33 (yq 27) + b34 (yq 31) + b35 (yq 43)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + (a29 (xq 3) + b29 (yq 3)) + (a24 (xq 4) + b24 (yq 4)) + (m0 (q 5)) + (a7 (xq 6) + a14 (xq 6) + b7 (yq 6) + b14 (yq 6)) + (a2 (xq 7) + a30 (xq 7) + b2 (yq 7) + b30 (yq 7)) + (m2 (q 8)) + (a4 (xq 9) + a25 (xq 9) + b4 (yq 9) + b25 (yq 9)) + (a20 (xq 10) + b20 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m4 (q 13) + a8 (xq 13) + a12 (xq 13) + b8 (yq 13) + b12 (yq 13)) + (m6 (q 14) + a22 (xq 14) + b22 (yq 14)) + (m8 (q 15) + a0 (xq 15) + a31 (xq 15) + b0 (yq 15) + b31 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + (m14 (q 19) + a3 (xq 19) + a26 (xq 19) + a32 (xq 19) + b3 (yq 19) + b26 (yq 19) + b32 (yq 19)) + (a6 (xq 20) + a15 (xq 20) + b6 (yq 20) + b15 (yq 20)) + (m15 (q 21) + a18 (xq 21) + b18 (yq 21)) + (m17 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (m3 (q 26)) + (m5 (q 27) + a9 (xq 27) + a13 (xq 27) + a33 (xq 27) + b9 (yq 27) + b13 (yq 27) + b33 (yq 27)) + 0 + (m1 (q 29) + m7 (q 29) + a5 (xq 29) + a23 (xq 29) + b5 (yq 29) + b23 (yq 29)) + 0 + (m9 (q 31) + a1 (xq 31) + a34 (xq 31) + b1 (yq 31) + b34 (yq 31)) + (a21 (xq 32) + b21 (yq 32)) + (m11 (q 33)) + (a10 (xq 34) + a16 (xq 34) + a28 (xq 34) + b10 (yq 34) + b16 (yq 34) + b28 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + 0 + 0 + 0 + 0 + (m16 (q 43) + a19 (xq 43) + a35 (xq 43) + b19 (yq 43) + b35 (yq 43)) + 0 + (m18 (q 45)) + 0 + 0 + (a11 (xq 48) + a17 (xq 48) + b11 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 96 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 92 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 97 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 128 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 91 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 30 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 64 * Sx q 10 ^ 2 + 79 * Sx q 21 ^ 2 + 3 * Sx q 14 ^ 2 + 36 * Sx q 7 ^ 2 + 68 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 32 * Sx q 4 ^ 2 + 192 * Sx q 13 ^ 2 + 30 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 64 * Sy q 10 ^ 2 + 192 * Sy q 21 ^ 2 + 3 * Sy q 14 ^ 2 + 45 * Sy q 7 ^ 2 + 68 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 32 * Sy q 4 ^ 2 + 192 * Sy q 13 ^ 2) + 640 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 21), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_20, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L10


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 h44 h20
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  dsimp only; rw [obj_eq_grid g q hq]
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
  have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
  have hq29 : q 29 = 5 ∨ q 29 = 13 := by
    rcases h29 with h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Fin.ext (by simp [hq, h]))
  have hq39 : q 39 = 1 ∨ q 39 = 7 := by
    rcases h39 with h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Fin.ext (by simp [hq, h]))
  have hq19 : q 19 = 41 ∨ q 19 = 47 := by
    rcases h19 with h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Fin.ext (by simp [hq, h]))
  have hq20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20 := by
    rcases h20 with h | h | h | h | h
    · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h])))))
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h])))))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
  rcases h44 with h44_56 | h44_01
  · have hq44_41 : q 44 = 41 := Fin.ext (by simp [hq, h44_56])
    have hq19_47 : q 19 = 47 := by
      rcases hq19 with h | h
      · exact absurd (q.injective (h.trans hq44_41.symm)) (by decide)
      · exact h
    rcases hq39 with heq_39_1 | heq_39_7
    · by_cases heq_27_2 : q 27 = 2
      · by_cases heq_5_4 : q 5 = 4
        · by_cases heq_32_45 : q 32 = 45
          · exact L0.bound q heq_5_4 hq11 hq17 hq19_47 hq23 heq_27_2 heq_32_45 hq35 heq_39_1 hq41 hq44_41 hq47 hq20 hq29
          ·
            by_cases heq_32_40 : q 32 = 40
            · exact L1.bound q heq_5_4 hq11 hq17 hq19_47 hq23 heq_27_2 heq_32_40 hq35 heq_39_1 hq41 hq44_41 hq47 hq20 hq29
            · exact L2.bound q heq_5_4 hq11 hq17 hq19_47 hq23 heq_27_2 hq35 heq_39_1 hq41 hq44_41 hq47 hq20 hq29 heq_32_40 heq_32_45
        ·
          by_cases heq_5_12 : q 5 = 12
          · exact L3.bound q heq_5_12 hq11 hq17 hq19_47 hq23 heq_27_2 hq35 heq_39_1 hq41 hq44_41 hq47 hq20 hq29
          · exact L4.bound q hq11 hq17 hq19_47 hq23 heq_27_2 hq35 heq_39_1 hq41 hq44_41 hq47 hq20 hq29 heq_5_4 heq_5_12
      ·
        by_cases heq_27_4 : q 27 = 4
        · by_cases heq_45_2 : q 45 = 2
          · exact L5.bound q hq11 hq17 hq19_47 hq23 heq_27_4 hq35 heq_39_1 hq41 hq44_41 heq_45_2 hq47 hq20 hq29
          ·
            by_cases heq_45_3 : q 45 = 3
            · exact L6.bound q hq11 hq17 hq19_47 hq23 heq_27_4 hq35 heq_39_1 hq41 hq44_41 heq_45_3 hq47 hq20 hq29
            · exact L7.bound q hq11 hq17 hq19_47 hq23 heq_27_4 hq35 heq_39_1 hq41 hq44_41 hq47 hq20 hq29 heq_45_2 heq_45_3
        · exact L8.bound q hq11 hq17 hq19_47 hq23 hq35 heq_39_1 hq41 hq44_41 hq47 hq20 hq29 heq_27_2 heq_27_4
    · exact L9.bound q hq11 hq17 hq19_47 hq23 hq35 heq_39_7 hq41 hq44_41 hq47 hq20 hq29
  · have hq44_1 : q 44 = 1 := Fin.ext (by simp [hq, h44_01])
    have hq39_7 : q 39 = 7 := by
      rcases hq39 with h | h
      · exact absurd (q.injective (h.trans hq44_1.symm)) (by decide)
      · exact h
    exact L10.bound q hq11 hq17 hq23 hq35 hq39_7 hq41 hq44_1 hq47 hq19 hq20 hq29

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.solve
