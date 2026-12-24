import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1: closes g 43 = (0, 1) via 3 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1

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
private def U : Fin 49 → ℤ := f49 (f7 (-6895) (-6127) (-7653) 0 (-5743) 1 0) (f7 (-5723) 0 0 (-6400) 33488 0 1) (f7 1 1 (-5779) 33904 (-5742) 34320 30576) (f7 1 (-5121) 57888 0 (-3553) (-3619) 25120) (f7 (-6895) 40976 (-6895) 1 0 (-4371) 0) (f7 58464 (-6895) (-3767) (-2630) 39312 (-6895) 59040) (f7 (-6895) 32656 35568 (-2836) (-6895) 64800 (-5248))
private def V : Fin 49 → ℤ := f49 (f7 0 0 21296 19424 21268 0 0) (f7 0 17533 12515 11073 12488 17506 0) (f7 21350 12543 8463 7679 8463 12488 21396) (f7 19510 11087 7679 6895 7679 11073 19446) (f7 21350 12543 8463 7679 8463 12488 0) (f7 0 17533 12543 11073 12515 17506 0) (f7 0 0 21424 19360 21680 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-45) 0 45 0 0) (f7 0 130 (-180) (-135) 0 157 0) (f7 (-73) (-180) (-226) (-180) (-1327) 180 428) (f7 (-96) (-135) (-180) (-135) (-2359) 226 541) (f7 (-51) (-6) (-45) 0 (-1351) 361 0) (f7 0 130 175 (-551) 361 120 0) (f7 0 0 400 535 677 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 135 180 226 0 0) (f7 0 310 0 45 180 337 0) (f7 108 0 (-45) 0 135 361 608) (f7 84 45 0 45 (-2292) 406 722) (f7 130 175 (-1191) 180 (-1191) 112 0) (f7 0 310 355 406 541 767 0) (f7 0 0 581 226 (-318) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-4656) (-4464) (-4144) 0 0) (f7 0 (-5424) (-5360) (-5168) (-4848) (-4400) 0) (f7 (-5936) (-6000) (-5936) (-5744) (-5424) (-4976) (-4400)) (f7 (-6384) (-6448) (-6384) (-6192) (-5872) (-5424) (-4848)) (f7 (-6704) (-6768) (-6704) (-6512) (-6192) (-5744) 0) (f7 0 (-6960) (-6896) (-6704) (-6384) (-5936) 0) (f7 0 0 (-6960) (-6768) (-6448) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-16) (-112) (-16) 0 0) (f7 0 560 272 176 272 560 0) (f7 1520 1040 752 656 752 1040 1520) (f7 2192 1712 1424 1328 1424 1712 2192) (f7 3056 2576 2288 2192 2288 2576 0) (f7 0 3632 3344 3248 3344 3632 0) (f7 0 0 4592 4496 4592 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 2304 3200 4352 0 0) (f7 0 1024 1664 2560 3712 5120 0) (f7 256 640 1280 2176 3328 4736 6400) (f7 128 512 1152 2048 3200 4608 6272) (f7 256 640 1280 2176 3328 4736 0) (f7 0 1024 1664 2560 3712 5120 0) (f7 0 0 2304 3200 4352 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 1440 1040 800 0 0) (f7 0 923 1040 (-2671) (-1638) 320 0) (f7 1723 (-1876) (-5659) (-7067) (-5403) (-2452) 160) (f7 (-112) 923 (-6904) 283 (-6648) 0 80) (f7 1243 (-1199) 443 (-6390) 123 80 0) (f7 0 603 363 283 203 0 0) (f7 0 0 283 155 283 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 1360 117 720 0 0) (f7 0 (-642) 960 (-3414) 320 240 0) (f7 1803 (-2779) (-5739) (-7147) 80 0 80) (f7 1563 1003 603 (-8392) 0 (-80) 0) (f7 1163 763 523 283 (-4806) 0 0) (f7 0 523 283 (-3071) 123 80 0) (f7 0 0 203 123 203 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-512) (-256) 0 0 0) (f7 0 (-305) (-256) (-18) (-229) (-485) 0) (f7 (-27) (-283) (-27) 238 (-91) (-229) (-485)) (f7 (-2067) (-27) (-603) (-1115) (-603) (-110) (-2003)) (f7 (-27) (-283) (-27) (-603) 0 (-229) 0) (f7 0 (-539) (-283) (-27) (-256) (-485) 0) (f7 0 0 (-2684) (-1916) (-512) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 512 283 539 0 0) (f7 0 485 256 27 283 539 0) (f7 485 229 0 256 (-731) 283 (-225)) (f7 (-19) 110 (-1627) (-2523) (-1627) 27 283) (f7 485 229 (-731) (-1627) (-731) 283 0) (f7 0 485 229 18 256 305 0) (f7 0 0 (-252) 256 512 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-261) (-1441) 184 0 0) (f7 0 (-911) 27 184 55 (-883) 0) (f7 (-2008) 0 184 (-576) 0 55 (-2053)) (f7 (-17) 271 (-576) (-1152) 288 335 47) (f7 (-2008) 0 288 (-576) 315 55 0) (f7 0 (-911) 0 248 27 (-233) 0) (f7 0 0 (-288) (-1377) 88 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-88) 40 288 0 0) (f7 0 233 (-27) (-248) 0 288 0) (f7 233 (-55) (-315) (-27) (-288) 0 288) (f7 (-47) (-335) (-288) 0 0 (-271) 17) (f7 0 (-55) 0 104 (-1207) 0 0) (f7 0 233 (-55) (-184) (-27) 261 0) (f7 0 0 (-184) 104 261 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 7200 6400 5920 0 0) (f7 0 6560 5440 4640 4160 4000 0) (f7 6560 5120 4000 3200 2720 2560 2720) (f7 5440 4000 2880 2080 1600 1440 1600) (f7 4640 3200 2080 1280 800 640 0) (f7 0 2720 1600 800 320 160 0) (f7 0 0 1440 640 160 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-1295) (-352) (-133) 0 0) (f7 0 (-508) 46 0 73 (-279) 0) (f7 (-1349) 46 398 (-1070) (-366) 73 (-1395)) (f7 (-366) (-14) (-1070) (-1774) (-1070) 0 (-933)) (f7 (-160) 46 0 (-1070) (-279) 73 0) (f7 0 (-508) 46 0 46 (-279) 0) (f7 0 0 (-1423) (-352) (-306) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 306 352 306 0 0) (f7 0 279 (-46) 0 (-46) 306 0) (f7 279 (-73) 279 352 (-1883) (-46) 160) (f7 352 0 (-2971) (-4059) (-2971) 14 366) (f7 279 (-73) (-1883) (-2971) (-398) (-292) 0) (f7 0 279 (-73) 0 (-46) 306 0) (f7 0 0 133 352 306 0 0)
private def a0 : Fin 7 → ℤ := f7 5 (-27) 5 0 261 (-27) 773
private def a1 : Fin 7 → ℤ := f7 1825 1825 1825 1825 1825 1825 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 (-1825) (-1825) (-1825) (-1825) (-1825) (-1825) (-1825)
private def a4 : Fin 7 → ℤ := f7 0 0 (-12) 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 1051 699 0 187 27 (-69) (-101)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-114) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 (-3813) 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-9) (-24) (-40) 0 (-15) 12 9
private def a8 : Fin 7 → ℤ := f7 0 (-15) (-30) 9 (-100) (-15) 18
private def a9 : Fin 7 → ℤ := f7 (-79) (-61) (-43) (-61) (-43) (-61) (-43)
private def a10 : Fin 7 → ℤ := f7 0 18 0 18 (-1060) 18 0
private def a11 : Fin 7 → ℤ := f7 802 820 838 820 838 820 838
private def a12 : Fin 7 → ℤ := f7 (-893) (-875) (-893) (-875) (-893) (-875) (-857)
private def a13 : Fin 7 → ℤ := f7 0 18 0 18 (-34) 18 37
private def b7 : Fin 7 → ℤ := f7 (-3430) (-3430) (-3430) (-3430) (-3430) (-3430) (-3430)
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 (-1940) (-1940) (-1940) (-2192) (-1940) (-1940) (-1940)
private def b11 : Fin 7 → ℤ := f7 1940 1940 1940 1940 1940 1940 1940
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 (-7) 0 0
private def a14 : Fin 7 → ℤ := f7 1116 734 1564 1274 887 1054 1221
private def a15 : Fin 7 → ℤ := f7 (-158) 123 290 0 (-386) (-219) (-53)
private def a16 : Fin 7 → ℤ := f7 402 160 (-64) (-160) (-64) 96 407
private def a17 : Fin 7 → ℤ := f7 73 169 160 128 160 128 32
private def b14 : Fin 7 → ℤ := f7 208 (-631) 272 144 16 0 80
private def b15 : Fin 7 → ℤ := f7 1072 1546 1626 1498 1370 1354 1434
private def b16 : Fin 7 → ℤ := f7 3797 3621 3386 3381 3413 3637 3861
private def b17 : Fin 7 → ℤ := f7 (-5103) (-4943) (-4911) (-4879) (-4783) (-4623) (-5606)
private def a18 : Fin 7 → ℤ := f7 (-5235) (-5235) (-5235) (-5235) (-5235) (-5235) (-5235)
private def a19 : Fin 7 → ℤ := f7 0 0 (-1536) 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 (-1154) (-1154) (-1154) (-1154) (-1154) (-1154) (-1154)
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 (-1157) (-14) 0 14 27 41 55
private def b19 : Fin 7 → ℤ := f7 (-27) (-14) 0 (-160) 27 41 55
private def b20 : Fin 7 → ℤ := f7 14 27 41 55 69 82 96
private def b21 : Fin 7 → ℤ := f7 (-110) (-14) 0 14 27 41 27
private def a22 : Fin 7 → ℤ := f7 0 (-14) (-27) (-2523) (-27) (-41) (-41)
private def a23 : Fin 7 → ℤ := f7 (-1098) 0 (-14) (-14) (-14) (-27) (-41)
private def a24 : Fin 7 → ℤ := f7 41 27 14 14 14 0 0
private def a25 : Fin 7 → ℤ := f7 (-27) 14 0 0 0 (-14) (-55)
private def b22 : Fin 7 → ℤ := f7 0 (-1042) 0 0 0 (-1070) 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 (-3227) (-3127) (-2085) (-1143) (-1846) 0 101
private def a27 : Fin 7 → ℤ := f7 0 1042 1143 1166 1161 1042 882
private def a28 : Fin 7 → ℤ := f7 (-983) (-1143) (-1262) (-1266) (-1243) (-1143) (-1042)
private def b26 : Fin 7 → ℤ := f7 (-934) (-916) (-797) (-948) (-660) (-642) (-752)
private def b27 : Fin 7 → ℤ := f7 (-174) (-155) (-37) (-18) 0 (-110) (-219)
private def b28 : Fin 7 → ℤ := f7 165 55 (-55) (-37) (-18) 0 119
private def a29 : Fin 7 → ℤ := f7 (-55) (-1390) 0 (-270) 0 (-1390) 0
private def a30 : Fin 7 → ℤ := f7 (-1496) 55 0 55 0 55 0
private def a31 : Fin 7 → ℤ := f7 (-2231) (-110) (-1006) (-718) (-110) (-110) (-55)
private def a32 : Fin 7 → ℤ := f7 (-55) 0 (-55) 0 (-55) 0 (-1487)
private def a33 : Fin 7 → ℤ := f7 55 0 55 0 55 (-9) 55
private def b29 : Fin 7 → ℤ := f7 0 (-55) (-110) (-55) (-110) (-55) (-110)
private def b30 : Fin 7 → ℤ := f7 0 55 0 55 0 55 0
private def b31 : Fin 7 → ℤ := f7 5592 5537 5592 5537 5592 5537 5482
private def b32 : Fin 7 → ℤ := f7 (-5688) (-5647) (-5688) (-5633) (-5688) (-5633) (-5688)
private def b33 : Fin 7 → ℤ := f7 41 (-14) 41 (-14) 41 (-14) 41
private def a34 : Fin 7 → ℤ := f7 (-5701) (-5633) (-5756) (-5688) (-5729) (-5633) (-5674)
private def a35 : Fin 7 → ℤ := f7 (-82) (-14) (-137) (-69) (-110) (-14) (-55)
private def a36 : Fin 7 → ℤ := f7 41 0 (-14) (-55) 14 0 69
private def b34 : Fin 7 → ℤ := f7 7 41 14 0 34 69 55
private def b35 : Fin 7 → ℤ := f7 (-48) (-14) (-41) (-55) (-21) 14 0
private def b36 : Fin 7 → ℤ := f7 21 55 27 14 48 82 69
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m2 s + a31 (xIdx s) + b31 (yIdx s)
  | 10 => a27 (xIdx s) + b27 (yIdx s)
  | 12 => a34 (xIdx s) + b34 (yIdx s)
  | 13 => m3 s + a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m4 s + a3 (xIdx s) + a11 (xIdx s) + a29 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b29 (yIdx s)
  | 15 => m5 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 21 => m11 s + a26 (xIdx s) + b26 (yIdx s)
  | 22 => m12 s
  | 24 => a32 (xIdx s) + b32 (yIdx s)
  | 25 => a35 (xIdx s) + b35 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m6 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 33 => m8 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a33 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b33 (yIdx s)
  | 37 => m10 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a36 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b36 (yIdx s)
  | 45 => m13 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 34 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 11 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 107 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 16 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ -7024 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 24 * ((8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -208 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 32 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 20 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 203 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m11 s0 - 40 * ((-6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 8 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -27 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 6, fun _ => 0), (26, a8, 0, fun _ => 0), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -14 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 12 * s ^ 2), (7, a16, 2, fun s => 16 * s ^ 2), (3, a17, (-2), fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1464 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 4, fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -6389 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 8, fun _ => 0), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 3 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 2 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, (-6), fun _ => 0), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 40 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 16 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 48 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -5701 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 8 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -101 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 6, fun _ => 0), (26, b8, 0, fun _ => 0), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -3430 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 12 * s ^ 2), (7, b16, 0, fun s => 16 * s ^ 2), (3, b17, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 6, fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 3 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 58 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, 0, fun _ => 0), (6, b23, 6, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b26, (-4), fun _ => 0), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 40 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -696 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun _ => 0), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (24, b32, 0, fun _ => 0), (34, b33, 0, fun s => 16 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b34, 0, fun _ => 0), (25, b35, 0, fun _ => 0), (38, b36, 0, fun s => 48 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 69 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 423541 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 513474 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 34) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 1) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 937015 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 107 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -7024 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : m3 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -208 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_34, Xf_42, Yf_34, Yf_42]; linarith
  have h2d_15 : m4 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 20 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 203 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m11 (q 21) - 40 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 0 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_1, Yf_1]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (8 * Sx q 6 ^ 2) ≤ -27 := by
    convert chainVal_zero_le_dpList xq sx0 (-27) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (4 * Sx q 3 ^ 2) ≤ -14 := by
    convert chainVal_zero_le_dpList xq sx1 (-14) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (12 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 1464 := by
    convert chainVal_zero_le_dpList xq sx2 1464 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_41, Xf_48, Xf_34, Xf_6, Xf_7, Xf_1, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ -6389 := by
    convert chainVal_zero_le_dpList xq sx3 (-6389) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (3 * Sx q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx4 2 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_34, Xf_42]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) - (40 * Sx q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_1]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -5701 := by
    convert chainVal_zero_le_dpList xq sx7 (-5701) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (8 * Sy q 6 ^ 2) ≤ -101 := by
    convert chainVal_zero_le_dpList yq sy0 (-101) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (0) ≤ -3430 := by
    convert chainVal_zero_le_dpList yq sy1 (-3430) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (12 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_41, Yf_48, Yf_34, Yf_6, Yf_7, Yf_1, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (3 * Sy q 7 ^ 2) ≤ 58 := by
    convert chainVal_zero_le_dpList yq sy3 58 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_34, Yf_42]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) - (40 * Sy q 11 ^ 2) ≤ -696 := by
    convert chainVal_zero_le_dpList yq sy5 (-696) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq43, Yf_1]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 69 := by
    convert chainVal_zero_le_dpList yq sy7 69 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13)) + (m4 (q 14)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) + (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a31 (xq 9) + b31 (yq 9)) + (a27 (xq 10) + b27 (yq 10)) + 0 + (a34 (xq 12) + b34 (yq 12)) + (m3 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m4 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a26 (xq 21) + b26 (yq 21)) + (m12 (q 22)) + 0 + (a32 (xq 24) + b32 (yq 24)) + (a35 (xq 25) + b35 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a28 (xq 32) + b5 (yq 32) + b12 (yq 32) + b28 (yq 32)) + (m8 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a33 (xq 34) + b20 (yq 34) + b24 (yq 34) + b33 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a36 (xq 38) + b6 (yq 38) + b13 (yq 38) + b36 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 20 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 40 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 6 ^ 2 + 4 * Sx q 3 ^ 2 + 12 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 3 * Sx q 7 ^ 2 + 40 * Sx q 11 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 12 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 3 * Sy q 7 ^ 2 + 40 * Sy q 11 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 352 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-16503) (-14967) 1 (-12749) 0 0 1) (f7 (-6875) (-23558) 0 (-13559) 66976 1 0) (f7 1 1 (-14455) 67808 (-11447) 68640 61152) (f7 0 (-13022) 115776 (-9851) (-9723) 1 50240) (f7 (-16503) 81952 (-16503) 1 (-6290) (-11284) (-9219)) (f7 116928 (-16503) (-10708) (-9524) 78624 (-16503) 118080) (f7 (-16503) 65312 71136 (-8332) (-16503) 129600 (-13212))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 41324 45097 0 0) (f7 0 37597 27615 24771 27573 37712 0) (f7 45085 27615 19639 18071 19639 27730 45431) (f7 41529 24849 18071 16503 18071 24964 41516) (f7 45241 27770 19639 18071 19639 27885 45586) (f7 0 37910 27927 24926 27885 37868 0) (f7 0 0 45963 41643 46224 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 640 320 0 0) (f7 0 1600 1024 576 256 64 0) (f7 2368 1664 1088 640 320 128 64) (f7 2560 1856 1280 832 512 320 256) (f7 2880 2176 1600 1152 832 640 576) (f7 0 2624 2048 1600 1280 1088 0) (f7 0 0 2624 2176 1856 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-342) (-267) 0 0) (f7 0 0 (-634) (-1510) (-334) 0 0) (f7 (-409) (-634) (-708) (-634) (-3148) (-35) 162) (f7 (-366) (-559) (-634) (-559) (-334) 40 563) (f7 (-292) (-334) (-409) (-334) (-110) 264 84) (f7 0 8 (-35) 40 264 165 0) (f7 0 0 488 563 788 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 67 142 0 0) (f7 0 409 (-224) (-150) 75 409 0) (f7 0 (-224) (-299) (-5018) 0 374 858) (f7 43 (-150) (-224) (-150) 75 449 972) (f7 118 (-304) 0 (-4941) 299 673 1197) (f7 0 252 374 449 673 166 0) (f7 0 0 898 972 8 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-14651) (-14011) 0 0) (f7 0 (-16571) (-16443) (-16059) (-15419) (-14523) 0) (f7 (-17595) (-17723) (-17595) (-17211) (-16571) (-15675) (-14523)) (f7 (-18491) (-18619) (-18491) (-18107) (-17467) (-16571) (-15419)) (f7 (-19131) (-19259) (-19131) (-18747) (-18107) (-17211) (-16059)) (f7 0 (-19643) (-19515) (-19131) (-18491) (-17595) 0) (f7 0 0 (-19643) (-19259) (-18619) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-11623) (-12967) 0 0) (f7 0 (-8743) (-10855) (-12583) (-13927) (-14887) 0) (f7 (-6823) (-9319) (-11431) (-13159) (-14503) (-15463) (-16039)) (f7 (-7015) (-9511) (-11623) (-13351) (-14695) (-15655) (-16231)) (f7 (-6823) (-9319) (-11431) (-13159) (-14503) (-15463) (-16039)) (f7 0 (-8743) (-10855) (-12583) (-13927) (-14887) 0) (f7 0 0 (-9895) (-11623) (-12967) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 6400 8704 0 0) (f7 0 2048 3328 5120 7424 10240 0) (f7 512 1280 2560 4352 6656 9472 12800) (f7 256 1024 2304 4096 6400 9216 12544) (f7 512 1280 2560 4352 6656 9472 12800) (f7 0 2048 3328 5120 7424 10240 0) (f7 0 0 4608 6400 8704 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 2531 1989 0 0) (f7 0 3074 (-3401) 1627 1085 904 0) (f7 2712 (-3839) (-11188) 723 542 362 542) (f7 1808 (-5446) 362 181 0 181 362) (f7 1266 362 (-181) (-362) (-181) 0 542) (f7 0 181 (-5161) (-542) (-4859) (-181) 0) (f7 0 0 (-181) (-362) (-181) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 2893 2350 0 0) (f7 0 644 2893 1989 (-4395) (-392) 0) (f7 707 (-3478) (-10826) (-13759) (-10566) 723 904) (f7 (-110) (-5084) 723 542 723 (-6120) 723) (f7 1627 (-3478) (-10670) 0 181 723 904) (f7 0 542 0 (-181) 0 542 0) (f7 0 0 181 0 181 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 119 (-4722) 0 0) (f7 0 (-297) (-199) 53 (-157) (-2521) 0) (f7 (-4710) (-199) 313 565 197 (-315) (-5056)) (f7 (-3746) 157 565 (-2048) (-1024) 42 (-3733)) (f7 0 (-355) 0 (-1024) 42 (-470) 0) (f7 0 (-453) (-512) 0 (-470) (-568) 0) (f7 0 0 (-5588) (-512) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 512 1024 0 0) (f7 0 568 470 0 512 453 0) (f7 0 470 (-42) (-3427) (-1635) 355 0) (f7 470 (-42) (-3427) (-53) (-3427) (-157) 355) (f7 (-356) 315 (-1635) (-3427) (-1635) 199 711) (f7 0 669 157 (-53) 199 297 0) (f7 0 0 393 (-119) (-1339) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2880) (-3101) 0 0) (f7 0 (-4390) (-2567) (-2304) (-2525) (-3101) 0) (f7 (-3143) (-2567) (-1991) (-3904) (-2752) (-2683) (-2652)) (f7 (-5602) (-2521) (-1571) 0 (-1728) (-2636) (-3212)) (f7 (-2521) (-2723) (-2304) (-3904) (-2262) (-2838) (-2808)) (f7 0 (-4702) (-2880) (-2505) (-2838) (-4660) 0) (f7 0 0 (-7316) (-5716) (-7576) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 777 1152 0 0) (f7 0 1110 534 (-110) 576 901 0) (f7 504 534 (-1955) (-1728) (-1152) 419 217) (f7 908 0 (-3875) (-157) (-1728) (-157) 793) (f7 348 379 (-1955) (-1728) (-1152) 263 839) (f7 0 797 221 0 263 839 0) (f7 0 0 797 576 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 12800 11840 0 0) (f7 0 13120 10880 9280 8320 8000 0) (f7 13120 10240 8000 6400 5440 5120 5440) (f7 10880 8000 5760 4160 3200 2880 3200) (f7 9280 6400 4160 2560 1600 1280 1600) (f7 0 5440 3200 1600 640 320 0) (f7 0 0 2880 1280 320 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-549) (-2315) 0 0) (f7 0 (-417) 287 155 329 (-375) 0) (f7 (-186) 287 155 (-549) 155 172 (-532)) (f7 (-1723) 78 (-2073) 155 (-2073) 155 (-1710)) (f7 (-341) 132 (-665) (-2073) (-665) 17 (-2804)) (f7 0 (-572) (-25) 0 17 (-1037) 0) (f7 0 0 (-729) (-704) 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 704 729 0 0) (f7 0 687 (-17) (-1463) (-521) 572 0) (f7 687 (-17) 665 (-5995) (-3819) (-132) 341) (f7 549 (-155) 549 1253 (-5995) (-78) 626) (f7 532 (-718) (-155) 549 (-3819) (-287) 186) (f7 0 375 (-875) (-1618) (-833) 417 0) (f7 0 0 375 549 417 0 0)
private def a0 : Fin 7 → ℤ := f7 (-6697) (-6697) (-6697) (-6697) (-7287) (-6697) (-6697)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 9462 9462 9462 9462 9462 9462 9462
private def a4 : Fin 7 → ℤ := f7 (-9462) (-9462) (-9462) (-9462) (-9462) (-9462) (-9462)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-128) (-192) (-128) (-64) 0 (-64) 0
private def b1 : Fin 7 → ℤ := f7 (-18085) (-14364) (-14300) (-14364) (-14300) (-14479) (-14415)
private def b2 : Fin 7 → ℤ := f7 14364 14300 14260 14428 14132 14185 13447
private def b3 : Fin 7 → ℤ := f7 0 (-64) (-4329) 64 0 64 128
private def b4 : Fin 7 → ℤ := f7 (-64) (-128) (-64) 0 (-64) 0 64
private def b5 : Fin 7 → ℤ := f7 (-192) (-256) (-192) (-128) (-192) (-128) (-64)
private def b6 : Fin 7 → ℤ := f7 0 (-64) 0 64 0 64 128
private def a7 : Fin 7 → ℤ := f7 117 78 39 0 (-39) (-242) (-117)
private def a8 : Fin 7 → ℤ := f7 39 0 (-39) (-78) (-117) (-155) (-1186)
private def a9 : Fin 7 → ℤ := f7 0 (-39) (-78) (-117) (-155) (-194) (-233)
private def a10 : Fin 7 → ℤ := f7 0 (-39) (-78) (-227) (-155) (-1218) (-233)
private def a11 : Fin 7 → ℤ := f7 272 233 194 155 117 78 39
private def a12 : Fin 7 → ℤ := f7 194 155 117 78 39 0 (-39)
private def a13 : Fin 7 → ℤ := f7 155 117 78 39 0 (-39) (-78)
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-3657)
private def b10 : Fin 7 → ℤ := f7 0 0 0 (-355) 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 395 (-1575) 267 0 112 (-128) 56
private def a15 : Fin 7 → ℤ := f7 455 143 327 60 172 (-67) 117
private def a16 : Fin 7 → ℤ := f7 657 192 0 37 (-155) 37 319
private def a17 : Fin 7 → ℤ := f7 2022 1574 1254 896 576 384 (-192)
private def b14 : Fin 7 → ℤ := f7 (-218) (-843) 561 422 301 78 159
private def b15 : Fin 7 → ℤ := f7 281 (-1265) 139 0 (-121) (-343) (-262)
private def b16 : Fin 7 → ℤ := f7 613 165 (-31) (-95) (-159) (-53) 170
private def b17 : Fin 7 → ℤ := f7 86 22 (-42) (-64) 0 (-64) (-128)
private def a18 : Fin 7 → ℤ := f7 (-12857) (-12935) (-13013) (-13091) (-13168) (-13246) (-13324)
private def a19 : Fin 7 → ℤ := f7 13324 13246 13168 13020 13013 11158 12857
private def a20 : Fin 7 → ℤ := f7 389 311 233 155 78 0 (-78)
private def a21 : Fin 7 → ℤ := f7 78 155 78 0 (-78) (-155) (-389)
private def b18 : Fin 7 → ℤ := f7 (-2099) 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 (-2099) 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 (-1934) 0 (-1) 0 (-1) (-2)
private def a23 : Fin 7 → ℤ := f7 0 1 0 (-1) 0 (-1) (-2)
private def a24 : Fin 7 → ℤ := f7 0 (-1) (-2) (-1) (-2) (-2) (-2)
private def a25 : Fin 7 → ℤ := f7 (-2) 2 2 1 2 1 (-11)
private def b22 : Fin 7 → ℤ := f7 (-63) (-110) (-53) (-100) (-42) (-89) 0
private def b23 : Fin 7 → ℤ := f7 (-131) (-42) (-121) (-31) (-79) (-21) (-68)
private def b24 : Fin 7 → ℤ := f7 (-11) (-58) 0 (-47) 42 (-37) 53
private def b25 : Fin 7 → ℤ := f7 (-11) 79 0 89 42 (-37) (-304)
private def a26 : Fin 7 → ℤ := f7 (-358) (-447) (-4039) (-2140) (-354) (-177) 0
private def a27 : Fin 7 → ℤ := f7 (-177) 0 171 81 93 (-180) (-405)
private def a28 : Fin 7 → ℤ := f7 405 0 (-93) (-81) (-171) 0 177
private def b26 : Fin 7 → ℤ := f7 (-3868) (-4188) (-4167) (-4619) (-3984) (-3963) (-4272)
private def b27 : Fin 7 → ℤ := f7 0 21 184 205 226 (-94) (-404)
private def b28 : Fin 7 → ℤ := f7 94 (-226) (-546) (-515) (-494) (-473) (-310)
private def a29 : Fin 7 → ℤ := f7 (-10351) (-10426) (-10380) (-11041) (-10458) (-10582) (-10706)
private def a30 : Fin 7 → ℤ := f7 (-13938) (-13892) (-13967) (-13921) (-14045) (-13998) (-14122)
private def a31 : Fin 7 → ℤ := f7 13949 11057 13921 12963 13892 13817 13863
private def a32 : Fin 7 → ℤ := f7 (-2953) 0 (-75) (-29) (-153) (-106) (-181)
private def a33 : Fin 7 → ℤ := f7 210 86 132 31 104 (-24) 75
private def b29 : Fin 7 → ℤ := f7 246 (-2754) 82 0 (-82) (-164) (-246)
private def b30 : Fin 7 → ℤ := f7 164 82 0 1 (-81) (-163) (-245)
private def b31 : Fin 7 → ℤ := f7 (-1) (-83) (-183) (-247) (-329) (-2089) (-410)
private def b32 : Fin 7 → ℤ := f7 (-5536) (-3959) (-4041) (-4040) (-4122) (-4204) (-4286)
private def b33 : Fin 7 → ℤ := f7 4451 4323 4286 4204 4122 4040 4041
private def a34 : Fin 7 → ℤ := f7 161 232 (-46) 0 (-46) 77 (-3041)
private def a35 : Fin 7 → ℤ := f7 (-85) 0 (-482) (-232) (-637) (-155) (-404)
private def a36 : Fin 7 → ℤ := f7 1627 1618 1562 1413 1485 1490 1536
private def b34 : Fin 7 → ℤ := f7 (-13999) (-13969) (-14153) (-14123) (-14153) (-14084) (-14114)
private def b35 : Fin 7 → ℤ := f7 0 30 (-154) (-124) (-154) (-85) (-115)
private def b36 : Fin 7 → ℤ := f7 239 209 (-175) 55 85 94 124
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a31 (xIdx s) + b31 (yIdx s)
  | 10 => a27 (xIdx s) + b27 (yIdx s)
  | 12 => a34 (xIdx s) + b34 (yIdx s)
  | 13 => m4 s + a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a29 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b29 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a26 (xIdx s) + b26 (yIdx s)
  | 22 => m13 s
  | 24 => a32 (xIdx s) + b32 (yIdx s)
  | 25 => a35 (xIdx s) + b35 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 33 => m9 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a33 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b33 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a36 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b36 (yIdx s)
  | 45 => m14 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 2 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 18 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ -243 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 32 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ -19771 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ -16423 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 45 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 378 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -2304 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 80 * ((-6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -6697 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 6, fun _ => 0), (26, a8, 0, fun _ => 0), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 9 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 83 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 18 * s ^ 2), (7, a16, 2, fun s => 32 * s ^ 2), (3, a17, (-10), fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 183 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-4), fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 19 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 0, fun _ => 0), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, (-6), fun _ => 0), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -10380 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1491 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 6, fun _ => 0), (26, b8, 0, fun _ => 0), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 18 * s ^ 2), (7, b16, 0, fun s => 32 * s ^ 2), (3, b17, 0, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 13 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, (-2), fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, (-8), fun _ => 0), (6, b23, 6, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 22 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b26, (-4), fun _ => 0), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -4272 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun _ => 0), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (24, b32, 0, fun _ => 0), (34, b33, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 247 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b34, 0, fun _ => 0), (25, b35, 0, fun _ => 0), (38, b36, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -13999 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 777935 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1124579 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 1) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1902514 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 18 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -243 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -19771 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : m4 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -16423 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 45 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 378 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -2304 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m12 (q 21) - 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 0 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_1, Yf_1]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ -6697 := by
    convert chainVal_zero_le_dpList xq sx0 (-6697) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (9 * Sx q 3 ^ 2) ≤ 83 := by
    convert chainVal_zero_le_dpList xq sx1 83 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (18 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 183 := by
    convert chainVal_zero_le_dpList xq sx2 183 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_41, Xf_48, Xf_2, Xf_6, Xf_7, Xf_1, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (19 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_2, Xf_42]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (0) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx4 3 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_1]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ -10380 := by
    convert chainVal_zero_le_dpList xq sx6 (-10380) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 1491 := by
    convert chainVal_zero_le_dpList xq sx7 1491 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (16 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (18 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList yq sy2 13 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_41, Yf_48, Yf_2, Yf_6, Yf_7, Yf_1, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (22 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_2, Yf_42]; ring
  have hcy_5 : (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) - (80 * Sy q 11 ^ 2) ≤ -4272 := by
    convert chainVal_zero_le_dpList yq sy5 (-4272) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq43, Yf_1]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 247 := by
    convert chainVal_zero_le_dpList yq sy6 247 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -13999 := by
    convert chainVal_zero_le_dpList yq sy7 (-13999) dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) + (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a31 (xq 9) + b31 (yq 9)) + (a27 (xq 10) + b27 (yq 10)) + 0 + (a34 (xq 12) + b34 (yq 12)) + (m4 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a26 (xq 21) + b26 (yq 21)) + (m13 (q 22)) + 0 + (a32 (xq 24) + b32 (yq 24)) + (a35 (xq 25) + b35 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a28 (xq 32) + b5 (yq 32) + b12 (yq 32) + b28 (yq 32)) + (m9 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a33 (xq 34) + b20 (yq 34) + b24 (yq 34) + b33 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a36 (xq 38) + b6 (yq 38) + b13 (yq 38) + b36 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 18 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 45 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 9 * Sx q 3 ^ 2 + 18 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 19 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 3 ^ 2 + 18 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 22 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-64190) (-51902) 0 (-21908) 0 1 0) (f7 0 0 1 (-20631) 535808 (-43876) 1) (f7 0 1 (-43217) 542464 (-39441) 549120 489216) (f7 0 (-35207) 926208 (-65314) (-13820) 1 1) (f7 (-64190) 655616 (-64190) 65343 0 (-27015) 53354) (f7 935424 (-64190) (-20551) 5156 628992 (-64190) 944640) (f7 (-64190) 522496 569088 815 (-64190) 1036800 (-38132))
private def V : Fin 49 → ℤ := f49 (f7 0 0 293178 263469 293386 0 0) (f7 0 232868 153753 130440 153224 232805 0) (f7 293606 153764 89278 76734 89278 153701 295625) (f7 264486 131179 76734 64190 76734 130917 263447) (f7 293620 154612 89278 76734 89278 154548 295639) (f7 0 234193 155089 131090 154560 233664 0) (f7 0 0 296882 263483 300281 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-745) 0 745 0 0) (f7 0 3115 (-2980) (-8571) 0 3115 0) (f7 (-745) (-2980) (-3725) (-2980) (-23908) 2980 7585) (f7 (-610) (-2235) (-2980) (-56224) (-40069) 3725 8940) (f7 135 0 (-22529) (-38889) (-22734) (-2719) 11175) (f7 0 3115 (-2992) 3725 (-2667) 9685 0) (f7 0 0 (-4044) 452 11175 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-135) 610 1355 0 0) (f7 0 3725 (-2370) (-1625) 610 3659 0) (f7 (-135) (-2370) (-23094) (-39454) (-135) 3590 (-2768)) (f7 0 (-1625) (-2370) (-1625) 610 4335 705) (f7 745 610 (-21919) 610 2845 6570 11785) (f7 0 3725 (-2382) 4335 (-95) 4125 0) (f7 0 0 8195 9550 11785 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 37888 40960 46080 0 0) (f7 0 25600 26624 29696 34816 41984 0) (f7 17408 16384 17408 20480 25600 32768 41984) (f7 10240 9216 10240 13312 18432 25600 34816) (f7 5120 4096 5120 8192 13312 20480 29696) (f7 0 1024 2048 5120 10240 17408 0) (f7 0 0 1024 4096 9216 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 29227 27713 29227 0 0) (f7 0 32254 27713 26200 0 30416 0) (f7 41335 9865 (-37755) (-56434) (-37547) 25875 27389) (f7 45876 38308 33767 29227 (-58695) (-2881) 25875) (f7 53444 45876 (-37741) 31929 27389 25875 27389) (f7 0 53444 44038 (-8437) (-477) 30416 0) (f7 0 0 51606 44038 24775 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 112878 111365 112878 0 0) (f7 0 115905 56817 109851 54934 111040 0) (f7 120677 117419 2411 (-18887) 0 63041 111040) (f7 129528 121960 114392 109851 (-21147) 108013 109527) (f7 137095 80440 7570 114392 111040 109527 111040) (f7 0 134068 126500 57747 65707 114068 0) (f7 0 0 128132 127690 123149 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 29695 (-1536) 17407 0 0) (f7 0 (-5140) 22015 (-50715) (-35165) (-1201) 0) (f7 24576 (-40789) (-89369) 9727 (-85971) (-36850) 5119) (f7 16896 9216 (-110539) (-132931) (-107141) (-47779) 3583) (f7 12288 4608 (-89355) (-111747) 0 3583 5119) (f7 0 3072 (-1536) (-3072) (-1536) 0 0) (f7 0 0 0 (-1536) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 3691 22015 6881 0 0) (f7 0 27648 22015 14335 9727 (-1201) 0) (f7 24576 16896 12288 9727 (-85971) 3583 5119) (f7 16896 9216 (-110539) 3072 (-107141) (-47779) 3583) (f7 12288 4608 (-89355) (-111747) 0 3583 5119) (f7 0 3072 (-40415) (-3072) (-36487) 0 0) (f7 0 0 0 (-1536) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-42601) (-33628) (-10423) 0 0) (f7 0 (-10952) (-6856) (-3446) (-6327) (-10423) 0) (f7 (-43029) (-6867) (-4096) 0 (-4096) (-6804) (-3555)) (f7 (-34645) (-3619) 0 4096 (-12780) (-3555) (-7651)) (f7 (-3619) (-7715) (-4096) 0 (-3567) (-7651) (-3555)) (f7 0 (-9251) (-8192) (-4096) (-7663) (-24559) 0) (f7 0 0 (-46305) (-5467) (-3567) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 3567 5467 9563 0 0) (f7 0 11747 7663 4096 8192 9251 0) (f7 2210 7651 3567 0 (-8502) 7715 191) (f7 7651 3555 0 4096 0 3619 7715) (f7 3555 6804 4096 0 4096 6867 10963) (f7 0 10423 6327 3446 6856 10952 0) (f7 0 0 10423 7542 (-4465) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-10119) (-28187) (-9590) 0 0) (f7 0 (-19347) (-5511) (-3597) (-4982) (-19283) 0) (f7 (-4697) (-5523) (-915) (-15532) (-6316) (-5459) (-10067)) (f7 (-9305) (-4697) (-15532) (-24748) (-15532) (-2593) (-7201)) (f7 (-36578) (-6370) (-2239) 0 (-2593) (-6307) (-38597)) (f7 0 (-20671) (-6847) (-4608) (-6318) (-20142) 0) (f7 0 0 (-11455) (-28201) (-43239) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 10926 9216 11455 0 0) (f7 0 10915 6318 4608 6847 10978 0) (f7 10915 6307 2593 0 (-12918) 6370 3966) (f7 7201 988 7201 4608 (-28278) 4697 9305) (f7 10067 5459 6316 0 (-12918) 5523 4697) (f7 0 9590 4982 3597 5511 10119 0) (f7 0 0 9590 8205 10119 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 45871 45871 45871 0 0) (f7 0 45871 45871 45871 45871 45871 0) (f7 45871 45871 45871 45871 45871 45871 45871) (f7 45871 45871 45871 45871 45871 45871 45871) (f7 45871 45871 45871 45871 45871 45871 45871) (f7 0 45871 45871 45871 45871 45871 0) (f7 0 0 45871 45871 45871 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-5632) (-20098) 0 0) (f7 0 (-5137) 495 0 1024 (-7133) 0) (f7 (-5137) 495 5632 0 (-6454) 547 (-5085)) (f7 (-5306) (-739) (-17718) 5632 0 1365 (-4267)) (f7 (-5996) (-364) (-5632) 0 5331 (-301) (-5099)) (f7 0 (-8521) (-364) (-650) (-301) (-7992) 0) (f7 0 0 (-5996) (-6282) (-5933) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 5933 6282 5996 0 0) (f7 0 5933 301 (-11447) (-4279) 5996 0) (f7 5099 301 (-30188) 0 5632 (-4756) 5996) (f7 4267 (-12186) 0 5632 (-47596) 739 5306) (f7 5085 (-547) (-30188) (-47596) (-5632) (-495) 5137) (f7 0 4608 (-1024) 0 (-495) 5137 0) (f7 0 0 4608 5632 0 0 0)
private def a0 : Fin 7 → ℤ := f7 566 0 375 1202 170 7727 12198
private def a1 : Fin 7 → ℤ := f7 191 137 0 (-137) (-191) (-328) (-465)
private def a2 : Fin 7 → ℤ := f7 274 137 0 (-54) (-191) (-1634) (-383)
private def a3 : Fin 7 → ℤ := f7 1368 1231 1177 1040 903 807 711
private def a4 : Fin 7 → ℤ := f7 (-657) (-794) (-931) (-985) (-2105) (-1259) (-1314)
private def a5 : Fin 7 → ℤ := f7 465 328 191 137 0 (-137) (-191)
private def a6 : Fin 7 → ℤ := f7 191 54 (-82) (-137) (-274) (-411) (-465)
private def b0 : Fin 7 → ℤ := f7 18432 12800 8192 1345 2048 512 0
private def b1 : Fin 7 → ℤ := f7 8384 8384 8384 8384 8384 8384 8384
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 (-8384) (-8384) (-8384) (-8384) (-10346) (-8384) (-8384)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 1238 895 983 1326 0 1342 1430
private def a8 : Fin 7 → ℤ := f7 255 (-88) 0 343 0 (-947) 447
private def a9 : Fin 7 → ℤ := f7 (-1125) (-750) (-566) (-750) (-375) (-750) (-375)
private def a10 : Fin 7 → ℤ := f7 (-41594) (-41219) (-41594) (-41219) (-41403) (-41219) (-41403)
private def a11 : Fin 7 → ℤ := f7 40477 40660 41035 40660 41035 18222 41035
private def a12 : Fin 7 → ℤ := f7 (-191) (-191) (-191) 184 0 184 559
private def a13 : Fin 7 → ℤ := f7 (-375) 0 (-375) 0 (-375) 0 375
private def b7 : Fin 7 → ℤ := f7 (-9404) (-9687) (-9725) (-9237) (-9520) (-9558) (-17915)
private def b8 : Fin 7 → ℤ := f7 284 0 (-37) 451 167 129 617
private def b9 : Fin 7 → ℤ := f7 (-56088) (-55732) (-55623) (-55266) (-55623) (-55469) (-55113)
private def b10 : Fin 7 → ℤ := f7 54423 54532 49418 54997 55354 55710 55354
private def b11 : Fin 7 → ℤ := f7 0 (-356) (-203) (-28) 137 301 465
private def b12 : Fin 7 → ℤ := f7 (-1332) (-1178) (-1535) (-1178) (-1069) (-713) (-356)
private def b13 : Fin 7 → ℤ := f7 (-619) (-465) (-822) (-465) (-356) 0 356
private def a14 : Fin 7 → ℤ := f7 72147 68755 72147 68741 72133 66695 72133
private def a15 : Fin 7 → ℤ := f7 3406 14 3406 0 3392 0 3392
private def a16 : Fin 7 → ℤ := f7 14618 11034 10522 11020 10508 11020 14604
private def a17 : Fin 7 → ℤ := f7 7398 5862 1078 1766 230 (-2330) (-3866)
private def a18 : Fin 7 → ℤ := f7 (-5120) (-7680) (-9216) (-11776) (-13312) (-15905) (-19489)
private def b14 : Fin 7 → ℤ := f7 (-6841) 477 2184 0 (-1214) (-3399) (-1691)
private def b15 : Fin 7 → ℤ := f7 (-3443) 3876 5583 3399 2184 0 1707
private def b16 : Fin 7 → ℤ := f7 5632 3906 2233 697 1756 4316 5375
private def b17 : Fin 7 → ℤ := f7 (-10310) (-8774) (-6691) (-7524) (-6162) (-7715) (-9268)
private def b18 : Fin 7 → ℤ := f7 (-529) (-16925) 0 (-3524) 2048 3584 5667
private def a19 : Fin 7 → ℤ := f7 (-8522) 8806 8806 8806 8806 8806 8806
private def a20 : Fin 7 → ℤ := f7 118 0 (-321) (-519) 118 118 118
private def a21 : Fin 7 → ℤ := f7 (-8924) (-8924) (-8924) (-12131) (-8924) (-11426) (-8924)
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-32996) (-32292) (-32632) (-31929) (-32103) (-32030) (-47901)
private def b20 : Fin 7 → ℤ := f7 32467 23033 32996 32656 32788 33185 33888
private def b21 : Fin 7 → ℤ := f7 (-1785) (-1959) (-1256) (-1596) (-892) (-1067) (-363)
private def b22 : Fin 7 → ℤ := f7 (-892) (-1232) (-529) (-703) 0 (-340) 363
private def b23 : Fin 7 → ℤ := f7 (-2110) 0 (-340) 363 189 262 (-15788)
private def a24 : Fin 7 → ℤ := f7 (-23288) (-24021) (-24351) (-24510) (-24804) (-24999) (-25732)
private def a25 : Fin 7 → ℤ := f7 294 0 (-159) (-893) (-1222) (-1381) (-1675)
private def a26 : Fin 7 → ℤ := f7 3124 3032 2680 1969 1832 1695 985
private def a27 : Fin 7 → ℤ := f7 (-496) (-848) (-1558) (-1695) (-1832) (-2543) (-2895)
private def a28 : Fin 7 → ℤ := f7 489 1199 848 137 0 (-137) (-2269)
private def b24 : Fin 7 → ℤ := f7 8250 8250 8250 5765 8250 0 8250
private def b25 : Fin 7 → ℤ := f7 8250 8250 8250 5765 8250 0 8250
private def b26 : Fin 7 → ℤ := f7 (-16478) (-16478) (-16478) (-16478) (-16478) (-16478) (-16657)
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 (-14717) 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 89470 62869 8695 6825 8681 2560 1479
private def a30 : Fin 7 → ℤ := f7 (-17672) (-16113) (-15693) (-15892) (-16541) (-16763) (-19323)
private def a31 : Fin 7 → ℤ := f7 17843 15283 14228 14413 14214 14281 16113
private def b29 : Fin 7 → ℤ := f7 54027 30289 12369 0 (-7151) (-9711) (-9711)
private def b30 : Fin 7 → ℤ := f7 (-3520) (-3520) (-3089) (-2560) (-2560) (-3258) (-5818)
private def b31 : Fin 7 → ℤ := f7 3258 698 0 0 0 529 960
private def a32 : Fin 7 → ℤ := f7 39218 28214 23094 16630 23354 28734 39998
private def a33 : Fin 7 → ℤ := f7 (-46951) (-42663) (-43426) (-42402) (-43166) (-42142) (-42906)
private def a34 : Fin 7 → ℤ := f7 8362 9386 8622 12911 20897 20333 21357
private def a35 : Fin 7 → ℤ := f7 (-4616) (-3592) (-4356) (-3332) (-4926) (-3072) (-3836)
private def a36 : Fin 7 → ℤ := f7 4096 723 4356 1985 4616 1094 4876
private def b32 : Fin 7 → ℤ := f7 2048 7168 (-13077) 31007 48415 7040 97941
private def b33 : Fin 7 → ℤ := f7 (-26244) (-1111) (-1024) (-737) (-1761) (-1474) (-2498)
private def b34 : Fin 7 → ℤ := f7 363 450 737 (-287) 0 (-1024) (-737)
private def b35 : Fin 7 → ℤ := f7 0 25133 25220 25506 24482 24769 23745
private def b36 : Fin 7 → ℤ := f7 (-23745) (-24769) (-24482) (-25506) (-25220) (-25133) (-24846)
private def a37 : Fin 7 → ℤ := f7 102 1432 (-1024) 0 (-1024) 573 (-580)
private def a38 : Fin 7 → ℤ := f7 2059 4073 0 2641 1617 3214 2061
private def a39 : Fin 7 → ℤ := f7 2456 1432 1152 0 1330 573 1597
private def b37 : Fin 7 → ℤ := f7 (-24769) (-64) (-857) (-746) (-857) 0 (-111)
private def b38 : Fin 7 → ℤ := f7 (-746) 111 (-682) (-571) (-682) 175 64
private def b39 : Fin 7 → ℤ := f7 682 571 0 (-111) 746 634 746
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
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2)) && (!(i.val == 27 && s.val == 34))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 64 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 186 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 20 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 256 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 378 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 137271 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 384 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2047 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 1152 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m11 s0 - 0 * ((-6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 45871 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 1408 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 128 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 34 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 2 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 6, fun _ => 0), (26, a8, 0, fun s => 7 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 93 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1244 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 128 * s ^ 2), (7, a16, 2, fun s => 256 * s ^ 2), (3, a17, (-4), fun _ => 0), (27, a18, 0, fun s => 128 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 75013 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 2, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun s => 5 * s ^ 2), (6, a26, (-4), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 177 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -23430 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, (-6), fun s => 640 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 640 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, 0, fun s => 512 * s ^ 2), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 256 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 768 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 4646 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 128 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 6, fun _ => 0), (26, b8, 0, fun s => 18 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 89 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -9680 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 128 * s ^ 2), (7, b16, 0, fun s => 256 * s ^ 2), (3, b17, 2, fun _ => 0), (27, b18, 0, fun s => 128 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -18 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, 0, fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 175 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 4 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun s => 5 * s ^ 2), (6, b26, 6, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, (-4), fun s => 640 * s ^ 2), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 640 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -12271 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 8, fun s => 512 * s ^ 2), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 256 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 768 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 7590202 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 6835747 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 1) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) (hne_27_34 : q 27 ≠ 34) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 27 && (q i).val == 34)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 34) = false := beq_false_of_ne (fun e => hne_27_34 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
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
  have hsum_link : 64 * (∑ i : Fin 49, W i * R (q i)) ≤ 14425949 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 64 * W i * R (q i)) = 64 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 186 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 20 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 378 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 137271 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 384 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 2047 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m11 (q 21) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 45871 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_1, Yf_1]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (128 * Sx q 6 ^ 2 + 34 * Sx q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx0 2 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (7 * Sx q 9 ^ 2 + 93 * Sx q 3 ^ 2) ≤ 1244 := by
    convert chainVal_zero_le_dpList xq sx1 1244 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (128 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2) ≤ 75013 := by
    convert chainVal_zero_le_dpList xq sx2 75013 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_1, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (5 * Sx q 14 ^ 2 + 177 * Sx q 7 ^ 2) ≤ -23430 := by
    convert chainVal_zero_le_dpList xq sx4 (-23430) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (640 * Sx q 22 ^ 2 + 640 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_1]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (512 * Sx q 15 ^ 2 + 256 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (768 * Sx q 13 ^ 2) ≤ 4646 := by
    convert chainVal_zero_le_dpList xq sx7 4646 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (128 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (18 * Sy q 9 ^ 2 + 89 * Sy q 3 ^ 2) ≤ -9680 := by
    convert chainVal_zero_le_dpList yq sy1 (-9680) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (128 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2) ≤ -18 := by
    convert chainVal_zero_le_dpList yq sy2 (-18) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_1, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (175 * Sy q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy3 4 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (5 * Sy q 14 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (640 * Sy q 22 ^ 2 + 640 * Sy q 11 ^ 2) ≤ -12271 := by
    convert chainVal_zero_le_dpList yq sy5 (-12271) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_1]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (512 * Sy q 15 ^ 2 + 256 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (768 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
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
  have hbud : (186 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 378 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 384 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 128 * Sx q 6 ^ 2 + 34 * Sx q 3 ^ 2 + 7 * Sx q 9 ^ 2 + 93 * Sx q 3 ^ 2 + 128 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2 + 5 * Sx q 14 ^ 2 + 177 * Sx q 7 ^ 2 + 640 * Sx q 22 ^ 2 + 640 * Sx q 11 ^ 2 + 512 * Sx q 15 ^ 2 + 256 * Sx q 5 ^ 2 + 768 * Sx q 13 ^ 2 + 128 * Sy q 6 ^ 2 + 18 * Sy q 9 ^ 2 + 89 * Sy q 3 ^ 2 + 128 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2 + 175 * Sy q 7 ^ 2 + 5 * Sy q 14 ^ 2 + 640 * Sy q 22 ^ 2 + 640 * Sy q 11 ^ 2 + 512 * Sy q 15 ^ 2 + 256 * Sy q 5 ^ 2 + 768 * Sy q 13 ^ 2) + 5632 ≤ 64 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43
  let q := toPerm g hinj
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
  have hq20 : q 20 = 13 := Fin.ext (by simp [hq, h20])
  have hq43 : q 43 = 1 := Fin.ext (by simp [hq, h43])
  by_cases heq_27_34 : q 27 = 34
  · exact L0.bound q hq11 hq17 hq19 hq20 hq23 heq_27_34 hq29 hq35 hq39 hq41 hq43 hq44 hq47
  ·
    by_cases heq_27_2 : q 27 = 2
    · exact L1.bound q hq11 hq17 hq19 hq20 hq23 heq_27_2 hq29 hq35 hq39 hq41 hq43 hq44 hq47
    · exact L2.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_27_2 heq_27_34

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1.solve
