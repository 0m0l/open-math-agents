import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1: closes g 43 = (0, 1) via 3 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1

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
private def U : Fin 49 → ℤ := f49 (f7 (-7470) (-5934) 0 (-3278) 0 0 (-8600)) (f7 1450 0 0 (-4517) 66976 (-3768) 0) (f7 (-1) (-4040) (-5801) 67808 (-5166) 68640 61152) (f7 0 (-4419) 115776 (-5068) (-1205) 1 50240) (f7 (-7470) 81952 (-7470) 8942 1840 (-1867) 1962) (f7 116928 (-7470) (-1222) 1 78624 (-7470) 118080) (f7 (-7470) 65312 71136 870 (-7470) 129600 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 32533 36534 0 0) (f7 0 28783 18535 15821 18599 29046 0) (f7 36361 18535 10606 9038 10606 18762 36824) (f7 32531 15824 9038 7470 9038 15914 32826) (f7 36403 18667 10606 9038 10606 18894 37013) (f7 0 29078 18830 15954 18894 29142 0) (f7 0 0 37008 32753 37299 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 640 320 0 0) (f7 0 1600 1024 576 256 64 0) (f7 2368 1664 1088 640 320 128 64) (f7 2560 1856 1280 832 512 320 256) (f7 2880 2176 1600 1152 832 640 576) (f7 0 2624 2048 1600 1280 1088 0) (f7 0 0 2624 2176 1856 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-25) (-50) 0 0) (f7 0 0 (-25) (-50) (-75) (-50) 0) (f7 0 (-25) (-50) (-75) (-50) (-25) 50) (f7 25 0 (-25) (-50) (-25) 50 124) (f7 0 (-95) 0 (-4352) (-2292) 75 199) (f7 0 0 (-25) (-762) 75 149 0) (f7 0 0 100 174 199 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-25) (-50) 0 0) (f7 0 0 (-25) (-50) (-75) (-50) 0) (f7 (-50) 25 0 (-25) (-50) (-25) (-520)) (f7 25 0 (-4576) (-50) (-25) (-829) 75) (f7 0 (-25) 0 (-25) 0 75 149) (f7 0 0 25 (-762) 75 149 0) (f7 0 0 100 48 (-870) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 5234 5874 0 0) (f7 0 3314 3442 3826 4466 5362 0) (f7 2290 2162 2290 2674 3314 4210 5362) (f7 1394 1266 1394 1778 2418 3314 4466) (f7 754 626 754 1138 1778 2674 3826) (f7 0 242 370 754 1394 2290 0) (f7 0 0 242 626 1266 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 10095 8751 0 0) (f7 0 12975 10863 9135 7791 6831 0) (f7 14895 12399 10287 8559 7215 6255 5679) (f7 14703 12207 10095 8367 7023 6063 5487) (f7 14895 12399 10287 8559 7215 6255 5679) (f7 0 12975 10863 9135 7791 6831 0) (f7 0 0 11823 10095 8751 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 6400 8704 0 0) (f7 0 2048 3328 5120 7424 10240 0) (f7 512 1280 2560 4352 6656 9472 12800) (f7 256 1024 2304 4096 6400 9216 12544) (f7 512 1280 2560 4352 6656 9472 12800) (f7 0 2048 3328 5120 7424 10240 0) (f7 0 0 4608 6400 8704 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 13530 13530 0 0) (f7 0 13530 8072 6532 13530 11678 0) (f7 13530 8197 2525 (-162) 13530 8486 13530) (f7 13530 6523 13530 (-2978) 0 13530 13530) (f7 13530 8253 13530 13530 13530 13530 13530) (f7 0 13530 13530 13530 13530 13530 0) (f7 0 0 13530 13530 13530 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-5458) (-6999) 0 (-1852) 0) (f7 0 (-3730) 0 0 0 0 0) (f7 0 0 0 (-16508) 0 0 0) (f7 0 (-3673) 0 (-13503) 0 0 0) (f7 0 0 (-4955) 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3403) 349 0 0) (f7 0 (-285) 227 349 163 331 0) (f7 606 227 739 861 512 0 (-5102)) (f7 (-3402) 606 (-645) (-1669) 891 256 (-3696)) (f7 606 94 443 891 379 (-133) (-5292)) (f7 0 (-2541) (-69) 379 (-133) (-645) 0) (f7 0 0 (-5287) (-133) (-5578) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 133 (-1067) 0 0) (f7 0 645 133 (-379) 69 418 0) (f7 (-894) 133 (-379) (-3811) (-443) (-94) (-1356)) (f7 256 (-379) (-3811) (-5603) (-3811) (-606) (-94)) (f7 (-936) 0 (-2019) (-3811) (-2019) (-227) (-1546)) (f7 0 (-331) (-163) (-349) (-227) 285 0) (f7 0 0 (-1541) 163 (-1832) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 138 (-4168) 0 0) (f7 0 15 231 714 167 (-409) 0) (f7 (-3995) 231 0 (-1152) 581 5 133) (f7 (-2885) 222 576 (-2304) (-1152) 133 (-3180)) (f7 (-4037) 99 0 576 448 (-128) (-4647)) (f7 0 (-2152) (-64) 92 (-128) (-2216) 0) (f7 0 0 92 (-484) 92 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 484 (-92) 0 0) (f7 0 704 128 (-92) 64 81 0) (f7 704 128 (-448) (-4327) 0 (-99) (-721)) (f7 443 (-133) (-5) (-6247) (-4327) (-222) 354) (f7 (-133) (-5) (-2407) (-4327) 0 (-231) 345) (f7 0 409 (-167) (-714) (-231) (-15) 0) (f7 0 0 409 (-138) (-1196) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 16504 15544 0 0) (f7 0 16824 14584 12984 12024 11704 0) (f7 16824 13944 11704 10104 9144 8824 9144) (f7 14584 11704 9464 7864 6904 6584 6904) (f7 12984 10104 7864 6264 5304 4984 5304) (f7 0 9144 6904 5304 4344 4024 0) (f7 0 0 6584 4984 4024 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-73) (-4) 0 0) (f7 0 60 764 502 700 (-819) 0) (f7 (-2182) 764 (-235) (-1643) (-4) 537 (-2645)) (f7 0 704 (-1643) (-3051) (-1643) 409 (-1623)) (f7 254 668 (-36) 668 1109 405 (-299)) (f7 0 (-36) 469 411 405 (-915) 0) (f7 0 0 (-2829) (-293) (-3120) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 293 235 0 0) (f7 0 299 (-405) (-411) (-469) 36 0) (f7 299 (-405) (-1109) (-668) 36 (-668) (-254)) (f7 295 (-409) (-6164) 0 0 (-704) 0) (f7 167 (-537) 4 0 (-60) (-764) (-60)) (f7 0 4 (-700) (-502) (-764) (-60) 0) (f7 0 0 4 73 (-60) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-3301) (-3301) (-3301) (-3350) (-3301) (-3301) (-3301)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-985) (-985) (-1220) (-985) (-985) (-985) (-985)
private def a3 : Fin 7 → ℤ := f7 1648 1648 1648 1648 1648 1648 1648
private def a4 : Fin 7 → ℤ := f7 (-662) (-662) (-662) (-662) (-662) (-662) (-662)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 (-174) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 (-137) 0 0 0 (-50)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-50)
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 446 297 149 0 (-149) 2 152
private def a8 : Fin 7 → ℤ := f7 444 295 147 (-2) (-150) 0 150
private def a9 : Fin 7 → ℤ := f7 (-5581) (-5595) (-5581) (-5598) (-5581) (-5632) (-5649)
private def a10 : Fin 7 → ℤ := f7 5269 5252 5235 5218 5201 4132 5201
private def a11 : Fin 7 → ℤ := f7 17 0 17 0 (-25) (-34) (-51)
private def a12 : Fin 7 → ℤ := f7 85 68 51 68 51 34 17
private def a13 : Fin 7 → ℤ := f7 17 0 (-17) (-34) (-51) (-68) (-51)
private def b7 : Fin 7 → ℤ := f7 397 322 76 0 (-76) 108 53
private def b8 : Fin 7 → ℤ := f7 76 0 (-246) (-322) (-397) (-213) (-269)
private def b9 : Fin 7 → ℤ := f7 125 142 159 142 159 176 (-3900)
private def b10 : Fin 7 → ℤ := f7 (-170) (-153) (-136) (-119) (-102) (-85) (-102)
private def b11 : Fin 7 → ℤ := f7 17 0 17 34 51 68 51
private def b12 : Fin 7 → ℤ := f7 (-34) (-17) (-34) (-17) 0 17 34
private def b13 : Fin 7 → ℤ := f7 (-17) (-34) (-17) 0 17 34 17
private def a14 : Fin 7 → ℤ := f7 798 634 189 (-67) 0 (-164) (-98)
private def a15 : Fin 7 → ℤ := f7 987 823 379 123 189 25 92
private def a16 : Fin 7 → ℤ := f7 736 288 99 0 0 192 516
private def a17 : Fin 7 → ℤ := f7 703 263 703 387 195 (-32) (-352)
private def b14 : Fin 7 → ℤ := f7 507 320 0 (-385) (-291) (-197) (-103)
private def b15 : Fin 7 → ℤ := f7 866 (-925) 359 (-26) 68 162 256
private def b16 : Fin 7 → ℤ := f7 867 483 291 129 0 192 640
private def b17 : Fin 7 → ℤ := f7 (-1704) (-64) 0 (-228) (-64) 0 192
private def a18 : Fin 7 → ℤ := f7 4240 4240 4240 4240 4240 4240 4240
private def a19 : Fin 7 → ℤ := f7 (-2800) 0 0 0 0 0 (-3111)
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 (-4240) (-4240) (-4240) (-4240) (-4240) (-4240) (-4240)
private def a22 : Fin 7 → ℤ := f7 76 (-1762) (-57) (-123) (-246) (-1858) (-379)
private def a23 : Fin 7 → ℤ := f7 454 388 322 256 189 123 0
private def a24 : Fin 7 → ℤ := f7 123 0 (-66) (-133) (-199) (-265) (-331)
private def a25 : Fin 7 → ℤ := f7 142 265 199 104 66 0 (-370)
private def b18 : Fin 7 → ℤ := f7 197 130 (-2781) 66 0 (-66) 115
private def b19 : Fin 7 → ℤ := f7 (-117) 64 (-2) (-69) (-66) (-133) (-199)
private def b20 : Fin 7 → ℤ := f7 133 66 0 2 (-64) (-130) 51
private def b21 : Fin 7 → ℤ := f7 (-115) 66 0 (-66) (-64) (-130) (-673)
private def a26 : Fin 7 → ℤ := f7 (-10188) (-115) (-3651) (-1669) 0 319 567
private def a27 : Fin 7 → ℤ := f7 (-2614) (-115) 133 (-5) 0 (-196) (-516)
private def a28 : Fin 7 → ℤ := f7 516 178 (-90) 5 (-133) 115 363
private def b22 : Fin 7 → ℤ := f7 760 486 (-1599) 0 670 563 243
private def b23 : Fin 7 → ℤ := f7 197 90 337 230 273 0 (-320)
private def b24 : Fin 7 → ℤ := f7 593 273 0 (-107) (-64) (-171) 77
private def a29 : Fin 7 → ℤ := f7 (-23) (-128) 0 (-409) 0 (-389) 0
private def a30 : Fin 7 → ℤ := f7 (-5016) (-4888) (-4993) (-4865) (-4993) (-4865) (-4970)
private def a31 : Fin 7 → ℤ := f7 430 4714 4842 4737 4865 4760 4888
private def a32 : Fin 7 → ℤ := f7 (-3159) (-47) (-151) (-23) (-151) (-23) (-128)
private def a33 : Fin 7 → ℤ := f7 128 0 128 23 151 (-96) 175
private def b25 : Fin 7 → ℤ := f7 6566 3746 6449 0 6333 6275 6222
private def b26 : Fin 7 → ℤ := f7 116 58 0 (-52) (-111) (-169) (-227)
private def b27 : Fin 7 → ℤ := f7 (-2022) (-2080) (-2138) (-2196) (-2255) (-2313) (-2365)
private def b28 : Fin 7 → ℤ := f7 (-2132) 285 227 175 116 58 0
private def b29 : Fin 7 → ℤ := f7 2191 2132 2074 2016 1958 1900 1847
private def a34 : Fin 7 → ℤ := f7 (-1051) (-1153) (-1321) (-1218) (-1321) (-1306) (-1203)
private def a35 : Fin 7 → ℤ := f7 65 167 0 (-103) 0 15 (-88)
private def a36 : Fin 7 → ℤ := f7 1306 1203 1036 1138 1027 1051 1153
private def b30 : Fin 7 → ℤ := f7 204 160 45 0 (-77) (-47) (-125)
private def b31 : Fin 7 → ℤ := f7 204 160 45 0 (-77) (-47) (-126)
private def b32 : Fin 7 → ℤ := f7 77 0 (-384) (-160) (-204) (-207) (-251)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a30 (xIdx s) + b26 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b19 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a31 (xIdx s) + b27 (yIdx s)
  | 10 => a27 (xIdx s) + b23 (yIdx s)
  | 12 => a34 (xIdx s) + b30 (yIdx s)
  | 13 => m4 s + a19 (xIdx s) + a22 (xIdx s) + b18 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a29 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a26 (xIdx s) + b22 (yIdx s)
  | 22 => m13 s
  | 24 => a32 (xIdx s) + b28 (yIdx s)
  | 25 => a35 (xIdx s) + b31 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b24 (yIdx s)
  | 33 => m9 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a33 (xIdx s) + b20 (yIdx s) + b29 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a36 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b32 (yIdx s)
  | 45 => m14 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 2 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 6 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ -41 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 32 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 114 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 5295 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 13530 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 80 * ((-6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 3704 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -3300 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 41 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 5 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 64 * s ^ 2), (7, a16, 2, fun s => 32 * s ^ 2), (3, a17, (-8), fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -163 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-4), fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 0, fun _ => 0), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 30 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, (-6), fun _ => 0), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 567 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 41 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 112 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 64 * s ^ 2), (7, b16, 0, fun s => 32 * s ^ 2), (3, b17, 2, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b18, (-8), fun _ => 0), (6, b19, 6, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 45 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 116 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b22, (-4), fun _ => 0), (10, b23, 0, fun _ => 0), (32, b24, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 837 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 8, fun _ => 0), (4, b26, 0, fun _ => 0), (9, b27, 0, fun _ => 0), (24, b28, 0, fun _ => 0), (34, b29, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 6567 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -46 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1000115 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 803409 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 1) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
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
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1803524 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -41 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 114 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : m4 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 5295 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 13530 := by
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
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m12 (q 21) - 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 3704 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_1, Yf_1]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ -3300 := by
    convert chainVal_zero_le_dpList xq sx0 (-3300) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (41 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx1 5 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (64 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ -163 := by
    convert chainVal_zero_le_dpList xq sx2 (-163) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_43, Xf_41, Xf_48, Xf_2, Xf_6, Xf_7, Xf_1, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (30 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx4 3 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_2, Xf_42]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ 567 := by
    convert chainVal_zero_le_dpList xq sx5 567 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_1]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (41 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 112 := by
    convert chainVal_zero_le_dpList yq sy1 112 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (64 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_43, Yf_41, Yf_48, Yf_2, Yf_6, Yf_7, Yf_1, Yf_0]; ring
  have hcy_4 : (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (45 * Sy q 7 ^ 2) ≤ 116 := by
    convert chainVal_zero_le_dpList yq sy4 116 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_2, Yf_42]; ring
  have hcy_5 : (b22 (yq 21) + b23 (yq 10) + b24 (yq 32)) - (80 * Sy q 11 ^ 2) ≤ 837 := by
    convert chainVal_zero_le_dpList yq sy5 837 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq43, Yf_1]; ring
  have hcy_6 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 9) + b28 (yq 24) + b29 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 6567 := by
    convert chainVal_zero_le_dpList yq sy6 6567 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -46 := by
    convert chainVal_zero_le_dpList yq sy7 (-46) dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 21) + b23 (yq 10) + b24 (yq 32)) + (b25 (yq 14) + b26 (yq 4) + b27 (yq 9) + b28 (yq 24) + b29 (yq 34)) + (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b26 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b19 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a31 (xq 9) + b27 (yq 9)) + (a27 (xq 10) + b23 (yq 10)) + 0 + (a34 (xq 12) + b30 (yq 12)) + (m4 (q 13) + a19 (xq 13) + a22 (xq 13) + b18 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b25 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a26 (xq 21) + b22 (yq 21)) + (m13 (q 22)) + 0 + (a32 (xq 24) + b28 (yq 24)) + (a35 (xq 25) + b31 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a28 (xq 32) + b5 (yq 32) + b12 (yq 32) + b24 (yq 32)) + (m9 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a33 (xq 34) + b20 (yq 34) + b29 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a36 (xq 38) + b6 (yq 38) + b13 (yq 38) + b32 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 41 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 64 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 30 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 41 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 64 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 45 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-4711) (-3943) 1 (-2561) 0 0 402) (f7 1 (-1134) 0 (-3213) 33488 1 0) (f7 0 1 (-3351) 33904 (-3231) 34320 30576) (f7 1 (-3271) 57888 (-3495) (-1581) 0 25120) (f7 (-4711) 40976 (-4711) 1 0 (-2159) 0) (f7 58464 (-4711) (-1887) 0 39312 (-4711) 59040) (f7 (-4711) 32656 35568 (-247) (-4711) 64800 (-3031))
private def V : Fin 49 → ℤ := f49 (f7 0 0 19007 17100 18991 0 0) (f7 0 15271 10319 8879 10303 15258 0) (f7 19031 10327 6279 5495 6279 10295 19118) (f7 17127 8879 5495 4711 5495 8871 17113) (f7 19031 10343 6279 5495 6279 10311 0) (f7 0 15287 10335 8871 10319 15263 0) (f7 0 0 19159 17087 19495 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-3063) (-3063) (-3063) 0 0) (f7 0 (-3063) (-3063) (-3063) (-3063) (-3063) 0) (f7 (-3063) (-3063) (-3063) (-3063) (-3063) (-3063) (-3063)) (f7 (-3063) (-3063) (-3063) (-3063) (-3063) (-3063) (-3063)) (f7 (-3063) (-3063) (-3063) (-3063) (-3063) (-3063) 0) (f7 0 (-3063) (-3063) (-3063) (-3063) (-3063) 0) (f7 0 0 (-3063) (-3063) (-3063) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-47) 0 (-47) 0 0) (f7 0 140 0 (-47) (-93) (-47) 0) (f7 138 0 (-1583) (-187) (-140) (-93) 47) (f7 91 (-47) (-187) (-3627) (-187) (-783) 93) (f7 47 0 (-140) (-187) (-140) 0 0) (f7 0 47 0 (-47) 0 140 0) (f7 0 0 140 187 234 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-47) (-93) (-140) 0 0) (f7 0 140 0 (-138) (-184) (-138) 0) (f7 47 0 (-140) (-2551) (-1609) (-184) (-44)) (f7 0 (-47) (-187) (-3718) (-2776) (-874) 3) (f7 (-47) (-289) (-140) (-187) (-140) 0 0) (f7 0 (-47) 0 (-835) 0 140 0) (f7 0 0 140 187 234 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 2368 2560 2880 0 0) (f7 0 1600 1664 1856 2176 2624 0) (f7 1088 1024 1088 1280 1600 2048 2624) (f7 640 576 640 832 1152 1600 2176) (f7 320 256 320 512 832 1280 0) (f7 0 64 128 320 640 1088 0) (f7 0 0 64 256 576 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 192 96 192 0 0) (f7 0 768 480 384 480 768 0) (f7 1728 1248 960 864 960 1248 1728) (f7 2400 1920 1632 1536 1632 1920 2400) (f7 3264 2784 2496 2400 2496 2784 0) (f7 0 3840 3552 3456 3552 3840 0) (f7 0 0 4800 4704 4800 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 2304 3200 4352 0 0) (f7 0 1024 1664 2560 3712 5120 0) (f7 256 640 1280 2176 3328 4736 6400) (f7 128 512 1152 2048 3200 4608 6272) (f7 256 640 1280 2176 3328 4736 0) (f7 0 1024 1664 2560 3712 5120 0) (f7 0 0 2304 3200 4352 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 4667 4176 3881 0 0) (f7 0 4667 4176 197 1279 3291 0) (f7 3457 375 (-2726) (-4112) 3094 2995 3094) (f7 3258 (-280) 3389 (-5432) 2995 2897 2995) (f7 4324 3782 (-1859) 2995 2897 2995 0) (f7 0 2904 3242 0 2995 3094 0) (f7 0 0 3144 3046 3144 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 4056 4923 4407 0 0) (f7 0 5465 1132 4431 4136 4038 0) (f7 5661 4973 (-1979) (-3365) 3841 3743 3841) (f7 5366 4678 4186 3891 3743 3644 3743) (f7 4897 4579 4088 (-2498) (-776) 3743 0) (f7 0 4284 3989 3891 3793 3891 0) (f7 0 0 3891 3793 3891 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-256) (-512) (-256) 0 0) (f7 0 (-744) (-488) (-256) (-472) (-560) 0) (f7 (-240) (-496) (-240) (-848) (-216) (-464) (-2807)) (f7 (-496) (-256) (-848) 768 0 (-256) (-512)) (f7 (-752) (-512) (-256) 8 (-232) (-480) 0) (f7 0 (-589) (-504) (-248) (-488) (-736) 0) (f7 0 0 (-248) (-2072) (-248) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 256 0 0 0) (f7 0 488 240 0 256 341 0) (f7 488 232 (-760) (-1656) (-504) 264 504) (f7 264 8 (-760) 0 (-1656) 8 248) (f7 472 216 (-760) (-1656) (-504) 248 0) (f7 0 312 224 8 240 496 0) (f7 0 0 8 264 (-536) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-2176) (-1629) (-2160) 0 0) (f7 0 (-576) (-288) (-208) (-272) (-1147) 0) (f7 (-2200) (-296) (-328) (-904) 16 (-264) (-2287)) (f7 (-1656) (-182) (-904) (-1480) (-904) (-168) (-456)) (f7 (-2200) (-312) (-288) 0 0 (-280) 0) (f7 0 (-592) (-304) (-200) (-288) (-568) 0) (f7 0 0 (-336) (-1616) (-2664) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 320 488 336 0 0) (f7 0 568 288 200 304 592 0) (f7 568 280 0 0 288 312 209) (f7 456 168 (-1864) (-2824) 0 0 470) (f7 296 264 (-904) 272 0 296 0) (f7 0 552 272 208 288 576 0) (f7 0 0 560 496 (-168) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-856) (-437) (-840) 0 0) (f7 0 40 392 344 408 64 0) (f7 344 392 (-32) (-736) 352 416 64) (f7 (-464) 344 0 352 0 352 0) (f7 (-880) 387 352 0 352 400 0) (f7 0 (-112) 376 352 392 (-88) 0) (f7 0 0 (-1008) 0 (-1344) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-40) 0 (-24) 0 0) (f7 0 (-48) (-712) (-352) (-376) (-35) 0) (f7 (-48) (-720) (-2288) (-3376) (-2288) (-387) (-151)) (f7 0 (-352) 0 352 (-3376) (-344) 8) (f7 (-64) (-416) (-352) (-3376) (-2288) (-392) 0) (f7 0 (-64) (-408) (-344) (-712) (-40) 0) (f7 0 0 (-56) 8 (-528) 0 0)
private def a0 : Fin 7 → ℤ := f7 32 0 32 110 288 512 800
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 (-19) 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 1039 687 0 175 15 (-81) (-113)
private def b1 : Fin 7 → ℤ := f7 0 (-7) 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-119) 0 0
private def b3 : Fin 7 → ℤ := f7 482 (-897) 482 482 (-3502) 482 482
private def b4 : Fin 7 → ℤ := f7 (-993) (-993) (-993) (-993) (-993) (-993) (-993)
private def b5 : Fin 7 → ℤ := f7 512 512 512 512 512 512 512
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-31) (-19) (-10) 0 10 58 70
private def a8 : Fin 7 → ℤ := f7 (-29) (-19) (-175) 0 (-81) 61 (-297)
private def a9 : Fin 7 → ℤ := f7 (-5435) (-3695) (-3687) (-3688) (-3687) (-3687) (-4022)
private def a10 : Fin 7 → ℤ := f7 3685 3675 3687 3677 3684 3680 3681
private def a11 : Fin 7 → ℤ := f7 (-3) (-12) 0 (-9) 0 (-9) 1
private def a12 : Fin 7 → ℤ := f7 (-1) (-1) (-1) 1 0 1 3
private def a13 : Fin 7 → ℤ := f7 (-2) (-1) (-2) 0 (-1) (-1) 2
private def b7 : Fin 7 → ℤ := f7 (-100) (-50) 0 50 100 150 200
private def b8 : Fin 7 → ℤ := f7 (-150) (-100) (-178) 0 50 100 (-138)
private def b9 : Fin 7 → ℤ := f7 (-198) (-1) 0 (-1) 0 1 0
private def b10 : Fin 7 → ℤ := f7 (-301) (-300) (-301) (-504) (-300) (-300) (-300)
private def b11 : Fin 7 → ℤ := f7 0 (-1) (-1) (-1) (-1) (-1) (-1)
private def b12 : Fin 7 → ℤ := f7 0 (-1) 0 1 0 1 1
private def b13 : Fin 7 → ℤ := f7 0 1 0 1 0 1 1
private def a14 : Fin 7 → ℤ := f7 542 11 744 527 (-123) 216 554
private def a15 : Fin 7 → ℤ := f7 (-13) (-1) 190 (-27) (-677) (-338) 0
private def a16 : Fin 7 → ℤ := f7 (-225) (-449) (-636) (-684) (-652) (-492) (-213)
private def a17 : Fin 7 → ℤ := f7 716 748 716 684 700 668 636
private def b14 : Fin 7 → ℤ := f7 (-33) 153 343 193 7 0 244
private def b15 : Fin 7 → ℤ := f7 (-51) (-673) 150 0 (-186) (-193) 51
private def b16 : Fin 7 → ℤ := f7 981 765 605 549 645 717 995
private def b17 : Fin 7 → ℤ := f7 (-882) (-722) (-682) (-770) (-426) (-650) (-1267)
private def a18 : Fin 7 → ℤ := f7 (-1932) (-1940) (-1940) (-1948) (-1956) (-1956) (-2892)
private def a19 : Fin 7 → ℤ := f7 1956 1948 1940 1940 1932 1924 1924
private def a20 : Fin 7 → ℤ := f7 8 8 0 (-8) (-8) (-16) (-24)
private def a21 : Fin 7 → ℤ := f7 (-16) 8 8 0 (-8) (-8) (-16)
private def b18 : Fin 7 → ℤ := f7 (-2477) (-1517) (-1517) (-1517) (-1517) (-1517) (-1517)
private def b19 : Fin 7 → ℤ := f7 133 133 133 0 133 133 133
private def b20 : Fin 7 → ℤ := f7 1385 1385 1385 1385 1385 1385 1385
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-973) 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 (-24) (-1096) (-8) 0 8 16 24
private def b23 : Fin 7 → ℤ := f7 0 8 16 24 32 40 (-946)
private def b24 : Fin 7 → ℤ := f7 (-24) (-16) (-8) 0 8 16 24
private def b25 : Fin 7 → ℤ := f7 (-48) (-24) (-16) (-8) 0 8 0
private def a26 : Fin 7 → ℤ := f7 534 3927 561 1394 (-1272) 160 30
private def a27 : Fin 7 → ℤ := f7 0 30 26 42 73 103 (-57)
private def a28 : Fin 7 → ℤ := f7 27 (-133) (-140) (-73) (-57) (-61) (-30)
private def b26 : Fin 7 → ℤ := f7 3521 4137 3023 2034 1755 1601 1601
private def b27 : Fin 7 → ℤ := f7 (-18) (-12) (-6) 0 6 12 (-148)
private def b28 : Fin 7 → ℤ := f7 0 (-160) (-154) (-148) (-142) (-136) (-130)
private def a29 : Fin 7 → ℤ := f7 2723 2727 2791 2576 2791 2727 2791
private def a30 : Fin 7 → ℤ := f7 (-3503) (-3439) (-3495) (-3431) (-3495) (-3431) (-3495)
private def a31 : Fin 7 → ℤ := f7 (-383) (-319) (-247) 577 581 585 649
private def a32 : Fin 7 → ℤ := f7 (-16) 56 0 64 0 64 8
private def a33 : Fin 7 → ℤ := f7 (-8) (-264) (-8) (-128) 0 (-256) (-32)
private def b29 : Fin 7 → ℤ := f7 0 (-64) 0 (-64) 0 (-64) 0
private def b30 : Fin 7 → ℤ := f7 (-64) 0 (-64) 0 (-64) 0 (-64)
private def b31 : Fin 7 → ℤ := f7 128 64 128 64 128 64 128
private def b32 : Fin 7 → ℤ := f7 (-64) 0 (-64) 0 (-64) 0 (-64)
private def b33 : Fin 7 → ℤ := f7 (-64) (-128) (-64) (-128) (-64) (-128) (-64)
private def a34 : Fin 7 → ℤ := f7 (-49) 24 (-69) 0 (-56) 19 (-36)
private def a35 : Fin 7 → ℤ := f7 165 238 145 214 158 233 177
private def a36 : Fin 7 → ℤ := f7 (-226) (-282) (-250) (-306) (-233) (-287) (-218)
private def b34 : Fin 7 → ℤ := f7 (-3479) (-3439) (-3490) (-3451) (-3490) (-3426) (-3466)
private def b35 : Fin 7 → ℤ := f7 (-15) 24 (-27) 13 (-27) 37 (-2)
private def b36 : Fin 7 → ℤ := f7 27 (-13) 15 (-24) (-43) 0 40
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
  | 21 => a26 (xIdx s) + b26 (yIdx s)
  | 22 => m12 s
  | 24 => a32 (xIdx s) + b32 (yIdx s)
  | 25 => a35 (xIdx s) + b35 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 33 => m9 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a33 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b33 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a36 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b36 (yIdx s)
  | 45 => m13 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 34 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 0 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -3063 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 11 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ -66 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 16 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 24 * ((8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 32 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 24 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 6835 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -248 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 8 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 12 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -12 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 7 * s ^ 2), (7, a16, 2, fun s => 16 * s ^ 2), (3, a17, 0, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 740 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 4, fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 2 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 8, fun _ => 0), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, (-6), fun s => 40 * s ^ 2), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 40 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 16 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 48 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -48 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 8 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -112 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 12 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -345 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 7 * s ^ 2), (7, b16, 0, fun s => 16 * s ^ 2), (3, b17, 10, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 14 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 6, fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, 0, fun _ => 0), (6, b23, 6, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 2 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -8 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b26, (-4), fun s => 40 * s ^ 2), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 40 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1453 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun _ => 0), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (24, b32, 0, fun _ => 0), (34, b33, 0, fun s => 16 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b34, 0, fun _ => 0), (25, b35, 0, fun _ => 0), (38, b36, 0, fun s => 48 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -3426 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 480439 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 433197 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 34) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 1) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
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
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 913636 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -3063 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -66 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : m4 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_34, Xf_42, Yf_34, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 24 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 6835 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -248 := by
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
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (8 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (12 * Sx q 9 ^ 2) ≤ -12 := by
    convert chainVal_zero_le_dpList xq sx1 (-12) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (7 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 740 := by
    convert chainVal_zero_le_dpList xq sx2 740 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_43, Xf_41, Xf_48, Xf_34, Xf_6, Xf_7, Xf_1, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (2 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_34, Xf_42]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) - (40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_1]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -48 := by
    convert chainVal_zero_le_dpList xq sx7 (-48) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (8 * Sy q 6 ^ 2) ≤ -112 := by
    convert chainVal_zero_le_dpList yq sy0 (-112) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (12 * Sy q 9 ^ 2) ≤ -345 := by
    convert chainVal_zero_le_dpList yq sy1 (-345) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_35, Yf_6, Yf_47]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (7 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList yq sy2 14 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_43, Yf_41, Yf_48, Yf_34, Yf_6, Yf_7, Yf_1, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (2 * Sy q 7 ^ 2) ≤ -8 := by
    convert chainVal_zero_le_dpList yq sy4 (-8) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_34, Yf_42]; ring
  have hcy_5 : (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) - (40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ 1453 := by
    convert chainVal_zero_le_dpList yq sy5 1453 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_1]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -3426 := by
    convert chainVal_zero_le_dpList yq sy7 (-3426) dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) + (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a31 (xq 9) + b31 (yq 9)) + (a27 (xq 10) + b27 (yq 10)) + 0 + (a34 (xq 12) + b34 (yq 12)) + (m4 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (a26 (xq 21) + b26 (yq 21)) + (m12 (q 22)) + 0 + (a32 (xq 24) + b32 (yq 24)) + (a35 (xq 25) + b35 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a28 (xq 32) + b5 (yq 32) + b12 (yq 32) + b28 (yq 32)) + (m9 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a33 (xq 34) + b20 (yq 34) + b24 (yq 34) + b33 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a36 (xq 38) + b6 (yq 38) + b13 (yq 38) + b36 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 24 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 6 ^ 2 + 12 * Sx q 9 ^ 2 + 7 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 2 * Sx q 7 ^ 2 + 40 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 12 * Sy q 9 ^ 2 + 7 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 2 * Sy q 7 ^ 2 + 40 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 352 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-53139) (-40851) 59689 0 (-4938) 1 1) (f7 1 1 1 1 535808 1 1) (f7 1 1 (-36041) 542464 (-30795) 549120 489216) (f7 1 (-30151) 926208 (-29597) 14083 3388 1) (f7 (-53139) 655616 (-53139) 1 (-3100) (-12027) 152639) (f7 935424 (-53139) (-7033) 1 628992 (-53139) 944640) (f7 (-53139) 522496 569088 15782 (-53139) 1036800 (-24171))
private def V : Fin 49 → ℤ := f49 (f7 0 0 283771 253482 284135 0 0) (f7 0 223577 142331 119498 141945 224432 0) (f7 285482 142331 78227 65683 78227 142179 286584) (f7 253787 120411 65683 53139 65683 119752 253982) (f7 285119 144014 78227 65683 78227 143817 288030) (f7 0 225449 144203 120172 143817 225063 0) (f7 0 0 289112 254727 292168 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 8704 5120 2560 0 0) (f7 0 12800 8192 4608 2048 512 0) (f7 18944 13312 8704 5120 2560 1024 512) (f7 20480 14848 10240 6656 4096 2560 2048) (f7 23040 17408 12800 9216 6656 5120 4608) (f7 0 20992 16384 12800 10240 8704 0) (f7 0 0 20992 17408 14848 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-1152) 283 (-1152) 0 0) (f7 0 1471 35 (-7913) (-1844) 305 0) (f7 1414 (-1436) (-2871) (-4307) (-2871) (-1131) 3177) (f7 (-22) (-2871) (-38507) (-54817) (-38844) (-8278) 4612) (f7 (-1458) (-1436) (-2871) (-4307) (-2871) 1436 8614) (f7 0 0 (-1436) (-8186) 1436 74 0) (f7 0 0 2871 4307 8614 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 1436 0 22 0 0) (f7 0 4307 2871 22 (-1414) 22 0) (f7 1131 1401 (-35) (-1471) (-2850) (-1414) 2893) (f7 (-305) (-283) (-1471) (-55100) (-38414) 22 4329) (f7 (-283) (-1719) (-283) (-1471) (-35) 4272 8636) (f7 0 (-283) 1152 (-8469) 4272 8579 0) (f7 0 0 5460 6895 11202 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 37888 40960 46080 0 0) (f7 0 25600 26624 29696 34816 41984 0) (f7 17408 16384 17408 20480 25600 32768 41984) (f7 10240 9216 10240 13312 18432 25600 34816) (f7 5120 4096 5120 8192 13312 20480 29696) (f7 0 1024 2048 5120 10240 17408 0) (f7 0 0 1024 4096 9216 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 1405 0 1405 0 0) (f7 0 4216 0 (-1405) 0 (-1405) 0) (f7 12648 5621 1405 0 686 (-719) 686) (f7 16864 9838 5621 3497 (-719) (-35863) (-719)) (f7 14458 16864 11929 4902 (-60503) (-719) 686) (f7 0 25982 (-17626) (-25289) 4902 3497 0) (f7 0 0 23172 16145 11929 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 719 (-686) 719 0 0) (f7 0 3530 (-686) (-2091) (-686) (-2091) 0) (f7 10837 4935 719 (-129170) 0 (-1405) 0) (f7 16178 (-60370) 4935 2811 (-1405) (-2811) (-1405)) (f7 23205 (-37960) (-94127) 4216 0 (-1405) 0) (f7 0 7192 (-33515) (-45066) (-36653) 2811 0) (f7 0 0 22486 15459 11243 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 36864 51200 69632 0 0) (f7 0 16384 26624 40960 59392 81920 0) (f7 4096 10240 20480 34816 53248 75776 102400) (f7 2048 8192 18432 32768 51200 73728 100352) (f7 4096 10240 20480 34816 53248 75776 102400) (f7 0 16384 26624 40960 59392 81920 0) (f7 0 0 36864 51200 69632 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 5656 0 17156 0 0) (f7 0 12157 18715 (-41705) (-25152) 7798 0) (f7 26513 18715 10917 (-109261) 4679 (-31321) 4679) (f7 9761 10917 (-107478) (-130878) 0 1560 3119) (f7 14037 6238 (-84414) (-107815) (-81359) 0 4679) (f7 0 4679 0 (-1560) 0 1560 0) (f7 0 0 1560 0 1560 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 90305 106484 101805 0 0) (f7 0 114282 49103 98686 52545 85495 0) (f7 88907 48339 98686 94007 89328 53328 89328) (f7 103365 36097 90888 (-46229) 87769 86209 87769) (f7 98686 48102 86209 (-23165) 86209 87769 89328) (f7 0 89328 48577 83090 84650 89328 0) (f7 0 0 86209 84650 86209 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-6706) (-30817) (-6320) 0 0) (f7 0 (-2004) (-2610) (-152) (-2224) (-1618) 0) (f7 (-6706) (-2610) (-152) 3944 (-714) (-2458) (-6554)) (f7 (-4248) (-152) 3944 0 0 0 (-2458)) (f7 (-8344) (-4248) (-386) (-4096) 0 (-4096) 0) (f7 0 (-8344) (-4482) (-386) (-4096) (-8192) 0) (f7 0 0 (-386) (-4482) (-386) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-2944) 4482 386 0 0) (f7 0 8192 4096 386 4482 8344 0) (f7 0 4096 (-12440) 4096 (-12440) 4248 8344) (f7 2458 0 (-26776) (-41112) (-26776) 152 4248) (f7 6554 2458 152 (-26776) 152 2610 6706) (f7 0 1618 2224 152 2610 2004 0) (f7 0 0 6320 4248 6706 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4608) (-6958) 0 0) (f7 0 (-5202) (-2736) 0 (-2350) (-6958) 0) (f7 (-37087) (-2736) 1872 (-13128) (-3912) (-2584) (-38189)) (f7 (-27152) 234 4842 18432 0 0 (-4608)) (f7 (-8982) (-4374) 0 0 (-3912) (-4222) (-591)) (f7 0 (-5834) (-4608) (-79) (-4222) (-8830) 0) (f7 0 0 (-9216) (-4687) (-2302) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 2302 4687 9216 0 0) (f7 0 8830 4222 0 4608 5834 0) (f7 591 4222 (-9216) (-30745) (-15385) 4374 8982) (f7 4608 0 (-13824) (-46105) (-30745) (-234) 4374) (f7 7192 2584 (-9216) (-30745) (-15385) 2736 7344) (f7 0 6958 2350 0 2736 5202 0) (f7 0 0 6958 4608 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 6572 940 1614 0 0) (f7 0 1229 6861 5886 7246 1614 0) (f7 (-17251) 6861 5632 11264 (-459) 7012 (-18353)) (f7 0 5632 0 (-22987) 0 5632 0) (f7 (-16888) 6229 597 (-11723) (-258) 5374 (-19799)) (f7 0 597 4989 5327 5374 (-4448) 0) (f7 0 0 (-643) (-305) (-258) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 258 305 643 0 0) (f7 0 258 (-5374) (-5327) (-4989) (-597) 0) (f7 258 (-8352) 258 305 (-597) (-6229) (-597)) (f7 0 (-16384) 0 (-5632) 0 (-5632) 0) (f7 (-1380) (-7012) (-34104) (-51512) (-5632) (-6861) (-1229)) (f7 0 (-1614) (-7246) (-5886) (-6861) (-1229) 0) (f7 0 0 (-1614) (-940) (-6572) 0 0)
private def a0 : Fin 7 → ℤ := f7 94488 94488 94488 94488 94488 94488 94488
private def a1 : Fin 7 → ℤ := f7 (-94488) (-94488) (-94488) (-94488) (-94488) (-94488) (-94488)
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 (-1380) 0 0
private def a3 : Fin 7 → ℤ := f7 0 (-13606) 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-1058) 0 (-2276) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-17951) (-3395) (-3139) (-2883) (-256) 0 256
private def b1 : Fin 7 → ℤ := f7 (-31232) (-1280) (-1024) (-768) (-512) (-256) 0
private def b2 : Fin 7 → ℤ := f7 2560 2816 2535 3328 3584 3840 4096
private def b3 : Fin 7 → ℤ := f7 (-768) (-512) (-256) 0 256 512 768
private def b4 : Fin 7 → ℤ := f7 (-1280) (-1024) (-768) (-512) (-256) 0 256
private def b5 : Fin 7 → ℤ := f7 (-1280) (-1024) (-768) (-512) (-256) 0 256
private def b6 : Fin 7 → ℤ := f7 (-1280) (-1024) (-768) (-512) (-256) 0 256
private def a7 : Fin 7 → ℤ := f7 401 501 0 100 0 100 (-401)
private def a8 : Fin 7 → ℤ := f7 100 201 (-301) (-201) (-301) (-201) (-8041)
private def a9 : Fin 7 → ℤ := f7 201 401 201 0 201 0 (-201)
private def a10 : Fin 7 → ℤ := f7 (-71935) (-72135) (-72336) (-72246) (-72447) (-72647) (-72848)
private def a11 : Fin 7 → ℤ := f7 70821 70108 72246 69797 71845 71935 71734
private def a12 : Fin 7 → ℤ := f7 (-512) (-713) (-913) (-713) (-913) (-1114) (-1024)
private def a13 : Fin 7 → ℤ := f7 713 512 (-2010) 401 (-1647) 0 201
private def b7 : Fin 7 → ℤ := f7 (-681) (-1038) (-1394) (-1750) (-2107) (-1750) (-2107)
private def b8 : Fin 7 → ℤ := f7 356 0 (-356) (-713) (-1782) (-713) (-1069)
private def b9 : Fin 7 → ℤ := f7 (-1132) (-1388) (-1132) (-1388) (-1644) (-1753) (-2009)
private def b10 : Fin 7 → ℤ := f7 1132 1024 768 512 768 512 256
private def b11 : Fin 7 → ℤ := f7 0 (-256) (-512) (-768) (-1024) (-1132) (-1388)
private def b12 : Fin 7 → ℤ := f7 620 364 108 0 (-256) (-512) (-256)
private def b13 : Fin 7 → ℤ := f7 1132 876 620 876 620 364 256
private def a14 : Fin 7 → ℤ := f7 74642 64730 74742 71783 73296 70337 73396
private def a15 : Fin 7 → ℤ := f7 (-1225) (-4183) (-1124) (-4083) (-2571) (-5529) (-2470)
private def a16 : Fin 7 → ℤ := f7 39449 36154 35642 34552 34196 35732 38203
private def a17 : Fin 7 → ℤ := f7 (-39738) (-23866) (-25402) (-26938) (-27739) (-29275) (-31546)
private def a18 : Fin 7 → ℤ := f7 (-4831) (-20900) (-8638) (-13107) (-12734) (-13246) (-14782)
private def b14 : Fin 7 → ℤ := f7 (-1251) (-3505) 7132 5957 4077 0 5195
private def b15 : Fin 7 → ℤ := f7 (-2065) (-3945) (-1651) (-2827) (-4707) (-8783) (-3588)
private def b16 : Fin 7 → ℤ := f7 (-9555) (-11924) (-13460) (-14147) (-13824) (-12778) (-9503)
private def b17 : Fin 7 → ℤ := f7 0 7886 9232 9744 11186 12627 14163
private def b18 : Fin 7 → ℤ := f7 (-1536) 0 512 (-3873) 3395 4741 6277
private def a19 : Fin 7 → ℤ := f7 (-18868) 449 (-261) (-1182) (-2103) (-2812) (-3782)
private def a20 : Fin 7 → ℤ := f7 4443 (-918) 2552 1843 921 0 (-709)
private def a21 : Fin 7 → ℤ := f7 2601 1679 970 0 (-921) (-11878) (-2552)
private def a22 : Fin 7 → ℤ := f7 3522 2552 1631 921 0 (-921) (-1631)
private def a23 : Fin 7 → ℤ := f7 (-3734) (-970) (-1679) (-2601) (-3522) (-4231) (-8837)
private def b19 : Fin 7 → ℤ := f7 (-23232) (-22497) (-22591) (-21856) (-22206) (-21470) (-21565)
private def b20 : Fin 7 → ℤ := f7 1583 (-2253) 2223 0 1859 2514 3250
private def b21 : Fin 7 → ℤ := f7 113875 113780 114515 114421 115156 113806 115796
private def b22 : Fin 7 → ℤ := f7 (-116088) (-116437) (-115702) (-115796) (-115061) (-115156) (-114421)
private def b23 : Fin 7 → ℤ := f7 (-2206) 0 (-95) 641 291 1026 (-1179)
private def a24 : Fin 7 → ℤ := f7 48507 47762 47278 47946 47462 41309 47385
private def a25 : Fin 7 → ℤ := f7 745 0 930 184 (-5088) 369 (-115)
private def a26 : Fin 7 → ℤ := f7 (-3094) (-3708) (-3094) (-3549) (-2934) (-2319) (-19425)
private def a27 : Fin 7 → ℤ := f7 1229 615 0 615 1229 775 1389
private def a28 : Fin 7 → ℤ := f7 (-2459) (-615) 0 (-455) 160 775 (-1070)
private def b24 : Fin 7 → ℤ := f7 (-9063) 0 131 0 131 0 131
private def b25 : Fin 7 → ℤ := f7 0 (-131) 0 (-131) 0 (-131) 0
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 (-367) (-18023)
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 136598 107869 83965 52782 52782 47652 46421
private def a30 : Fin 7 → ℤ := f7 (-30408) (-29080) (-27751) (-28616) (-29185) (-29754) (-32314)
private def a31 : Fin 7 → ℤ := f7 30985 28372 27856 27287 26423 27751 29080
private def b29 : Fin 7 → ℤ := f7 61280 38577 4947 5284 1891 (-332) (-332)
private def b30 : Fin 7 → ℤ := f7 (-996) (-660) 669 718 1055 0 (-2560)
private def b31 : Fin 7 → ℤ := f7 2892 332 (-723) (-386) (-337) 0 1328
private def a32 : Fin 7 → ℤ := f7 (-13104) (-6241) (-97) 0 668 764 1432
private def a33 : Fin 7 → ℤ := f7 (-37693) (-31549) (-31453) (-30785) (-30688) (-30021) (-29924)
private def a34 : Fin 7 → ℤ := f7 (-641) 10965 17110 23973 30117 30214 30881
private def a35 : Fin 7 → ℤ := f7 (-8748) (-1885) (-1788) (-1121) (-3426) (-713) (-260)
private def a36 : Fin 7 → ℤ := f7 1024 1121 1788 1885 2552 751 3317
private def b32 : Fin 7 → ℤ := f7 0 (-687) (-1747) (-2434) (-2764) (-3451) (-3410)
private def b33 : Fin 7 → ℤ := f7 5006 4318 3988 4029 3342 3012 (-22419)
private def b34 : Fin 7 → ℤ := f7 0 (-687) (-1018) (-1705) (-2392) (-3079) (-3410)
private def b35 : Fin 7 → ℤ := f7 0 (-509) (-1196) (-976) (-1663) (-1994) (-2681)
private def b36 : Fin 7 → ℤ := f7 (-331) (-1355) (-1348) (-2036) (-2366) (-3053) (-3012)
private def a37 : Fin 7 → ℤ := f7 (-24350) 894 (-668) 0 (-668) 160 (-508)
private def a38 : Fin 7 → ℤ := f7 (-16594) (-15927) (-17488) (-16821) (-17488) (-16660) (-17840)
private def a39 : Fin 7 → ℤ := f7 16660 15993 15767 15099 15767 15259 15927
private def b37 : Fin 7 → ℤ := f7 (-57947) (-32863) (-33936) (-33292) (-34039) (-32712) (-58142)
private def b38 : Fin 7 → ℤ := f7 855 1499 (-152) 167 (-580) 747 0
private def b39 : Fin 7 → ℤ := f7 428 (-319) 0 (-1651) (-2352) (-1071) (-427)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a33 (xIdx s) + b33 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a19 (xIdx s) + a26 (xIdx s) + b19 (yIdx s) + b26 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a34 (xIdx s) + b34 (yIdx s)
  | 10 => a30 (xIdx s) + b30 (yIdx s)
  | 12 => a37 (xIdx s) + b37 (yIdx s)
  | 13 => m4 s + a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a11 (xIdx s) + a32 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b32 (yIdx s)
  | 15 => m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 21 => a29 (xIdx s) + b29 (yIdx s)
  | 22 => m13 s
  | 24 => a35 (xIdx s) + b35 (yIdx s)
  | 25 => a38 (xIdx s) + b38 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m5 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a31 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b31 (yIdx s)
  | 33 => m10 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a36 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b36 (yIdx s)
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b39 (yIdx s)
  | 45 => m14 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2)) && (!(i.val == 27 && s.val == 34))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 64 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 128 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 358 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ -1399 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 256 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 351 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -1379 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 512 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 389 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 87841 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 1152 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 1408 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 25 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 50 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 102 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 122 * s ^ 2), (7, a16, 2, fun s => 256 * s ^ 2), (3, a17, (-2), fun _ => 0), (27, a18, 0, fun s => 128 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 70341 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 2, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun s => 230 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun s => 32 * s ^ 2), (6, a26, (-4), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 153 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 47785 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, (-6), fun s => 640 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 640 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 45093 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, 0, fun _ => 0), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 256 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 768 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -667 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 25 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 64 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -1494 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 122 * s ^ 2), (7, b16, 0, fun s => 256 * s ^ 2), (3, b17, 4, fun _ => 0), (27, b18, 0, fun s => 128 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 4 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, 0, fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 183 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -19629 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun s => 32 * s ^ 2), (6, b26, 6, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 3 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, (-4), fun s => 640 * s ^ 2), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 640 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 8, fun _ => 0), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 256 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 768 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -32863 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 7990790 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 6462149 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 1) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) (hne_27_34 : q 27 ≠ 34) : obj q ≤ 228768 := by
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
  have hsum_link : 64 * (∑ i : Fin 49, W i * R (q i)) ≤ 14452939 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 64 * W i * R (q i)) = 64 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 128 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 358 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -1399 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 351 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -1379 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 512 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 389 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 87841 := by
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
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (25 * Sx q 9 ^ 2 + 50 * Sx q 3 ^ 2) ≤ 102 := by
    convert chainVal_zero_le_dpList xq sx1 102 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (122 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2) ≤ 70341 := by
    convert chainVal_zero_le_dpList xq sx2 70341 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_43, Xf_41, Xf_48, Xf_6, Xf_7, Xf_1, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (230 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (32 * Sx q 14 ^ 2 + 153 * Sx q 7 ^ 2) ≤ 47785 := by
    convert chainVal_zero_le_dpList xq sx4 47785 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (640 * Sx q 22 ^ 2 + 640 * Sx q 11 ^ 2) ≤ 45093 := by
    convert chainVal_zero_le_dpList xq sx5 45093 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_1]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (256 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (768 * Sx q 13 ^ 2) ≤ -667 := by
    convert chainVal_zero_le_dpList xq sx7 (-667) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (64 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (25 * Sy q 9 ^ 2 + 64 * Sy q 3 ^ 2) ≤ -1494 := by
    convert chainVal_zero_le_dpList yq sy1 (-1494) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (122 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy2 4 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_43, Yf_41, Yf_48, Yf_6, Yf_7, Yf_1, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (183 * Sy q 7 ^ 2) ≤ -19629 := by
    convert chainVal_zero_le_dpList yq sy3 (-19629) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (32 * Sy q 14 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy4 3 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (640 * Sy q 22 ^ 2 + 640 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_1]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (256 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (768 * Sy q 13 ^ 2) ≤ -32863 := by
    convert chainVal_zero_le_dpList yq sy7 (-32863) dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) + (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) + (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a34 (xq 9) + b34 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + 0 + (a37 (xq 12) + b37 (yq 12)) + (m4 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a32 (xq 14) + b3 (yq 14) + b11 (yq 14) + b32 (yq 14)) + (m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (a29 (xq 21) + b29 (yq 21)) + (m13 (q 22)) + 0 + (a35 (xq 24) + b35 (yq 24)) + (a38 (xq 25) + b38 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m5 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a31 (xq 32) + b5 (yq 32) + b12 (yq 32) + b31 (yq 32)) + (m10 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a36 (xq 34) + b22 (yq 34) + b27 (yq 34) + b36 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a39 (xq 38) + b6 (yq 38) + b13 (yq 38) + b39 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (128 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 358 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 351 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 512 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 389 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 25 * Sx q 9 ^ 2 + 50 * Sx q 3 ^ 2 + 122 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2 + 230 * Sx q 7 ^ 2 + 32 * Sx q 14 ^ 2 + 153 * Sx q 7 ^ 2 + 640 * Sx q 22 ^ 2 + 640 * Sx q 11 ^ 2 + 256 * Sx q 5 ^ 2 + 768 * Sx q 13 ^ 2 + 64 * Sy q 3 ^ 2 + 25 * Sy q 9 ^ 2 + 64 * Sy q 3 ^ 2 + 122 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2 + 183 * Sy q 7 ^ 2 + 32 * Sy q 14 ^ 2 + 640 * Sy q 22 ^ 2 + 640 * Sy q 11 ^ 2 + 256 * Sy q 5 ^ 2 + 768 * Sy q 13 ^ 2) + 5632 ≤ 64 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43
  let q := toPerm g hinj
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
  have hq20 : q 20 = 13 := Fin.ext (by simp [hq, h20])
  have hq43 : q 43 = 1 := Fin.ext (by simp [hq, h43])
  by_cases heq_27_2 : q 27 = 2
  · exact L0.bound q hq11 hq17 hq19 hq20 hq23 heq_27_2 hq29 hq35 hq39 hq41 hq43 hq44 hq47
  ·
    by_cases heq_27_34 : q 27 = 34
    · exact L1.bound q hq11 hq17 hq19 hq20 hq23 heq_27_34 hq29 hq35 hq39 hq41 hq43 hq44 hq47
    · exact L2.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_27_2 heq_27_34

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1.solve
