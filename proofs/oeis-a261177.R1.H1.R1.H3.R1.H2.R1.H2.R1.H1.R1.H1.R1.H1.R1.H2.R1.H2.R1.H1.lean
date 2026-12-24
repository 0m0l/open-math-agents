import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: closes g 7 = (1, 1) via 2 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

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
private def U : Fin 49 → ℤ := f49 (f7 667496 716648 0 784102 750428 1 1) (f7 991232 1 1 1871416 2143232 745548 1) (f7 1 1 704231 2169856 741095 2196480 1956864) (f7 0 793107 3704832 746992 870877 1767379 1607680) (f7 667496 2622464 667496 1213406 1 866964 1043100) (f7 3741696 667496 871060 975619 2515968 667496 3778560) (f7 667496 2089984 2276352 921448 667496 4147200 761723)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 116148 239716 0 0) (f7 0 0 (-314086) (-408082) (-316946) 0 0) (f7 254568 (-305894) (-567144) (-617320) (-567144) (-316416) 249013) (f7 127422 (-401738) (-617320) (-667496) (-617320) (-401738) 124933) (f7 263438 (-302458) (-567144) (-617320) (-567144) (-312980) 279557) (f7 0 14488 (-301928) (-394030) (-304788) 11628 0) (f7 0 0 280275 147597 280275 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 167936 147456 0 0) (f7 0 0 159744 131072 (-121331) 98304 0) (f7 79162 167936 131072 102400 (-289950) 69632 65536) (f7 167936 139264 110592 81920 61440 (-151552) 45056) (f7 139264 110592 90112 69632 49152 (-97974) 32768) (f7 0 90112 69632 (-149690) 45056 330 0) (f7 0 0 57344 44279 40960 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 98304 77824 0 0) (f7 0 0 90112 61440 0 28672 0) (f7 135168 98304 61440 32768 0 0 (-4096)) (f7 98304 69632 40960 12288 (-8192) (-20480) (-24576)) (f7 0 0 20480 0 (-339761) (-167606) (-36864)) (f7 0 20480 0 (-218545) (-24576) (-36864) 0) (f7 0 0 (-12288) (-24576) (-28672) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 27791 25653 0 0) (f7 0 0 19240 (-24812) 10689 12827 0) (f7 (-4718) (-16000) 8551 2138 0 2138 4276) (f7 27791 12827 2138 (-4276) (-6413) (-4276) 2138) (f7 25478 10689 0 (-6413) (-8551) (-6413) 0) (f7 0 12651 2138 (-4276) (-6413) 12651 0) (f7 0 0 4100 1962 (-175) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 23691 21553 0 0) (f7 0 0 (-3733) 8726 6589 8726 0) (f7 30104 15140 (-77780) (-146780) (-86715) (-1962) 175) (f7 23691 8726 (-1962) (-218063) (-10513) (-8376) (-1962)) (f7 21378 6589 (-4100) (-151894) (-12651) (-10513) (-4100)) (f7 0 8551 (-1962) (-8376) (-10513) 8551 0) (f7 0 0 0 (-2138) (-4276) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 1162299 1190971 0 0) (f7 0 0 1104955 1125435 1154107 1190971 0) (f7 1059899 1063995 1076283 1096763 1125435 1162299 1207355) (f7 1039419 1043515 1055803 1076283 1104955 1141819 1186875) (f7 1027131 1031227 1043515 1063995 1092667 1129531 1174587) (f7 0 1027131 1039419 1059899 1088571 1125435 0) (f7 0 0 1043515 1063995 1092667 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 976906 976906 0 0) (f7 0 0 976906 976906 976906 976906 0) (f7 976906 976906 976906 976906 976906 976906 976906) (f7 976906 976906 976906 976906 976906 976906 976906) (f7 976906 976906 976906 976906 976906 976906 976906) (f7 0 976906 976906 976906 976906 976906 0) (f7 0 0 976906 976906 976906 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 401408 409600 0 0) (f7 0 0 303104 294912 303104 327680 0) (f7 278528 237568 212992 204800 212992 237568 278528) (f7 204800 163840 139264 131072 139264 163840 204800) (f7 147456 106496 81920 73728 81920 106496 147456) (f7 0 65536 40960 32768 40960 65536 0) (f7 0 0 16384 8192 16384 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 106496 (-44137) 0 0) (f7 0 0 106496 (-257858) 40960 (-61110) 0) (f7 163840 106496 (-388254) (-463341) 16384 8192 16384) (f7 55121 81920 40960 (-539776) (-431921) 0 8192) (f7 98304 (-172654) 32768 (-427136) 0 8192 16384) (f7 0 (-21632) 24576 16384 8192 32768 0) (f7 0 0 32768 24576 32768 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 106496 81920 0 0) (f7 0 0 (-132713) (-163203) (-56125) 32768 0) (f7 163840 106496 (-388254) (-462564) (-343198) 8192 16384) (f7 (-57077) (-252574) 40960 (-539000) (-431921) 0 8192) (f7 98304 (-131694) (-343857) 8192 0 8192 16384) (f7 0 49152 24576 16384 (-130053) 32768 0) (f7 0 0 32768 24576 32768 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-73882) (-114506) 0 0) (f7 0 0 24576 40960 27436 (-40678) 0) (f7 0 16384 32768 57344 43290 26906 39854) (f7 12948 29332 45716 73728 (-3967) 35146 23470) (f7 29332 12948 28801 45185 31662 23470 39854) (f7 0 (-3436) 12417 21576 15278 (-52306) 0) (f7 0 0 (-3967) 5192 (-155066) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-5192) 3967 0 0) (f7 0 0 (-15278) (-28801) (-12417) 3436 0) (f7 (-39854) (-23470) (-40960) (-142124) (-84780) (-12948) (-29332)) (f7 (-23470) (-35146) (-142124) (-199468) (-142124) (-29332) (-12948)) (f7 (-39854) (-26906) (-43290) (-57344) (-40960) (-16384) 0) (f7 0 (-21292) (-27436) (-40960) (-24576) (-18432) 0) (f7 0 0 (-72039) (-46881) (-72039) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-73882) 0 0 0) (f7 0 0 8192 15148 11052 (-44774) 0) (f7 (-125262) 0 18432 0 129 10522 (-119707)) (f7 (-8551) 9881 (-36735) 18432 (-36735) 8804 (-82667)) (f7 (-134133) (-3436) 129 (-36735) 129 7086 (-11346)) (f7 0 (-21868) (-3967) 1096 (-1106) (-56402) 0) (f7 0 0 (-150970) (-17336) (-150970) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 17336 5384 0 0) (f7 0 0 1106 (-1096) 3967 21868 0) (f7 11346 (-7086) (-129) (-142124) (-129) 3436 0) (f7 9628 (-8804) (-142124) 0 0 (-9881) 8551) (f7 7910 (-10522) (-80684) 0 (-18432) 0 18432) (f7 0 7380 (-11052) (-15148) (-8192) 10240 0) (f7 0 0 0 3284 10240 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 1126573 1126573 0 0) (f7 0 0 1126573 1126573 1126573 1126573 0) (f7 1126573 1126573 1126573 1126573 1126573 1126573 1126573) (f7 1126573 1126573 1126573 1126573 1126573 1126573 1126573) (f7 1126573 1126573 1126573 1126573 1126573 1126573 1126573) (f7 0 1126573 1126573 1126573 1126573 1126573 0) (f7 0 0 1126573 1126573 1126573 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 (-52167) (-80502) 0 0) (f7 0 0 (-2860) (-4096) 0 (-22528) 0) (f7 (-95354) (-11052) 0 0 22528 0 (-89799)) (f7 (-32968) (-10440) 0 (-125611) 22528 (-10440) (-60951)) (f7 (-27620) (-14488) 8040 (-80555) 0 463 (-22065)) (f7 0 (-37016) (-14488) (-18148) 0 (-42879) 0) (f7 0 0 (-37016) (-40676) (-121062) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 40676 37016 0 0) (f7 0 0 0 (-34133) 14488 37016 0) (f7 22065 (-463) 0 0 (-8040) (-5992) 27620) (f7 32968 0 (-22528) 0 0 10440 32968) (f7 22528 0 (-114688) 0 0 11052 0) (f7 0 22528 0 0 2860 25388 0) (f7 0 0 (-3643) 9227 (-3643) 0 0)
private def a0 : Fin 7 → ℤ := f7 1748038 1748038 1747963 1748038 1748038 1743297 1743297
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 876097 876097 876097 876097 876097 876097 876097
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-876097) (-876097) (-886573) (-876097) (-876097) (-876097) (-876097)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-700145) (-718577) (-732913) (-747885) (-749297) (-751345) (-749297)
private def b1 : Fin 7 → ℤ := f7 751345 751345 751345 751345 751345 751345 751345
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 (-6933) 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 14133 11453 8042 5361 2681 0 (-2681)
private def a8 : Fin 7 → ℤ := f7 16914 14234 10822 8142 5461 2781 100
private def a9 : Fin 7 → ℤ := f7 (-7509) (-7409) (-12870) (-14918) (-14818) (-17288) (-19758)
private def a10 : Fin 7 → ℤ := f7 0 (-5461) (-7509) (-7409) (-9879) (-12349) (-14818)
private def a11 : Fin 7 → ℤ := f7 23553 21083 18192 16144 13674 11626 11726
private def a12 : Fin 7 → ℤ := f7 7509 2048 0 100 (-2370) (-4418) (-7309)
private def a13 : Fin 7 → ℤ := f7 (-422) (-3313) (-5783) (-7831) (-9879) (-9779) (-15240)
private def b7 : Fin 7 → ℤ := f7 2651 6075 (-5511) 0 3424 8935 14447
private def b8 : Fin 7 → ℤ := f7 (-11213) (-7789) (-19376) (-13864) (-10440) (-4929) 582
private def b9 : Fin 7 → ℤ := f7 (-117352) (-2912) (-3495) (-4077) (-3495) (-2912) (-3495)
private def b10 : Fin 7 → ℤ := f7 (-582) (-1712) (-1129) (-1165) 582 0 (-1129)
private def b11 : Fin 7 → ℤ := f7 0 582 0 582 1165 582 0
private def b12 : Fin 7 → ℤ := f7 0 (-582) 0 582 0 (-582) 0
private def b13 : Fin 7 → ℤ := f7 582 1165 582 0 582 1165 582
private def a14 : Fin 7 → ℤ := f7 1130836 1128788 1126740 1125352 1123304 1121256 1119868
private def a15 : Fin 7 → ℤ := f7 8921 (-87006) 4825 3436 1388 (-660) (-2048)
private def a16 : Fin 7 → ℤ := f7 3436 2048 0 (-2048) (-3436) (-5484) (-72563)
private def b14 : Fin 7 → ℤ := f7 (-139510) (-16384) (-5455) 0 10929 21858 32787
private def b15 : Fin 7 → ℤ := f7 (-49171) (-38242) (-27313) (-22634) (-10929) 0 10929
private def b16 : Fin 7 → ℤ := f7 (-15524) 18432 24576 34816 27436 56674 62818
private def a17 : Fin 7 → ℤ := f7 (-22044) (-24994) (-22044) (-22044) (-22044) (-22044) (-22044)
private def a18 : Fin 7 → ℤ := f7 22044 (-38501) 22044 22044 0 (-33127) 22044
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 889861 889861 889861 889861 889861 889861 889861
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 93550 58580 35897 23785 27396 41578 68047
private def a22 : Fin 7 → ℤ := f7 0 (-4250) (-8501) (-12751) (-17002) (-21252) (-25503)
private def a23 : Fin 7 → ℤ := f7 0 (-4250) (-8501) (-12751) (-17002) (-21252) (-25503)
private def a24 : Fin 7 → ℤ := f7 17002 21252 17002 12751 8501 4250 (-8501)
private def b21 : Fin 7 → ℤ := f7 299181 221184 216840 17079 29703 92550 78060
private def b22 : Fin 7 → ℤ := f7 (-143832) (-80592) (-78718) (-79799) (-75857) (-71916) (-141343)
private def b23 : Fin 7 → ℤ := f7 (-793) (-1875) 0 3942 4927 6802 8676
private def b24 : Fin 7 → ℤ := f7 (-11825) 0 1875 793 4735 8676 4735
private def a25 : Fin 7 → ℤ := f7 (-4369) (-52711) 0 (-9046) 70597 144293 229875
private def a26 : Fin 7 → ℤ := f7 (-933) 9307 3436 6578 0 (-4745) (-90692)
private def a27 : Fin 7 → ℤ := f7 4745 0 (-6578) (-3436) (-9307) 933 (-9837)
private def b25 : Fin 7 → ℤ := f7 (-19221) (-139719) (-78816) (-12624) 0 15674 21352
private def b26 : Fin 7 → ℤ := f7 (-1121952) (-1111712) (-1109062) (-1108096) (-1097856) (-1102755) (-1112995)
private def b27 : Fin 7 → ℤ := f7 991050 980810 975911 986151 987069 989766 1000006
private def a28 : Fin 7 → ℤ := f7 10309 8591 6873 5154 3436 (-64494) 0
private def a29 : Fin 7 → ℤ := f7 (-87312) 1718 0 (-1718) (-3436) (-5154) (-6873)
private def a30 : Fin 7 → ℤ := f7 8591 (-130389) 5154 3436 1718 0 (-1718)
private def a31 : Fin 7 → ℤ := f7 6873 5154 3436 1718 0 (-1718) (-3436)
private def a32 : Fin 7 → ℤ := f7 3380 (-716) 0 (-1718) (-3436) (-5154) (-6873)
private def b28 : Fin 7 → ℤ := f7 1138362 1134266 1135454 1131358 1134289 1130193 1126097
private def b29 : Fin 7 → ℤ := f7 (-92772) 5261 1165 4096 0 1188 (-2908)
private def b30 : Fin 7 → ℤ := f7 (-12288) (-16384) (-20480) (-19292) (-23388) (-22200) (-24553)
private def b31 : Fin 7 → ℤ := f7 4073 5261 1165 4096 0 1188 (-2908)
private def b32 : Fin 7 → ℤ := f7 15173 11077 12265 8169 9357 5261 8192
private def a33 : Fin 7 → ℤ := f7 15031 13330 5313 3612 1910 1701 0
private def a34 : Fin 7 → ℤ := f7 15031 13330 5313 3612 1910 1701 0
private def a35 : Fin 7 → ℤ := f7 (-3612) (-11779) (-21351) (-15031) (-16733) (-16941) (-18643)
private def b33 : Fin 7 → ℤ := f7 (-2488) 739 (-5862) (-2635) (-6234) 3599 0
private def b34 : Fin 7 → ℤ := f7 2635 5862 (-739) 2488 (-1111) 8722 5123
private def b35 : Fin 7 → ℤ := f7 (-2488) (-6088) (-5862) (-9461) (-6234) (-3228) 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a29 (xIdx s) + b29 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m4 s + a30 (xIdx s) + b30 (yIdx s)
  | 10 => a26 (xIdx s) + b26 (yIdx s)
  | 12 => a33 (xIdx s) + b33 (yIdx s)
  | 13 => m5 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 15 => m0 s + m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 21 => m13 s + a25 (xIdx s) + b25 (yIdx s)
  | 22 => m14 s
  | 24 => a31 (xIdx s) + b31 (yIdx s)
  | 25 => a34 (xIdx s) + b34 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m1 s + m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a27 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b27 (yIdx s)
  | 33 => m10 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a32 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b32 (yIdx s)
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a35 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 8 && s.val != 43 && s.val != 35 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 256 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 1024 * ((-10 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 534 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 35 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 1024 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 1023035 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 0 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 976906 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 2048 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 2048 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 32768 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 4096 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 4608 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 0 * ((4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 1126573 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 5632 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1748038 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-6), fun _ => 0), (26, a8, 0, fun s => 695 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 512 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, 0, fun s => 512 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1121257 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-6), fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 0, fun s => 1536 * s ^ 2), (6, a22, (-6), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun s => 1062 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a25, 4, fun s => 2560 * s ^ 2), (10, a26, 0, fun _ => 0), (32, a27, 0, fun s => 2560 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -10240 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a28, (-8), fun _ => 0), (4, a29, 0, fun _ => 0), (9, a30, 0, fun _ => 0), (24, a31, 0, fun _ => 0), (34, a32, 0, fun s => 1024 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a33, 0, fun _ => 0), (25, a34, 0, fun _ => 0), (38, a35, 0, fun s => 3072 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 512 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-6), fun _ => 0), (26, b8, 0, fun s => 1001 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 145 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 5 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 8, fun s => 512 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 21858 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, (-4), fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 889861 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-8), fun s => 1536 * s ^ 2), (6, b22, 4, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 985 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 6, fun s => 361 * s ^ 2), (10, b26, 0, fun _ => 0), (32, b27, 0, fun s => 2560 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -141088 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b28, 0, fun _ => 0), (4, b29, 0, fun _ => 0), (9, b30, 0, fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 1024 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1135454 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 3072 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 57760023 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -7097378 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 8) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 256 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 256 * (∑ i : Fin 49, W i * R (q i)) ≤ 50662645 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 256 * W i * R (q i)) = 256 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 1024 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_8, Xf_48, Xf_1, Xf_0, Yf_8, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 534 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 35 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_7, Yf_35, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m4 (q 9) - 1024 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 1023035 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : m5 (q 13) - 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 976906 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m6 (q 14) - 2048 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 2048 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 32768 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m13 (q 21) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 1126573 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_41, Yf_41]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 1748038 := by
    convert chainVal_zero_le_dpList xq sx0 1748038 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (695 * Sx q 9 ^ 2 + 512 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (512 * Sx q 4 ^ 2) ≤ 1121257 := by
    convert chainVal_zero_le_dpList xq sx2 1121257 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_8, Xf_43, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (1536 * Sx q 14 ^ 2 + 1062 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx4 3 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a25 (xq 21) + a26 (xq 10) + a27 (xq 32)) - (2560 * Sx q 22 ^ 2 + 2560 * Sx q 11 ^ 2) ≤ -10240 := by
    convert chainVal_zero_le_dpList xq sx5 (-10240) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_41]; ring
  have hcx_6 : (a28 (xq 14) + a29 (xq 4) + a30 (xq 9) + a31 (xq 24) + a32 (xq 34)) - (1024 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) - (3072 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (512 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1001 * Sy q 9 ^ 2 + 145 * Sy q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy1 5 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (512 * Sy q 4 ^ 2) ≤ 21858 := by
    convert chainVal_zero_le_dpList yq sy2 21858 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_8, Yf_43, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 889861 := by
    convert chainVal_zero_le_dpList yq sy3 889861 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (1536 * Sy q 14 ^ 2 + 985 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) - (361 * Sy q 22 ^ 2 + 2560 * Sy q 11 ^ 2) ≤ -141088 := by
    convert chainVal_zero_le_dpList yq sy5 (-141088) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_41]; ring
  have hcy_6 : (b28 (yq 14) + b29 (yq 4) + b30 (yq 9) + b31 (yq 24) + b32 (yq 34)) - (1024 * Sy q 5 ^ 2) ≤ 1135454 := by
    convert chainVal_zero_le_dpList yq sy6 1135454 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (3072 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9)) + (m5 (q 13)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 21) + a26 (xq 10) + a27 (xq 32)) + (a28 (xq 14) + a29 (xq 4) + a30 (xq 9) + a31 (xq 24) + a32 (xq 34)) + (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) + (b28 (yq 14) + b29 (yq 4) + b30 (yq 9) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a29 (xq 4) + b29 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m4 (q 9) + a30 (xq 9) + b30 (yq 9)) + (a26 (xq 10) + b26 (yq 10)) + 0 + (a33 (xq 12) + b33 (yq 12)) + (m5 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a28 (xq 14) + b3 (yq 14) + b11 (yq 14) + b28 (yq 14)) + (m0 (q 15) + m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (m13 (q 21) + a25 (xq 21) + b25 (yq 21)) + (m14 (q 22)) + 0 + (a31 (xq 24) + b31 (yq 24)) + (a34 (xq 25) + b34 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a27 (xq 32) + b5 (yq 32) + b12 (yq 32) + b27 (yq 32)) + (m10 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a32 (xq 34) + b19 (yq 34) + b23 (yq 34) + b32 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a35 (xq 38) + b6 (yq 38) + b13 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (1024 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 534 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 1024 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 2048 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 2048 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 695 * Sx q 9 ^ 2 + 512 * Sx q 3 ^ 2 + 512 * Sx q 4 ^ 2 + 1536 * Sx q 14 ^ 2 + 1062 * Sx q 7 ^ 2 + 2560 * Sx q 22 ^ 2 + 2560 * Sx q 11 ^ 2 + 1024 * Sx q 5 ^ 2 + 3072 * Sx q 13 ^ 2 + 512 * Sy q 6 ^ 2 + 1001 * Sy q 9 ^ 2 + 145 * Sy q 3 ^ 2 + 512 * Sy q 4 ^ 2 + 1536 * Sy q 14 ^ 2 + 985 * Sy q 7 ^ 2 + 361 * Sy q 22 ^ 2 + 2560 * Sy q 11 ^ 2 + 1024 * Sy q 5 ^ 2 + 3072 * Sy q 13 ^ 2) + 22528 ≤ 256 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-1814) (-1430) 0 0 (-1164) 1 0) (f7 7744 1 0 0 16744 (-767) 1) (f7 0 1 (-1438) 16952 (-1178) 17160 15288) (f7 0 (-1109) 28944 (-938) (-47) 1 1) (f7 (-1814) 20488 (-1814) 828 1 (-325) 4127) (f7 29232 (-1814) (-266) 1 19656 (-1814) 29520) (f7 (-1814) 16328 17784 466 (-1814) 32400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 8878 7949 8968 0 0) (f7 0 0 4534 3844 4551 7051 0) (f7 9069 4626 2598 2206 2598 4578 8985) (f7 8004 3869 2206 1814 2206 3898 8017) (f7 9080 4626 2598 2206 2598 4578 9189) (f7 0 7125 4653 3922 4670 7142 0) (f7 0 0 9198 8188 9201 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 802 722 674 0 0) (f7 0 0 818 738 690 674 0) (f7 1122 978 866 786 738 722 738) (f7 1202 1058 946 866 818 802 818) (f7 1314 1170 1058 978 930 914 930) (f7 0 1314 1202 1122 1074 1058 0) (f7 0 0 1378 1298 1250 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 1320 1096 936 0 0) (f7 0 0 (-1404) (-1628) (-1046) (-89) 0) (f7 1448 1096 808 (-3301) (-2404) 328 284) (f7 1183 936 (-3254) (-3900) 264 (-1363) 136) (f7 959 (-949) (-2321) 328 168 (-967) 40) (f7 0 83 (-845) 296 136 0 0) (f7 0 0 319 166 191 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-437) (-422) 737 0 0) (f7 0 0 833 609 449 (-294) 0) (f7 (-489) (-1606) (-2978) (-3499) 225 (-1125) 85) (f7 984 737 449 225 (-3327) (-31) (-63)) (f7 760 (-1147) (-2519) (-3290) (-2643) (-1166) (-159)) (f7 0 376 216 97 (-1192) (-331) 0) (f7 0 0 120 (-33) (-8) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 106 514 408 0 0) (f7 0 0 426 320 230 195 0) (f7 (-36) (-42) (-687) 142 (-638) 88 124) (f7 560 320 (-1167) (-1673) 0 36 88) (f7 (-16) 276 107 (-1161) (-36) 0 53) (f7 0 169 63 27 0 116 0) (f7 0 0 (-121) (-8) (-26) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 675 568 462 0 0) (f7 0 0 426 320 284 249 0) (f7 427 426 249 (-1061) (-507) 142 124) (f7 489 311 142 36 0 36 88) (f7 382 205 (-656) (-1161) (-36) 0 (-18)) (f7 0 169 63 27 0 116 0) (f7 0 0 27 (-8) 27 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 1806 1966 2190 0 0) (f7 0 0 1518 1678 1902 2190 0) (f7 1166 1198 1294 1454 1678 1966 2318) (f7 1006 1038 1134 1294 1518 1806 2158) (f7 910 942 1038 1198 1422 1710 2062) (f7 0 910 1006 1166 1390 1678 0) (f7 0 0 1038 1198 1422 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 114 66 114 0 0) (f7 0 0 66 18 66 18 0) (f7 24 (-874) (-2041) (-2626) 0 (-891) 0) (f7 74 402 (-2665) (-3250) (-48) (-1227) (-48)) (f7 882 (-670) 384 144 0 (-48) 0) (f7 0 178 528 (-791) 144 96 0) (f7 0 0 768 528 384 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 66 18 66 0 0) (f7 0 0 18 (-30) 0 (-48) 0) (f7 450 (-732) (-3293) (-4258) (-48) (-1823) (-48)) (f7 594 (-1198) 192 48 (-96) (-2367) (-96)) (f7 498 576 (-3233) (-4198) (-48) (-96) (-48)) (f7 0 816 480 240 96 48 0) (f7 0 0 574 480 336 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 3200 3136 3200 0 0) (f7 0 0 2368 2304 2368 2560 0) (f7 2176 1856 1664 1600 1664 1856 2176) (f7 1600 1280 1088 1024 1088 1280 1600) (f7 1152 832 640 576 640 832 1152) (f7 0 512 320 256 320 512 0) (f7 0 0 128 64 128 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 1061 749 562 0 0) (f7 0 0 749 437 250 187 0) (f7 1061 (-1754) (-3025) 250 62 (-1254) 62) (f7 749 (-2016) 250 62 0 (-62) 0) (f7 562 250 62 0 (-62) 0 62) (f7 0 187 0 (-1635) (-1121) (-62) 0) (f7 0 0 62 0 62 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 2654 2342 2155 0 0) (f7 0 0 2342 (-413) 1843 1780 0) (f7 2654 2342 2155 1843 (-1172) 1593 1656) (f7 1067 2030 1843 (-2668) 1593 0 1593) (f7 2155 1843 1656 1593 1656 1593 1656) (f7 0 1780 326 1531 1593 1656 0) (f7 0 0 1656 1593 1656 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-959) (-678) 0 0 0) (f7 0 0 145 237 128 0 0) (f7 (-75) 53 137 365 229 101 (-1066)) (f7 (-733) 181 (-119) (-375) 265 183 (-746)) (f7 181 53 154 265 137 101 (-1270)) (f7 0 (-502) 26 137 9 137 0) (f7 0 0 (-1279) 9 (-1283) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 119 (-9) 102 0 0) (f7 0 0 (-9) (-137) (-26) (-6) 0) (f7 27 (-101) (-137) (-1041) (-593) (-53) (-181)) (f7 (-55) (-183) (-1041) (-1489) (-1041) (-213) (-53)) (f7 (-355) (-101) (-593) (-1041) (-237) (-53) 75) (f7 0 0 (-128) (-237) (-145) (-97) 0) (f7 0 0 0 (-109) (-17) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-900) 0 0 0 0) (f7 0 0 44 144 27 (-117) 0) (f7 47 (-48) 96 (-348) 144 0 0) (f7 (-706) 47 (-348) (-636) (-348) 0 (-144)) (f7 (-192) (-48) 69 (-348) (-60) 0 0) (f7 0 (-191) (-75) (-21) (-92) 52 0) (f7 0 0 (-1220) (-165) (-108) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 108 165 219 0 0) (f7 0 0 92 (-90) 75 191 0) (f7 0 0 60 0 (-69) 48 192) (f7 144 0 (-1068) 0 0 (-47) 97) (f7 0 0 (-588) 0 (-96) 48 (-47)) (f7 0 117 (-27) (-144) (-44) 100 0) (f7 0 0 0 0 (-215) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-329) 127 303 0 0) (f7 0 0 295 303 279 11 0) (f7 (-519) 204 0 (-352) 0 279 103) (f7 59 235 557 1085 716 188 (-211)) (f7 29 205 381 (-352) 496 351 175) (f7 0 29 205 164 160 (-80) 0) (f7 0 0 (-648) (-382) (-652) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 16 12 (-29) 0 0) (f7 0 0 (-320) (-381) (-205) (-29) 0) (f7 (-175) (-412) (-733) (-1735) (-733) (-205) (-29)) (f7 (-12) (-540) (-1735) (-540) (-909) (-381) (-59)) (f7 (-103) (-364) (-1191) (-1735) (-1191) (-205) (-28)) (f7 0 (-103) (-279) (-644) (-295) (-119) 0) (f7 0 0 (-303) (-127) (-119) 0 0)
private def a0 : Fin 7 → ℤ := f7 15 0 (-15) (-139) (-46) (-62) (-77)
private def a1 : Fin 7 → ℤ := f7 31 15 0 (-15) (-31) (-46) (-62)
private def a2 : Fin 7 → ℤ := f7 93 77 62 46 31 15 0
private def a3 : Fin 7 → ℤ := f7 93 77 62 46 31 15 0
private def a4 : Fin 7 → ℤ := f7 (-248) (-263) (-279) (-294) (-309) (-325) (-340)
private def a5 : Fin 7 → ℤ := f7 356 340 325 309 294 279 263
private def a6 : Fin 7 → ℤ := f7 15 (-31) (-46) (-31) (-46) (-62) (-108)
private def b0 : Fin 7 → ℤ := f7 (-13) (-6) 0 6 13 19 26
private def b1 : Fin 7 → ℤ := f7 (-6) 0 6 13 19 26 32
private def b2 : Fin 7 → ℤ := f7 (-204) (-197) (-191) (-185) (-245) (-172) (-165)
private def b3 : Fin 7 → ℤ := f7 (-13) (-6) 0 6 13 (-541) 26
private def b4 : Fin 7 → ℤ := f7 (-205) 133 140 146 86 159 165
private def b5 : Fin 7 → ℤ := f7 (-32) (-26) (-19) (-13) (-6) 0 6
private def b6 : Fin 7 → ℤ := f7 (-6) 0 2 9 19 26 32
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 0 0 (-131) 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 712 712 712 712 712 712 712
private def a12 : Fin 7 → ℤ := f7 (-712) (-712) (-712) (-712) (-712) (-712) (-712)
private def a13 : Fin 7 → ℤ := f7 0 (-18) 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 (-12) (-9) (-6) (-3) 0 3 6
private def b8 : Fin 7 → ℤ := f7 (-2) 1 4 7 10 12 15
private def b9 : Fin 7 → ℤ := f7 (-2150) (-1261) (-1271) (-1280) (-1290) (-1316) (-1376)
private def b10 : Fin 7 → ℤ := f7 29 19 10 19 10 0 (-10)
private def b11 : Fin 7 → ℤ := f7 1213 1204 1213 1204 1213 1204 1194
private def b12 : Fin 7 → ℤ := f7 67 58 67 58 48 38 29
private def b13 : Fin 7 → ℤ := f7 0 (-10) (-19) (-29) (-38) (-48) (-38)
private def a14 : Fin 7 → ℤ := f7 2108 2130 2149 2168 2189 2201 2230
private def a15 : Fin 7 → ℤ := f7 (-79) (-50) (-39) (-20) 2 20 42
private def a16 : Fin 7 → ℤ := f7 (-52) (-36) (-16) 0 (-16) 36 57
private def a17 : Fin 7 → ℤ := f7 16 32 52 68 89 109 125
private def b14 : Fin 7 → ℤ := f7 (-388) (-316) (-209) (-143) (-85) 0 120
private def b15 : Fin 7 → ℤ := f7 (-422) (-350) (-243) (-177) (-118) (-34) 86
private def b16 : Fin 7 → ℤ := f7 (-810) (-730) (-618) (-704) (-494) (-414) (-302)
private def b17 : Fin 7 → ℤ := f7 682 730 806 886 998 1078 1173
private def a18 : Fin 7 → ℤ := f7 (-387) 173 125 77 48 0 (-156)
private def a19 : Fin 7 → ℤ := f7 1711 1443 1633 1585 1429 1381 1225
private def a20 : Fin 7 → ℤ := f7 2626 2046 2506 2458 2410 2170 2014
private def a21 : Fin 7 → ℤ := f7 (-3078) (-3180) (-3199) (-3247) (-3295) (-3343) (-3372)
private def a22 : Fin 7 → ℤ := f7 (-1038) (-894) (-942) (-936) (-965) (-1013) (-1157)
private def b18 : Fin 7 → ℤ := f7 (-1056) (-1034) (-1013) (-1010) (-1007) (-986) (-965)
private def b19 : Fin 7 → ℤ := f7 (-86) (-66) (-62) (-149) (-153) 0 22
private def b20 : Fin 7 → ℤ := f7 (-199) (-178) (-157) (-137) (-115) (-111) (-108)
private def b21 : Fin 7 → ℤ := f7 (-3) 0 3 24 45 66 87
private def b22 : Fin 7 → ℤ := f7 (-125) (-21) 0 3 6 27 (-35)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 (-107) 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 (-724) 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a28 : Fin 7 → ℤ := f7 1627 1479 1629 1631 1629 2469 3260
private def a29 : Fin 7 → ℤ := f7 (-1061) (-991) (-1059) (-989) (-1059) (-1110) (-1348)
private def a30 : Fin 7 → ℤ := f7 1110 1019 989 1059 991 1061 964
private def b28 : Fin 7 → ℤ := f7 (-58) (-935) 135 0 725 1183 1779
private def b29 : Fin 7 → ℤ := f7 (-87) (-7) 17 36 0 41 (-17)
private def b30 : Fin 7 → ℤ := f7 17 (-41) 0 (-36) (-17) 7 87
private def a31 : Fin 7 → ℤ := f7 38 26 26 26 13 13 13
private def a32 : Fin 7 → ℤ := f7 (-692) 13 0 0 0 (-13) (-931)
private def a33 : Fin 7 → ℤ := f7 (-38) (-38) (-51) (-51) (-51) (-64) (-77)
private def a34 : Fin 7 → ℤ := f7 13 13 0 0 0 (-13) (-13)
private def a35 : Fin 7 → ℤ := f7 51 19 38 38 26 26 26
private def b31 : Fin 7 → ℤ := f7 58 (-550) 17 (-10) 0 (-32) (-220)
private def b32 : Fin 7 → ℤ := f7 58 15 17 27 0 (-14) (-733)
private def b33 : Fin 7 → ℤ := f7 61 29 (-159) (-191) (-205) (-756) (-1124)
private def b34 : Fin 7 → ℤ := f7 (-193) (-182) (-209) (-199) (-226) (-240) (-959)
private def b35 : Fin 7 → ℤ := f7 226 194 179 153 138 111 122
private def a36 : Fin 7 → ℤ := f7 94 74 20 0 (-20) (-4) (-23)
private def a37 : Fin 7 → ℤ := f7 (-4) (-23) (-78) (-98) (-117) (-101) (-121)
private def a38 : Fin 7 → ℤ := f7 98 78 (-13) 4 (-16) 0 (-20)
private def b36 : Fin 7 → ℤ := f7 (-1116) (-381) (-441) (-431) (-450) (-385) (-404)
private def b37 : Fin 7 → ℤ := f7 (-10) 0 (-60) (-50) (-69) (-4) (-23)
private def b38 : Fin 7 → ℤ := f7 454 434 404 385 335 431 441
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a32 (xIdx s) + b32 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b25 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m5 s + a33 (xIdx s) + b33 (yIdx s)
  | 10 => a29 (xIdx s) + b29 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m6 s + a19 (xIdx s) + a23 (xIdx s) + b19 (yIdx s) + b23 (yIdx s)
  | 14 => m8 s + a3 (xIdx s) + a11 (xIdx s) + a31 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b31 (yIdx s)
  | 15 => m1 s + m9 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 21 => a28 (xIdx s) + b28 (yIdx s)
  | 22 => m15 s
  | 24 => a34 (xIdx s) + b34 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m7 s + a17 (xIdx s) + a20 (xIdx s) + a24 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | 31 => m2 s + m10 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a30 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b30 (yIdx s)
  | 33 => m12 s
  | 34 => a21 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b21 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 37 => m14 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a38 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b38 (yIdx s)
  | 45 => m16 s
  | 48 => a22 (xIdx s) + a27 (xIdx s) + b22 (yIdx s) + b27 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 8 && s.val != 43 && s.val != 35 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 658 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 8 * ((-10 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 151 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 878 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -30 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 16 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 15 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1637 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 3 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 6 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-6), fun _ => 0), (26, a8, 0, fun _ => 0), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, 6, fun _ => 0), (27, a17, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2237 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 0, fun _ => 0), (13, a19, 0, fun _ => 0), (27, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 12 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a23, 6, fun _ => 0), (27, a24, 0, fun _ => 0), (6, a25, (-6), fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a28, 4, fun s => 20 * s ^ 2), (10, a29, 0, fun _ => 0), (32, a30, 0, fun s => 20 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1549 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a31, (-8), fun _ => 0), (4, a32, 0, fun _ => 0), (9, a33, 0, fun _ => 0), (24, a34, 0, fun _ => 0), (34, a35, 0, fun s => 8 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 24 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -23 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 11 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-6), fun _ => 0), (26, b8, 0, fun s => 3 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 7 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 10, fun _ => 0), (27, b17, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 39 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, (-2), fun _ => 0), (13, b19, 0, fun _ => 0), (27, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun s => 5 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1102 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b23, (-6), fun _ => 0), (27, b24, 0, fun _ => 0), (6, b25, 4, fun _ => 0), (34, b26, 0, fun _ => 0), (48, b27, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b28, 6, fun s => 13 * s ^ 2), (10, b29, 0, fun _ => 0), (32, b30, 0, fun s => 20 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -56 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b31, 0, fun _ => 0), (4, b32, 0, fun _ => 0), (9, b33, 0, fun _ => 0), (24, b34, 0, fun _ => 0), (34, b35, 0, fun s => 8 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 24 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 252309 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 199423 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 8) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 451732 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 658 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_8, Xf_48, Xf_1, Xf_0, Yf_8, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 151 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-6 + X (q 8) + X (q 26)) ^ 2 + (-6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_7, Yf_35, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m5 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 878 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m6 (q 13) + m7 (q 27)) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -30 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m8 (q 14) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 15 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 1637 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (3 * Sx q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx0 6 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3) + a17 (xq 27)) - (4 * Sx q 4 ^ 2) ≤ 2237 := by
    convert chainVal_zero_le_dpList xq sx2 2237 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_8, Xf_43, Xf_47, Xf_48, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_4 : (a23 (xq 13) + a24 (xq 27) + a25 (xq 6) + a26 (xq 34) + a27 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a28 (xq 21) + a29 (xq 10) + a30 (xq 32)) - (20 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 1549 := by
    convert chainVal_zero_le_dpList xq sx5 1549 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_41]; ring
  have hcx_6 : (a31 (xq 14) + a32 (xq 4) + a33 (xq 9) + a34 (xq 24) + a35 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -23 := by
    convert chainVal_zero_le_dpList xq sx7 (-23) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList yq sy0 11 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (3 * Sy q 9 ^ 2 + 2 * Sy q 3 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy1 7 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3) + b17 (yq 27)) - (4 * Sy q 4 ^ 2) ≤ 39 := by
    convert chainVal_zero_le_dpList yq sy2 39 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_8, Yf_43, Yf_47, Yf_48, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 27) + b21 (yq 34) + b22 (yq 48)) - (5 * Sy q 7 ^ 2) ≤ -1102 := by
    convert chainVal_zero_le_dpList yq sy3 (-1102) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_4 : (b23 (yq 13) + b24 (yq 27) + b25 (yq 6) + b26 (yq 34) + b27 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b28 (yq 21) + b29 (yq 10) + b30 (yq 32)) - (13 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ -56 := by
    convert chainVal_zero_le_dpList yq sy5 (-56) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_41]; ring
  have hcy_6 : (b31 (yq 14) + b32 (yq 4) + b33 (yq 9) + b34 (yq 24) + b35 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 9)) + (m6 (q 13) + m7 (q 27)) + (m8 (q 14)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3) + a17 (xq 27)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 13) + a24 (xq 27) + a25 (xq 6) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 21) + a29 (xq 10) + a30 (xq 32)) + (a31 (xq 14) + a32 (xq 4) + a33 (xq 9) + a34 (xq 24) + a35 (xq 34)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3) + b17 (yq 27)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 27) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 13) + b24 (yq 27) + b25 (yq 6) + b26 (yq 34) + b27 (yq 48)) + (b28 (yq 21) + b29 (yq 10) + b30 (yq 32)) + (b31 (yq 14) + b32 (yq 4) + b33 (yq 9) + b34 (yq 24) + b35 (yq 34)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a32 (xq 4) + b32 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a25 (xq 6) + b18 (yq 6) + b25 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m5 (q 9) + a33 (xq 9) + b33 (yq 9)) + (a29 (xq 10) + b29 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m6 (q 13) + a19 (xq 13) + a23 (xq 13) + b19 (yq 13) + b23 (yq 13)) + (m8 (q 14) + a3 (xq 14) + a11 (xq 14) + a31 (xq 14) + b3 (yq 14) + b11 (yq 14) + b31 (yq 14)) + (m1 (q 15) + m9 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + (a28 (xq 21) + b28 (yq 21)) + (m15 (q 22)) + 0 + (a34 (xq 24) + b34 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m7 (q 27) + a17 (xq 27) + a20 (xq 27) + a24 (xq 27) + b17 (yq 27) + b20 (yq 27) + b24 (yq 27)) + 0 + 0 + 0 + (m2 (q 31) + m10 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a30 (xq 32) + b5 (yq 32) + b12 (yq 32) + b30 (yq 32)) + (m12 (q 33)) + (a21 (xq 34) + a26 (xq 34) + a35 (xq 34) + b21 (yq 34) + b26 (yq 34) + b35 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a38 (xq 38) + b6 (yq 38) + b13 (yq 38) + b38 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (a22 (xq 48) + a27 (xq 48) + b22 (yq 48) + b27 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 15 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 3 * Sx q 3 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 7 ^ 2 + 20 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 3 * Sy q 9 ^ 2 + 2 * Sy q 3 ^ 2 + 4 * Sy q 4 ^ 2 + 5 * Sy q 7 ^ 2 + 13 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 176 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h7
  let q := toPerm g hinj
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
  have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
  have hq43 : q 43 = 41 := Fin.ext (by simp [hq, h43])
  have hq7 : q 7 = 8 := Fin.ext (by simp [hq, h7])
  by_cases heq_27_2 : q 27 = 2
  · exact L0.bound q hq7 hq11 hq17 hq19 hq20 hq23 heq_27_2 hq29 hq35 hq39 hq41 hq43 hq44 hq47
  · exact L1.bound q hq7 hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_27_2

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.solve
