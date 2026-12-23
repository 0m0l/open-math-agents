import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1: closes g 9 = (5, 1) via 3 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1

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

private lemma labels_2 : univ.filter (fun j : Fin 49 => 2 ∣ j.val + 1) = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47} := by decide +kernel
private lemma Sx_2 (q : Equiv.Perm (Fin 49)) : Sx q 2 = X (q 1) + X (q 3) + X (q 5) + X (q 7) + X (q 9) + X (q 11) + X (q 13) + X (q 15) + X (q 17) + X (q 19) + X (q 21) + X (q 23) + X (q 25) + X (q 27) + X (q 29) + X (q 31) + X (q 33) + X (q 35) + X (q 37) + X (q 39) + X (q 41) + X (q 43) + X (q 45) + X (q 47) := by
  unfold Sx; rw [labels_2]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_2 (q : Equiv.Perm (Fin 49)) : Sy q 2 = Y (q 1) + Y (q 3) + Y (q 5) + Y (q 7) + Y (q 9) + Y (q 11) + Y (q 13) + Y (q 15) + Y (q 17) + Y (q 19) + Y (q 21) + Y (q 23) + Y (q 25) + Y (q 27) + Y (q 29) + Y (q 31) + Y (q 33) + Y (q 35) + Y (q 37) + Y (q 39) + Y (q 41) + Y (q 43) + Y (q 45) + Y (q 47) := by
  unfold Sy; rw [labels_2]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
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
private def U : Fin 49 → ℤ := f49 (f7 (-6483) (-3411) (-2779) 3023 0 0 353) (f7 77440 1 64000 188 133952 (-1367) 1) (f7 1 1 (-4435) 135616 (-2131) 137280 122304) (f7 85120 722 231552 (-2429) 6736 20081 130624) (f7 (-6483) 163904 (-6483) 1 1 6261 17687) (f7 233856 (-6483) 6517 1 157248 (-6483) 236160) (f7 (-6483) 100480 142272 10064 (-6483) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 63714 55605 63627 0 0) (f7 0 48467 28691 22762 28363 48373 0) (f7 0 28691 12755 9619 12755 28575 64597) (f7 55920 23060 9619 6483 9619 23237 56534) (f7 0 29120 12755 9619 12755 29003 0) (f7 0 0 29331 23402 29003 49013 0) (f7 0 0 65955 58293 67181 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 6150 3846 2054 0 0) (f7 0 (-4552) 5258 3078 (-8209) 6 0) (f7 0 5258 3466 (-28520) (-22064) (-10683) (-1018)) (f7 6282 3978 2186 (-33092) 138 (-118) (-1687)) (f7 0 3210 1418 138 (-630) (-8992) 0) (f7 0 0 (-10088) (-13054) (-1299) (-1874) 0) (f7 0 0 0 (-1234) (-1555) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 33057 31265 29666 0 0) (f7 0 34081 15308 29985 28705 27618 0) (f7 0 32871 1781 (-2955) 27937 16929 26594) (f7 33895 31591 29799 (-7527) (-1071) 13536 25926) (f7 0 30823 29031 (-835) 5621 16573 0) (f7 0 0 17525 14559 17525 23691 0) (f7 0 0 27613 26379 26058 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 1092 873 975 0 0) (f7 0 655 0 (-218) 0 538 0) (f7 0 0 (-5712) (-873) (-655) 0 (-933)) (f7 795 (-218) (-9386) (-13346) (-873) (-218) 320) (f7 0 (-515) (-734) (-873) (-655) 0 0) (f7 0 0 (-952) (-734) (-196) 460 0) (f7 0 0 (-734) (-952) (-2729) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 772 554 772 0 0) (f7 0 335 (-320) (-538) (-320) 218 0) (f7 0 (-320) (-975) (-9649) (-975) (-320) (-218)) (f7 475 (-538) (-9706) (-13666) (-1193) (-538) 0) (f7 0 (-835) (-1054) (-1193) (-975) (-320) 0) (f7 0 0 (-1272) (-1054) (-515) 140 0) (f7 0 0 (-1054) (-1272) (-1054) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-6942) (-4528) (-6854) 0 0) (f7 0 (-1031) (-391) (-165) 475 (-2992) 0) (f7 0 (-391) 249 (-4111) (-1551) 0 (-640)) (f7 (-4844) (-464) (-391) (-6671) 0 (-640) (-5458)) (f7 0 (-827) (-399) (-4111) (-1551) (-710) 0) (f7 0 0 (-1039) (-805) (-710) (-1350) 0) (f7 0 0 (-1287) (-1445) (-1350) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 1350 1445 1287 0 0) (f7 0 1350 710 805 1039 1467 0) (f7 0 710 (-9594) 1039 399 827 1467) (f7 1280 640 0 (-18874) 391 464 1104) (f7 0 0 (-9424) 391 (-9409) 391 0) (f7 0 0 (-475) 165 391 1031 0) (f7 0 0 165 805 1031 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 1920 1536 1920 0 0) (f7 0 4992 3840 3456 3840 4992 0) (f7 0 7680 6528 6144 6528 7680 9600) (f7 13056 11136 9984 9600 9984 11136 13056) (f7 0 15360 14208 13824 14208 15360 0) (f7 0 0 19200 18816 19200 20352 0) (f7 0 0 24960 24576 24960 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 25600 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 12800) (f7 0 6656 5120 4608 5120 6656 0) (f7 0 0 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 567 7680 6144 0 0) (f7 0 8192 (-9883) 4096 3584 3072 0) (f7 0 (-13866) 3072 1536 1024 1536 2048) (f7 7680 (-16198) (-29006) 0 (-512) (-12935) 1536) (f7 0 3584 1024 (-27050) (-1024) (-512) 0) (f7 0 0 512 0 (-8277) 0 0) (f7 0 0 0 (-512) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 9728 2976 5632 0 0) (f7 0 (-3341) 7168 4608 3072 2560 0) (f7 0 7168 4608 3072 (-21877) 1024 1536) (f7 8192 (-16710) (-29518) 1536 1024 512 1024) (f7 0 3072 (-22570) 1024 512 1024 0) (f7 0 0 0 (-512) 0 1536 0) (f7 0 0 (-512) (-1024) (-512) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-7439) 1386 2410 0 0) (f7 0 640 1664 2410 1992 0 0) (f7 0 1664 2688 0 2805 1781 0) (f7 (-4829) 2259 0 0 0 1935 0) (f7 0 1235 2048 3072 2376 1352 0) (f7 0 0 1024 2048 1352 968 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-2775) (-1024) 0 0 0) (f7 0 (-968) (-1352) (-2048) (-1024) (-211) 0) (f7 0 (-1352) (-5576) (-9160) (-2048) (-1235) (-211)) (f7 (-1701) (-1935) (-9160) (-2048) (-9160) (-2259) (-1235)) (f7 0 (-1781) (-5576) (-9160) (-5576) (-1664) 0) (f7 0 0 (-1992) (-2410) (-1664) (-640) 0) (f7 0 0 (-2410) (-1386) (-6242) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-7183) (-22) (-184) 0 0) (f7 0 (-512) 640 1130 968 (-2721) 0) (f7 0 640 1152 (-2048) 1909 757 (-8066)) (f7 (-4829) 1152 0 (-4352) 2304 655 (-347)) (f7 0 211 1152 2304 1152 328 0) (f7 0 0 0 490 328 (-824) 0) (f7 0 0 (-9424) (-7201) (-10650) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 824 662 1152 0 0) (f7 0 824 (-328) (-1152) 0 941 0) (f7 0 (-328) (-1152) (-9160) (-5320) (-211) 941) (f7 347 (-1152) (-2304) (-13000) 0 (-1152) 0) (f7 0 (-757) (-1909) (-757) (-5320) (-640) 0) (f7 0 0 (-968) (-1130) (-640) 512 0) (f7 0 0 184 22 (-3938) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 1349 (-59) (-4829) 0 0) (f7 0 (-1061) 347 1349 675 2083 0) (f7 0 347 (-1573) (-4389) (-1573) 675 0) (f7 (-3074) 614 2757 (-7205) 2757 0 (-3688)) (f7 0 (-59) 1349 (-4389) 1349 35 0) (f7 0 0 (-293) (-315) 35 (-2118) 0) (f7 0 0 (-1701) (-5446) (-8383) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 1373 1723 1701 0 0) (f7 0 1373 (-35) 315 59 1467 0) (f7 0 (-35) (-1349) (-12195) (-1349) 59 1467) (f7 1408 (-3172) (-2757) (-16547) (-12195) (-1349) 794) (f7 0 (-675) (-7843) 59 (-7843) (-347) 0) (f7 0 0 (-675) (-3514) (-347) 1061 0) (f7 0 0 733 59 (-2365) 0 0)
private def a0 : Fin 7 → ℤ := f7 107 128 (-595) 939 1728 2773 4075
private def a1 : Fin 7 → ℤ := f7 960 853 619 640 533 427 320
private def a2 : Fin 7 → ℤ := f7 213 107 0 (-107) (-213) (-320) (-427)
private def a3 : Fin 7 → ℤ := f7 533 427 320 213 107 0 (-107)
private def a4 : Fin 7 → ℤ := f7 (-107) (-213) (-663) (-427) (-533) (-640) (-747)
private def a5 : Fin 7 → ℤ := f7 107 0 (-107) (-213) (-320) (-427) (-533)
private def a6 : Fin 7 → ℤ := f7 640 533 427 320 213 107 0
private def b0 : Fin 7 → ℤ := f7 16688 15529 14625 13978 13587 13451 13572
private def b1 : Fin 7 → ℤ := f7 30 22 15 7 0 (-7) (-15)
private def b2 : Fin 7 → ℤ := f7 37 30 22 15 7 0 (-7)
private def b3 : Fin 7 → ℤ := f7 37 30 22 15 7 0 (-7)
private def b4 : Fin 7 → ℤ := f7 (-12299) (-12307) (-12314) (-12321) (-12329) (-12336) (-12344)
private def b5 : Fin 7 → ℤ := f7 12329 12321 12314 12307 12299 12292 12284
private def b6 : Fin 7 → ℤ := f7 0 (-7) (-15) (-22) (-30) (-37) (-45)
private def a7 : Fin 7 → ℤ := f7 8004 7573 7142 6955 7099 7438 7007
private def a8 : Fin 7 → ℤ := f7 1028 597 166 (-21) 123 462 31
private def a9 : Fin 7 → ℤ := f7 (-172) (-107) (-128) (-107) (-43) (-64) (-85)
private def a10 : Fin 7 → ℤ := f7 21 0 (-21) (-1235) (-64) (-43) 21
private def a11 : Fin 7 → ℤ := f7 (-107) (-85) (-64) (-85) (-107) (-85) (-21)
private def a12 : Fin 7 → ℤ := f7 21 0 21 85 64 43 21
private def a13 : Fin 7 → ℤ := f7 21 0 (-21) (-43) (-21) 43 21
private def b7 : Fin 7 → ℤ := f7 336 0 0 0 0 241 241
private def b8 : Fin 7 → ℤ := f7 208 (-128) (-128) (-128) (-128) 113 113
private def b9 : Fin 7 → ℤ := f7 (-213) (-100) (-113) 0 (-98) (-211) (-310)
private def b10 : Fin 7 → ℤ := f7 280 182 83 (-15) 98 0 (-113)
private def b11 : Fin 7 → ℤ := f7 (-423) (-521) (-408) (-506) (-620) (-733) (-846)
private def b12 : Fin 7 → ℤ := f7 295 182 98 211 98 0 (-98)
private def b13 : Fin 7 → ℤ := f7 393 280 167 83 (-15) 98 0
private def a14 : Fin 7 → ℤ := f7 22497 22461 26644 26608 26572 26772 26973
private def a15 : Fin 7 → ℤ := f7 (-5797) (-4111) 72 36 0 200 401
private def a16 : Fin 7 → ℤ := f7 (-2554) (-345) (-145) (-273) (-145) (-17) (-5242)
private def b14 : Fin 7 → ℤ := f7 (-456) (-328) (-128) 0 200 328 529
private def b15 : Fin 7 → ℤ := f7 (-14523) (-857) (-657) (-529) (-328) (-200) 0
private def b16 : Fin 7 → ℤ := f7 (-657) (-529) (-328) (-200) 0 128 (-512)
private def a17 : Fin 7 → ℤ := f7 621 211 193 0 (-236) (-429) (-6200)
private def a18 : Fin 7 → ℤ := f7 19660 19250 10824 8134 18629 18610 18200
private def a19 : Fin 7 → ℤ := f7 1007 814 579 386 150 (-43) (-236)
private def a20 : Fin 7 → ℤ := f7 (-85) 621 429 236 0 (-193) (-1842)
private def b17 : Fin 7 → ℤ := f7 (-339) (-117) (-135) (-30) 193 0 397
private def b18 : Fin 7 → ℤ := f7 (-503) (-397) (-174) (-193) (-87) (-4519) 117
private def b19 : Fin 7 → ℤ := f7 (-328) (-223) 0 (-19) 204 310 291
private def b20 : Fin 7 → ℤ := f7 (-223) 0 (-19) 87 310 117 (-551)
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 (-15913) 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 (-4217) 0 0 0 0 (-19)
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 (-448) (-474) 460 358 102 0 934
private def a26 : Fin 7 → ℤ := f7 (-1126) (-192) (-448) (-550) (-806) (-832) (-934)
private def a27 : Fin 7 → ℤ := f7 666 640 384 282 26 0 (-102)
private def a28 : Fin 7 → ℤ := f7 (-384) (-640) (-896) (-768) (-1024) (-1126) (-1382)
private def b25 : Fin 7 → ℤ := f7 22957 22796 22841 22097 21841 19901 21724
private def b26 : Fin 7 → ℤ := f7 (-737) (-750) (-854) (-810) (-971) (-927) (-1670)
private def b27 : Fin 7 → ℤ := f7 860 904 528 787 626 671 (-5427)
private def b28 : Fin 7 → ℤ := f7 256 (-488) (-744) (-744) (-861) (-816) (-978)
private def a29 : Fin 7 → ℤ := f7 712 586 293 0 (-126) (-54) (-180)
private def a30 : Fin 7 → ℤ := f7 892 766 473 180 54 126 0
private def a31 : Fin 7 → ℤ := f7 11065 10771 10003 10352 9584 10298 9017
private def b29 : Fin 7 → ℤ := f7 (-95) 67 (-111) (-221) (-382) (-109) 0
private def b30 : Fin 7 → ℤ := f7 (-52) (-161) (-339) (-449) (-339) (-67) (-228)
private def b31 : Fin 7 → ℤ := f7 449 (-141) 161 0 161 382 273
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a26 (xIdx s) + b26 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m4 s
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 13 => m6 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 15 => m0 s + m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m1 s + m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b31 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 36 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((-4 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 24784 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 54 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -928 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 160 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 96 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 512 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 32 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 26 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 5 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 41 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 5 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 7445 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, 8, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 26572 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, 4, fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 58 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 20050 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 10, fun _ => 0), (6, a22, (-6), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a25, (-8), fun _ => 0), (4, a26, 4, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 11065 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 13450 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 28 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 28 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 4 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -127 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 4, fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 55 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, 0, fun _ => 0), (6, b22, 4, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 0, fun _ => 0), (4, b26, (-4), fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 21842 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2420715 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1116496 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 28) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3537211 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 24784 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-4 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_28, Xf_48, Xf_1, Xf_0, Yf_28, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 54 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -928 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m7 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 512 := by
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
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (32 * Sx q 6 ^ 2 + 26 * Sx q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx0 5 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (41 * Sx q 9 ^ 2 + 5 * Sx q 3 ^ 2) ≤ 7445 := by
    convert chainVal_zero_le_dpList xq sx1 7445 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (32 * Sx q 4 ^ 2) ≤ 26572 := by
    convert chainVal_zero_le_dpList xq sx2 26572 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_28, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (58 * Sx q 7 ^ 2) ≤ 20050 := by
    convert chainVal_zero_le_dpList xq sx3 20050 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 11065 := by
    convert chainVal_zero_le_dpList xq sx6 11065 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2) ≤ 13450 := by
    convert chainVal_zero_le_dpList yq sy0 13450 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (28 * Sy q 9 ^ 2 + 28 * Sy q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy1 4 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (32 * Sy q 4 ^ 2) ≤ -127 := by
    convert chainVal_zero_le_dpList yq sy2 (-127) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_28, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (55 * Sy q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy3 3 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 21842 := by
    convert chainVal_zero_le_dpList yq sy5 21842 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_47, Xf_13, Xf_1, Yf_36, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 0 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 13)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a26 (xq 4) + b26 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m4 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + (m6 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a25 (xq 14) + b3 (yq 14) + b11 (yq 14) + b25 (yq 14)) + (m0 (q 15) + m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a28 (xq 34) + b19 (yq 34) + b23 (yq 34) + b28 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 54 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 26 * Sx q 3 ^ 2 + 41 * Sx q 9 ^ 2 + 5 * Sx q 3 ^ 2 + 32 * Sx q 4 ^ 2 + 58 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2 + 28 * Sy q 9 ^ 2 + 28 * Sy q 3 ^ 2 + 32 * Sy q 4 ^ 2 + 55 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1664 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-5100) (-2028) 1 3399 0 0 0) (f7 69696 0 64000 1533 133952 0 0) (f7 (-1) 1 (-2965) 135616 (-1154) 137280 122304) (f7 85120 539 231552 18634 8712 8291 130624) (f7 (-5100) 163904 (-5100) 1 1 7306 0) (f7 233856 (-5100) 8055 11680 157248 (-5100) 236160) (f7 (-5100) 100480 142272 12762 (-5100) 259200 1413)
private def V : Fin 49 → ℤ := f49 (f7 0 0 62685 54630 62685 0 0) (f7 0 47410 27634 21634 27318 47539 0) (f7 0 27634 11372 8236 11372 27536 63051) (f7 0 21836 8236 5100 8236 21850 54729) (f7 62396 27644 11372 8236 11372 27546 0) (f7 0 0 27862 21862 27546 47322 0) (f7 0 0 63382 55748 64626 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 15453 13149 5302 0 0) (f7 0 16989 14173 11869 10077 8797 0) (f7 0 15872 13405 11101 9309 (-2925) 7261) (f7 0 14592 12800 10845 9053 7773 6686) (f7 6303 13312 11520 10240 9309 (-1429) 0) (f7 0 0 0 9472 0 8448 0) (f7 0 0 9689 8427 8129 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 31400 36594 35121 0 0) (f7 0 38898 36594 34802 33522 28439 0) (f7 0 37618 35314 1318 32242 31474 31025) (f7 0 36850 34546 (-3433) 31474 17630 30450) (f7 39380 36594 34290 4842 10286 21327 0) (f7 0 0 34516 20868 23764 30194 0) (f7 0 0 33454 32192 31894 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 3852 3292 3018 0 0) (f7 0 3304 2482 180 2197 2471 0) (f7 0 2482 1661 1387 1661 2197 1509) (f7 0 2209 (-7374) 1113 (-6776) 1923 2745) (f7 2474 1652 (-3388) 1387 1661 2197 0) (f7 0 0 1104 0 2200 2736 0) (f7 0 0 1378 1652 1926 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 2191 1632 1358 0 0) (f7 0 1643 822 548 536 810 0) (f7 0 822 0 (-274) 0 536 810) (f7 0 (-1323) (-274) (-548) (-274) 262 1084) (f7 813 (-9) (-283) (-274) 0 536 0) (f7 0 0 (-557) (-283) 539 1075 0) (f7 0 0 (-283) (-9) 265 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-1231) (-640) (-7258) 0 0) (f7 0 (-1231) (-591) 0 (-371) 51 0) (f7 0 (-591) 49 (-591) 49 (-589) (-1229)) (f7 0 (-585) (-591) (-6632) (-591) (-598) (-589)) (f7 (-1231) (-591) (-1231) (-591) (-1013) (-373) 0) (f7 0 0 (-593) (-611) (-373) (-1013) 0) (f7 0 0 (-1233) (-1251) (-1013) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 422 660 643 0 0) (f7 0 422 (-218) 20 3 640 0) (f7 0 (-218) 422 (-14751) 640 0 640) (f7 0 8 0 640 0 (-6) 634) (f7 638 (-2) (-640) 0 (-640) 0 0) (f7 0 0 (-220) (-591) 0 640 0) (f7 0 0 420 49 640 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 1920 1536 1920 0 0) (f7 0 4992 3840 3456 3840 4992 0) (f7 0 7680 6528 6144 6528 7680 9600) (f7 0 11136 9984 9600 9984 11136 13056) (f7 17280 15360 14208 13824 14208 15360 0) (f7 0 0 19200 18816 19200 20352 0) (f7 0 0 24960 24576 24960 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 25600 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 0 10240 8704 8192 8704 10240 12800) (f7 9216 6656 5120 4608 5120 6656 0) (f7 0 0 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-5294) (-4336) 4541 0 0) (f7 0 6559 4036 (-16580) (-11388) 1514 0) (f7 0 4036 1514 (-31529) (-23789) 0 505) (f7 0 2523 (-33229) (-1514) (-29797) (-1514) 0) (f7 2523 0 (-26196) (-31181) (-2523) (-2018) 0) (f7 0 0 (-3027) (-15900) (-3027) (-3532) 0) (f7 0 0 (-3532) (-4036) (-3532) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 8577 6054 4541 0 0) (f7 0 8577 (-14141) (-15750) (-11069) 1514 0) (f7 0 (-16245) (-25714) 2018 505 0 505) (f7 0 (-19080) (-31211) 505 (-28454) (-505) 0) (f7 (-6791) (-15743) (-25202) (-2018) (-1514) (-1009) 0) (f7 0 0 (-13779) (-3532) (-3027) (-1514) 0) (f7 0 0 (-3532) (-4036) (-3532) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-7880) 1238 (-7879) 0 0) (f7 0 867 1251 2262 1567 2374 0) (f7 0 1251 2262 (-86) 2262 1350 (-8245)) (f7 0 2266 3286 (-2134) 3286 2262 (-5108)) (f7 (-7590) 1242 2048 3072 2364 1340 0) (f7 0 0 1024 2048 1340 (-2884) 0) (f7 0 0 (-8576) 1024 2364 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-2364) (-1340) 0 0 0) (f7 0 (-316) (-1340) (-2048) (-1024) (-218) 0) (f7 0 (-1340) (-5237) (-8821) (-5237) (-1242) (-218)) (f7 0 (-2262) (-8821) (-2262) (-8821) (-2266) (-1242)) (f7 (-326) (-1350) (-5237) (-1238) (-5237) (-1251) 0) (f7 0 0 (-1567) (-2262) (-1251) (-867) 0) (f7 0 0 (-543) (-1238) (-227) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-7131) (-4516) (-7130) 0 0) (f7 0 (-2736) 720 1872 1036 (-2864) 0) (f7 0 720 1872 (-1641) 1971 819 (-7496)) (f7 0 1152 (-1641) 3949 (-1641) 1961 (-4615)) (f7 (-6841) 711 1645 2797 1961 809 0) (f7 0 0 493 1053 809 (-343) 0) (f7 0 0 (-659) (-99) (-9071) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 343 99 659 0 0) (f7 0 343 (-809) (-1645) (-493) 441 0) (f7 0 (-809) (-5474) (-9314) (-1645) (-711) 441) (f7 0 (-1987) (-9314) (-13154) (-9314) (-2000) 0) (f7 333 (-819) (-5474) (-9314) (-5474) (-720) 0) (f7 0 0 (-1036) (-2012) (-720) 432 0) (f7 0 0 116 (-720) 432 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-3703) (-1600) 1263 0 0) (f7 0 180 1588 1635 2671 (-461) 0) (f7 0 1588 2996 (-2822) (-6) 1686 278) (f7 0 1434 0 0 0 3084 0) (f7 170 1578 (-6) 1676 3084 1676 0) (f7 0 0 1805 1408 1676 (-244) 0) (f7 0 0 397 0 (-5644) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-268) 0 (-397) 0 0) (f7 0 (-268) (-1676) (-1408) (-1805) (-397) 0) (f7 0 (-1676) (-9157) (-1676) (-9157) (-1578) (-170)) (f7 0 (-3084) (-1676) (-17861) (-13509) (-4660) (-26)) (f7 (-278) (-2966) (-9157) (-13509) (-2996) (-1588) 0) (f7 0 0 (-2671) (-1635) (-1588) (-180) 0) (f7 0 0 (-1263) (-227) (-180) 0 0)
private def a0 : Fin 7 → ℤ := f7 168 128 150 792 1624 2608 3952
private def a1 : Fin 7 → ℤ := f7 (-844) (-932) (-972) (-1036) (-1100) (-1268) (-1332)
private def a2 : Fin 7 → ℤ := f7 (-1277) (-1341) (-1509) (-1573) (-1637) (-1701) (-1765)
private def a3 : Fin 7 → ℤ := f7 3081 3017 2953 2889 2825 0 2697
private def a4 : Fin 7 → ℤ := f7 (-543) 0 (-861) (-232) (-296) (-360) (-424)
private def a5 : Fin 7 → ℤ := f7 424 360 296 232 168 0 (-64)
private def a6 : Fin 7 → ℤ := f7 64 (-104) (-168) (-232) (-296) (-360) (-528)
private def b0 : Fin 7 → ℤ := f7 17101 15976 15080 14467 14083 13955 14083
private def b1 : Fin 7 → ℤ := f7 (-27) 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 (-54) 0 0 0 (-597) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 7663 7709 7535 7581 7627 8021 8067
private def a8 : Fin 7 → ℤ := f7 146 192 18 64 110 504 550
private def a9 : Fin 7 → ℤ := f7 (-109) (-173) (-128) (-64) 0 (-64) (-128)
private def a10 : Fin 7 → ℤ := f7 64 0 (-64) (-128) (-3974) (-256) (-320)
private def a11 : Fin 7 → ℤ := f7 (-14117) (-13925) (-13989) (-14053) (-13989) (-13925) (-13861)
private def a12 : Fin 7 → ℤ := f7 13688 13624 13669 13733 13797 13733 13669
private def a13 : Fin 7 → ℤ := f7 0 (-64) (-534) (-64) 0 45 (-147)
private def b7 : Fin 7 → ℤ := f7 234 234 234 234 234 454 454
private def b8 : Fin 7 → ℤ := f7 (-220) (-220) (-220) (-220) (-220) 0 0
private def b9 : Fin 7 → ℤ := f7 (-9429) 0 96 206 96 (-14) (-564)
private def b10 : Fin 7 → ℤ := f7 294 367 257 367 440 330 220
private def b11 : Fin 7 → ℤ := f7 (-1431) (-1358) (-1248) (-1358) (-1468) (-1578) (-1688)
private def b12 : Fin 7 → ℤ := f7 440 330 220 294 0 257 367
private def b13 : Fin 7 → ℤ := f7 110 0 73 183 73 147 37
private def a14 : Fin 7 → ℤ := f7 19956 20077 21352 21473 21864 21565 23261
private def a15 : Fin 7 → ℤ := f7 (-9359) (-3184) (-1908) (-1788) (-1396) (-1695) 0
private def a16 : Fin 7 → ℤ := f7 (-689) 7 135 (-274) 126 254 (-3402)
private def b14 : Fin 7 → ℤ := f7 (-286) (-195) 0 121 316 436 632
private def b15 : Fin 7 → ℤ := f7 (-790) (-699) (-504) (-383) (-188) (-67) 128
private def b16 : Fin 7 → ℤ := f7 (-256) (-128) 0 128 316 444 662
private def a17 : Fin 7 → ℤ := f7 (-20515) (-20515) (-20515) (-20515) (-20515) (-20515) (-25172)
private def a18 : Fin 7 → ℤ := f7 20515 15943 20515 20515 5951 20515 20515
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 21784 21784 21748 21784 21784 21748 21784
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 (-67) 0 (-7962)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 (-109) (-218) (-202) (-227) (-336) (-320)
private def a22 : Fin 7 → ℤ := f7 (-3757) 119 10 (-16) 0 (-109) (-218)
private def a23 : Fin 7 → ℤ := f7 227 119 10 26 0 (-109) (-93)
private def a24 : Fin 7 → ℤ := f7 0 109 0 (-26) (-10) (-119) (-445)
private def b21 : Fin 7 → ℤ := f7 (-280) (-140) 0 (-73) 67 207 134
private def b22 : Fin 7 → ℤ := f7 (-5425) 207 134 274 414 341 (-3566)
private def b23 : Fin 7 → ℤ := f7 (-627) (-487) (-347) (-420) (-280) (-353) (-213)
private def b24 : Fin 7 → ℤ := f7 (-67) 73 0 140 280 207 (-213)
private def a25 : Fin 7 → ℤ := f7 50 (-206) (-29) (-355) (-177) 0 177
private def a26 : Fin 7 → ℤ := f7 227 405 79 256 0 177 285
private def a27 : Fin 7 → ℤ := f7 (-18898) (-18721) (-19047) (-18869) (-19125) (-18948) (-18841)
private def a28 : Fin 7 → ℤ := f7 18515 18259 18366 18543 18287 18394 18138
private def b25 : Fin 7 → ℤ := f7 38136 37924 38070 37302 37046 36278 35510
private def b26 : Fin 7 → ℤ := f7 (-179) (-213) (-246) (-279) (-492) (-346) (-1114)
private def b27 : Fin 7 → ℤ := f7 312 279 246 213 0 146 (-622)
private def b28 : Fin 7 → ℤ := f7 1224 456 200 346 133 100 67
private def a29 : Fin 7 → ℤ := f7 (-264) (-159) (-341) (-500) (-492) (-387) (-546)
private def a30 : Fin 7 → ℤ := f7 282 387 206 46 55 159 0
private def a31 : Fin 7 → ℤ := f7 378 387 (-381) 46 151 159 0
private def b29 : Fin 7 → ℤ := f7 139 424 0 285 41 740 496
private def b30 : Fin 7 → ℤ := f7 (-1402) (-701) (-1125) (-840) (-1084) (-385) (-703)
private def b31 : Fin 7 → ℤ := f7 840 596 421 457 0 912 1197
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a26 (xIdx s) + b26 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m4 s
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 13 => m6 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 15 => m0 s + m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m1 s + m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b31 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 21 && s.val != 36 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 38643 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 68 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 2207 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 160 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -590 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 96 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 126 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -4027 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 32 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 27 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 8029 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 1 * s ^ 2), (3, a16, 6, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 21384 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, 4, fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 10, fun _ => 0), (6, a22, (-6), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun s => 27 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a25, (-8), fun _ => 0), (4, a26, 4, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 47 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 13955 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 27 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 27 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 7 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 1 * s ^ 2), (3, b16, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 468 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 4, fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 21784 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, 0, fun _ => 0), (6, b22, 4, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 35 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 67 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 0, fun _ => 0), (4, b26, (-4), fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 38071 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 496 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2443744 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1077637 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 21) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3521381 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 38643 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 68 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 2207 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -590 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m7 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 126 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -4027 := by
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
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (32 * Sx q 6 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (27 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 8029 := by
    convert chainVal_zero_le_dpList xq sx1 8029 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (1 * Sx q 16 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 21384 := by
    convert chainVal_zero_le_dpList xq sx2 21384 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (27 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_5 : (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 47 := by
    convert chainVal_zero_le_dpList xq sx6 47 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2) ≤ 13955 := by
    convert chainVal_zero_le_dpList yq sy0 13955 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (27 * Sy q 9 ^ 2 + 27 * Sy q 3 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy1 7 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (1 * Sy q 16 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 468 := by
    convert chainVal_zero_le_dpList yq sy2 468 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 21784 := by
    convert chainVal_zero_le_dpList yq sy3 21784 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (35 * Sy q 7 ^ 2) ≤ 67 := by
    convert chainVal_zero_le_dpList yq sy4 67 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_5 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 38071 := by
    convert chainVal_zero_le_dpList yq sy5 38071 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 496 := by
    convert chainVal_zero_le_dpList yq sy6 496 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_47, Xf_13, Xf_1, Yf_36, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 0 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 13)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a26 (xq 4) + b26 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m4 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + (m6 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a25 (xq 14) + b3 (yq 14) + b11 (yq 14) + b25 (yq 14)) + (m0 (q 15) + m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a28 (xq 34) + b19 (yq 34) + b23 (yq 34) + b28 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 68 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 126 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 16 * Sx q 3 ^ 2 + 27 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2 + 1 * Sx q 16 ^ 2 + 32 * Sx q 4 ^ 2 + 27 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 27 * Sy q 9 ^ 2 + 27 * Sy q 3 ^ 2 + 1 * Sy q 16 ^ 2 + 32 * Sy q 4 ^ 2 + 35 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1664 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-7944) (-7176) (-10090) (-8650) 0 1 1) (f7 0 1 16000 (-6278) 33488 0 1) (f7 0 746 (-6342) 33904 (-6714) 34320 30576) (f7 21280 (-6430) 57888 (-13290) (-4662) (-15790) 32656) (f7 (-7944) 40976 (-7944) 1 1 (-5882) 1) (f7 58464 (-7944) (-4870) 1 39312 (-7944) 59040) (f7 (-7944) 25120 35568 (-3554) (-7944) 64800 (-6322))
private def V : Fin 49 → ℤ := f49 (f7 0 0 22226 20236 22264 0 0) (f7 0 18503 13515 12101 13528 18530 0) (f7 0 13559 9512 8728 9512 13524 22312) (f7 20290 12109 8728 7944 8728 12175 20455) (f7 22269 13581 9512 8728 9512 13546 0) (f7 0 0 13577 12197 13590 18626 0) (f7 0 0 22660 20601 22757 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 3634 3593 3559 0 0) (f7 0 3552 3428 3386 3428 3477 0) (f7 0 3428 2022 3262 2201 3356 3477) (f7 3593 2921 991 0 3262 2890 3518) (f7 3469 3345 3304 3262 3304 3428 0) (f7 0 0 3262 3304 3428 3559 0) (f7 0 0 3304 3345 3144 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 290 248 290 0 0) (f7 0 207 83 41 83 132 0) (f7 0 83 (-1374) (-83) (-41) 83 132) (f7 248 (-424) (-83) (-3345) (-83) (-455) 173) (f7 124 0 (-41) (-2274) (-41) 83 0) (f7 0 0 (-83) (-41) 83 214 0) (f7 0 0 (-41) 0 41 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-276) (-177) (-58) 0 0) (f7 0 (-276) (-116) (-17) 102 34 0) (f7 0 (-160) 0 (-160) 0 (-126) (-286)) (f7 (-295) (-135) (-160) 0 (-160) (-201) (-1361)) (f7 (-1750) (-182) 0 (-160) (-385) (-52) 0) (f7 0 0 (-162) (-222) (-192) (-212) 0) (f7 0 0 (-322) (-382) (-352) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 352 382 322 0 0) (f7 0 212 192 222 160 320 0) (f7 0 52 (-2410) 160 0 160 342) (f7 361 (-1107) 160 320 160 135 295) (f7 286 126 (-2410) 160 0 160 0) (f7 0 0 (-102) 17 (-556) 276 0) (f7 0 0 58 177 276 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 480 384 480 0 0) (f7 0 1248 960 864 960 1248 0) (f7 0 1920 1632 1536 1632 1920 2400) (f7 3264 2784 2496 2400 2496 2784 3264) (f7 4320 3840 3552 3456 3552 3840 0) (f7 0 0 4800 4704 4800 5088 0) (f7 0 0 6240 6144 6240 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 6400 6272 6400 0 0) (f7 0 5120 4736 4608 4736 5120 0) (f7 0 3712 3328 3200 3328 3712 4352) (f7 3200 2560 2176 2048 2176 2560 3200) (f7 2304 1664 1280 1152 1280 1664 0) (f7 0 0 640 512 640 1024 0) (f7 0 0 256 128 256 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 275 52 334 0 0) (f7 0 1194 592 162 (-2062) (-182) 0) (f7 0 (-2536) (-5791) (-96) (-5695) (-2825) (-354)) (f7 469 (-3029) 241 (-8379) (-441) (-3419) (-441)) (f7 1187 (-1803) (-5036) (-103) (-4940) (-2092) 0) (f7 0 0 (-2111) (-17) (-103) (-182) 0) (f7 0 0 155 0 155 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 630 946 688 0 0) (f7 0 1549 946 (-2521) 258 172 0) (f7 0 1284 (-5436) (-6797) (-5340) (-2471) 0) (f7 1628 (-2674) (-6595) (-7956) (-86) (-172) (-86)) (f7 1542 940 (-4682) (-6042) (-4585) (-86) 0) (f7 0 0 (-1757) 0 (-1674) 172 0) (f7 0 0 509 423 509 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-948) (-768) (-512) 0 0) (f7 0 (-948) (-692) (-512) (-706) (-450) 0) (f7 0 (-736) (-480) (-256) (-450) (-702) (-3009)) (f7 (-548) (-502) (-256) 0 (-256) (-512) (-768)) (f7 (-2966) (-758) (-512) (-256) (-512) (-724) 0) (f7 0 0 (-754) (-670) (-768) (-1916) 0) (f7 0 0 (-3358) (-2595) (-3454) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 1024 926 1010 0 0) (f7 0 980 768 512 754 1010 0) (f7 0 724 512 (-1165) 512 758 371) (f7 768 512 (-1165) (-2061) (-1165) 502 548) (f7 958 702 450 256 480 736 0) (f7 0 0 706 512 692 948 0) (f7 0 0 512 768 948 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 274 0 0) (f7 0 (-288) 0 274 (-14) 274 0) (f7 0 (-44) 244 0 274 (-10) (-1997)) (f7 (-111) 177 (-653) (-1229) 0 (-21) (-309)) (f7 (-1954) (-66) 222 0 212 (-32) 0) (f7 0 0 (-62) (-42) (-76) (-320) 0) (f7 0 0 (-46) (-1647) (-2442) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 364 330 46 0 0) (f7 0 320 76 42 62 292 0) (f7 0 32 (-1154) (-2114) (-1154) 66 354) (f7 309 21 (-2114) 288 44 (-177) 111) (f7 298 10 (-1154) (-2114) (-244) 44 0) (f7 0 0 14 (-274) 0 288 0) (f7 0 0 (-274) 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 96 (-414) (-954) 0 0) (f7 0 96 448 551 346 698 0) (f7 0 448 (-105) (-809) (-105) 346 (-1001)) (f7 (-78) 274 (-809) (-1513) 1028 207 (-145)) (f7 (-958) 324 676 (-809) (-105) 324 0) (f7 0 0 342 186 281 (-291) 0) (f7 0 0 (-10) (-166) (-1446) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 71 166 10 0 0) (f7 0 28 (-281) (-186) (-614) 0 0) (f7 0 (-324) (-676) (-324) (-2214) (-324) (-37)) (f7 145 (-1067) (-3302) (-676) (-3302) (-274) 78) (f7 6 (-346) (-676) (-324) (-96) (-632) 0) (f7 0 0 (-346) (-1154) (-676) (-96) 0) (f7 0 0 6 (-199) (-96) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 14 96 (-10) 444 690 1014
private def a1 : Fin 7 → ℤ := f7 5 0 5 0 5 (-10) (-15)
private def a2 : Fin 7 → ℤ := f7 5 10 (-5) (-10) (-5) (-10) (-5)
private def a3 : Fin 7 → ℤ := f7 0 (-5) 0 (-5) 0 (-1045) 0
private def a4 : Fin 7 → ℤ := f7 15 19 5 0 (-70) 0 5
private def a5 : Fin 7 → ℤ := f7 (-19) (-24) (-19) (-24) (-19) (-34) (-39)
private def a6 : Fin 7 → ℤ := f7 19 (-27) 0 5 0 5 (-10)
private def b0 : Fin 7 → ℤ := f7 716 (-142) 175 0 (-110) (-163) (-138)
private def b1 : Fin 7 → ℤ := f7 (-64) (-79) (-93) (-107) (-122) (-136) (-1949)
private def b2 : Fin 7 → ℤ := f7 (-7891) (-7906) (-7920) (-7934) (-8099) (-7963) (-7977)
private def b3 : Fin 7 → ℤ := f7 29 14 0 (-14) (-29) (-43) (-57)
private def b4 : Fin 7 → ℤ := f7 11299 11285 11270 11256 11242 11227 11213
private def b5 : Fin 7 → ℤ := f7 (-3164) (-3178) (-3193) (-3207) (-3221) (-3236) (-3250)
private def b6 : Fin 7 → ℤ := f7 57 14 0 14 0 (-14) (-29)
private def a7 : Fin 7 → ℤ := f7 280 143 (-44) 0 (-7) (-16) (-23)
private def a8 : Fin 7 → ℤ := f7 198 61 (-75) (-82) (-91) (-98) (-105)
private def a9 : Fin 7 → ℤ := f7 3312 3285 3280 3248 3280 3199 3172
private def a10 : Fin 7 → ℤ := f7 (-2795) (-2876) (-2903) (-2876) (-2935) (-2908) (-2935)
private def a11 : Fin 7 → ℤ := f7 (-318) (-345) (-372) (-399) (-404) (-431) (-404)
private def a12 : Fin 7 → ℤ := f7 32 5 0 (-27) 0 (-81) (-109)
private def a13 : Fin 7 → ℤ := f7 0 (-81) (-109) (-81) (-109) (-113) (-141)
private def b7 : Fin 7 → ℤ := f7 2 (-11) (-13) 0 (-13) 11 (-2)
private def b8 : Fin 7 → ℤ := f7 20 7 4 18 (-146) 29 15
private def b9 : Fin 7 → ℤ := f7 (-1719) (-4) (-22) (-4) 7 (-11) 0
private def b10 : Fin 7 → ℤ := f7 (-22) (-11) (-247) (-18) 0 (-18) (-7)
private def b11 : Fin 7 → ℤ := f7 (-42) (-31) (-13) (-31) (-20) (-37) (-26)
private def b12 : Fin 7 → ℤ := f7 (-11) (-29) (-18) 0 (-18) (-7) (-24)
private def b13 : Fin 7 → ℤ := f7 13 (-4) 7 (-11) 0 18 0
private def a14 : Fin 7 → ℤ := f7 157 (-311) 377 0 (-377) (-407) (-157)
private def a15 : Fin 7 → ℤ := f7 326 (-142) 546 169 (-209) (-238) 12
private def a16 : Fin 7 → ℤ := f7 (-2588) (-2887) (-3222) (-3426) (-3458) (-3298) (-2953)
private def a17 : Fin 7 → ℤ := f7 2447 2735 2723 2708 2740 2673 2321
private def b14 : Fin 7 → ℤ := f7 (-624) (-546) (-204) (-310) (-300) (-222) 120
private def b15 : Fin 7 → ℤ := f7 (-402) (-324) 18 (-157) (-78) 0 342
private def b16 : Fin 7 → ℤ := f7 (-116) (-128) (-192) (-224) (-128) 160 627
private def b17 : Fin 7 → ℤ := f7 (-380) 128 160 192 160 192 96
private def a18 : Fin 7 → ℤ := f7 (-794) 62 46 31 15 0 (-15)
private def a19 : Fin 7 → ℤ := f7 0 (-15) (-31) (-46) (-62) (-77) (-93)
private def a20 : Fin 7 → ℤ := f7 15 0 (-15) (-31) (-46) (-62) (-77)
private def a21 : Fin 7 → ℤ := f7 31 46 22 15 0 (-15) (-31)
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1058)
private def b19 : Fin 7 → ℤ := f7 2048 2048 2048 2048 2048 2048 2048
private def b20 : Fin 7 → ℤ := f7 (-2048) (-2048) (-2048) (-2048) (-2048) (-2048) (-2048)
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-3513) (-3513) (-3513) (-3513) (-3513) (-3513) (-3513)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 (-19) (-1247) 38 (-4) 0 44 11
private def b23 : Fin 7 → ℤ := f7 (-6344) (-6316) (-6297) (-6339) (-6310) (-6282) (-6324)
private def b24 : Fin 7 → ℤ := f7 (-54) (-95) (-76) (-57) (-81) (-61) (-42)
private def b25 : Fin 7 → ℤ := f7 (-187) 22 42 0 28 57 (-69)
private def a26 : Fin 7 → ℤ := f7 66 75 44 33 22 (-9) 0
private def a27 : Fin 7 → ℤ := f7 (-61) (-53) (-83) (-94) (-105) (-136) (-127)
private def a28 : Fin 7 → ℤ := f7 44 53 22 11 0 (-31) (-22)
private def a29 : Fin 7 → ℤ := f7 105 41 83 19 42 11 0
private def b26 : Fin 7 → ℤ := f7 94 78 61 24 0 (-37) (-54)
private def b27 : Fin 7 → ℤ := f7 (-6538) (-6575) (-6641) (-6608) (-6625) (-6641) (-6678)
private def b28 : Fin 7 → ℤ := f7 5230 6610 6594 6577 6531 6544 6507
private def b29 : Fin 7 → ℤ := f7 158 134 97 81 64 (-206) 31
private def a30 : Fin 7 → ℤ := f7 3509 3459 3410 3411 3362 3363 3314
private def a31 : Fin 7 → ℤ := f7 195 146 96 98 48 50 0
private def a32 : Fin 7 → ℤ := f7 (-3411) (-3461) (-3459) (-3509) (-3558) (-3557) (-3606)
private def b30 : Fin 7 → ℤ := f7 (-11461) (-10080) (-10115) (-10120) (-10153) (-10108) (-10142)
private def b31 : Fin 7 → ℤ := f7 (-29) (-34) (-68) (-73) (-107) (-61) (-95)
private def b32 : Fin 7 → ℤ := f7 73 39 34 0 (-153) 12 7
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a27 (xIdx s) + b27 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m2 s
  | 12 => a30 (xIdx s) + b30 (yIdx s)
  | 13 => m4 s + a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b26 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a28 (xIdx s) + b28 (yIdx s)
  | 25 => a31 (xIdx s) + b31 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m3 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m9 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a29 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b29 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a32 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b32 (yIdx s)
  | 45 => m13 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 36 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 7 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 10 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 3449 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 40 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 24 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 32 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 21 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 24 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 7 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 1 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 36 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 13 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -29 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 10 * s ^ 2), (7, a16, 0, fun s => 16 * s ^ 2), (3, a17, 6, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -376 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 4, fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 3 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 5 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 10, fun _ => 0), (6, a23, (-6), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -3513 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a26, (-8), fun _ => 0), (4, a27, 4, fun _ => 0), (24, a28, 0, fun _ => 0), (34, a29, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a30, 0, fun _ => 0), (25, a31, 0, fun _ => 0), (38, a32, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 8 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 3 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -159 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 1 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 15 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 10 * s ^ 2), (7, b16, 2, fun s => 16 * s ^ 2), (3, b17, 4, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 18 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 4, fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, 0, fun _ => 0), (6, b23, 4, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 10 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -6296 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b26, 0, fun _ => 0), (4, b27, (-4), fun _ => 0), (24, b28, 0, fun _ => 0), (34, b29, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 62 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -10141 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 422488 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 509635 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_7_28 : q 7 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 7 && (q i).val == 28)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 28) = false := beq_false_of_ne (fun e => hne_7_28 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 932123 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 10 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 3449 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m2 (q 10) + m3 (q 32)) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m4 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 21 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 24 := by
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
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (7 * Sx q 6 ^ 2 + 1 * Sx q 3 ^ 2) ≤ 36 := by
    convert chainVal_zero_le_dpList xq sx0 36 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (13 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2) ≤ -29 := by
    convert chainVal_zero_le_dpList xq sx1 (-29) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (10 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ -376 := by
    convert chainVal_zero_le_dpList xq sx2 (-376) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (3 * Sx q 7 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx3 5 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (0) ≤ -3513 := by
    convert chainVal_zero_le_dpList xq sx4 (-3513) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a26 (xq 14) + a27 (xq 4) + a28 (xq 24) + a29 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (8 * Sy q 6 ^ 2 + 3 * Sy q 3 ^ 2) ≤ -159 := by
    convert chainVal_zero_le_dpList yq sy0 (-159) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList yq sy1 15 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (10 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 18 := by
    convert chainVal_zero_le_dpList yq sy2 18 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (10 * Sy q 7 ^ 2) ≤ -6296 := by
    convert chainVal_zero_le_dpList yq sy4 (-6296) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_5 : (b26 (yq 14) + b27 (yq 4) + b28 (yq 24) + b29 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 62 := by
    convert chainVal_zero_le_dpList yq sy5 62 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -10141 := by
    convert chainVal_zero_le_dpList yq sy6 (-10141) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_47, Xf_13, Xf_1, Yf_36, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 0 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10) + m3 (q 32)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 14) + a27 (xq 4) + a28 (xq 24) + a29 (xq 34)) + (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 14) + b27 (yq 4) + b28 (yq 24) + b29 (yq 34)) + (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a27 (xq 4) + b27 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a30 (xq 12) + b30 (yq 12)) + (m4 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a26 (xq 14) + b3 (yq 14) + b11 (yq 14) + b26 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a28 (xq 24) + b28 (yq 24)) + (a31 (xq 25) + b31 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m3 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m9 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a29 (xq 34) + b20 (yq 34) + b24 (yq 34) + b29 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a32 (xq 38) + b6 (yq 38) + b13 (yq 38) + b32 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (10 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 21 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 7 * Sx q 6 ^ 2 + 1 * Sx q 3 ^ 2 + 13 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2 + 10 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 3 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 3 * Sy q 3 ^ 2 + 1 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 10 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 10 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 416 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  dsimp only; rw [obj_eq_grid g q hq]
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
  have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
  have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
  have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
  have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
  have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
  have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
  have hq43 : q 43 = 14 := Fin.ext (by simp [hq, h43])
  have hq21 : q 21 = 34 := Fin.ext (by simp [hq, h21])
  have hq27 : q 27 = 41 := Fin.ext (by simp [hq, h27])
  have hq9 : q 9 = 36 := Fin.ext (by simp [hq, h9])
  by_cases heq_7_28 : q 7 = 28
  · exact L0.bound q heq_7_28 hq9 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47
  ·
    by_cases heq_7_21 : q 7 = 21
    · exact L1.bound q heq_7_21 hq9 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47
    · exact L2.bound q hq9 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_7_21 heq_7_28

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.solve
