import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2: closes g 43 != (0, 1), (4, 0) via 11 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2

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
private def U : Fin 49 → ℤ := f49 (f7 (-13847) (-10775) 0 (-5954) (-9168) 0 0) (f7 77440 1 64000 (-5551) 133952 0 1) (f7 0 1 (-9751) 135616 (-9333) 137280 122304) (f7 1 (-7276) 231552 (-7268) 5566 (-165) 130624) (f7 (-13847) 163904 (-13847) (-7649) 1 (-3661) 7320) (f7 233856 (-13847) (-1519) 3035 157248 (-13847) 236160) (f7 (-13847) 100480 142272 2551 (-13847) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 72135 64073 0 0 0) (f7 0 56479 36430 31035 36581 57353 0) (f7 71564 36430 20119 16983 20119 36678 72841) (f7 63792 30470 16983 13847 16983 31096 64713) (f7 71280 36255 20119 16983 20119 36503 73264) (f7 0 0 36351 30487 36503 56552 0) (f7 0 0 72603 63526 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 9472 8192 0 0 0) (f7 0 7936 7168 5888 5120 4864 0) (f7 6912 5632 4864 4096 3328 3072 3328) (f7 (-4181) 3840 3072 2816 2048 1792 1447) (f7 3328 2560 1792 1536 1280 1024 1280) (f7 0 0 1024 768 512 256 0) (f7 0 0 256 512 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 8192 6912 0 0 0) (f7 0 7168 5888 4608 3840 (-3417) 0) (f7 6144 4864 4096 2816 (-15405) (-9430) 2048) (f7 3840 3072 2304 1536 768 (-12744) 768) (f7 2048 1280 (-22268) 768 0 (-9767) 0) (f7 0 0 (-256) 0 (-256) (-512) 0) (f7 0 0 (-1024) (-768) 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-86) 294 0 0 0) (f7 0 713 (-427) (-806) (-465) (-86) 0) (f7 0 (-293) (-806) (-1186) (-845) (-465) 674) (f7 380 (-47) (-1186) (-1566) (-1186) (-2253) 1054) (f7 0 (-380) (-806) (-9448) (-5398) 333 2193) (f7 0 0 333 (-47) 333 1472 0) (f7 0 0 (-1195) 1852 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 333 0 0 0) (f7 0 1519 380 (-47) (-427) (-47) 0) (f7 798 1139 (-4475) (-380) (-47) 333 1472) (f7 418 39 (-380) (-760) (-380) 713 1852) (f7 39 (-341) 0 (-9409) 0 1139 2991) (f7 0 0 418 760 1139 2279 0) (f7 0 0 1558 1937 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 27216 22992 0 0 0) (f7 0 30288 25296 21072 17616 14928 0) (f7 34896 29136 24144 19920 16464 13776 11856) (f7 34512 28752 23760 19536 16080 13392 11472) (f7 34896 29136 24144 19920 16464 13776 11856) (f7 0 0 25296 21072 17616 14928 0) (f7 0 0 27216 22992 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 26629 30213 0 0 0) (f7 0 21509 24069 27653 32261 37893 0) (f7 18437 19973 22533 26117 30725 36357 43013) (f7 17925 19461 22021 25605 30213 35845 42501) (f7 18437 19973 22533 26117 30725 36357 43013) (f7 0 0 24069 27653 32261 37893 0) (f7 0 0 26629 30213 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 (-4652) (-4644) 0 0 0) (f7 0 8704 (-13171) (-15829) 4096 (-4772) 0) (f7 (-1265) (-11635) 3584 (-28210) 1536 1024 181) (f7 8192 4608 2048 (-33202) (-26674) 512 (-331)) (f7 6656 4096 (-20220) 0 (-512) 0 181) (f7 0 0 2048 512 0 1205 0) (f7 0 0 2560 2048 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 37756 35890 0 0 0) (f7 0 20729 13834 32636 21750 29234 0) (f7 37756 34172 3712 30076 29234 27698 27186) (f7 25895 32636 30076 (-6528) 28028 27186 26674) (f7 29095 18104 29564 0 27516 27698 27186) (f7 0 0 29052 28540 28028 29234 0) (f7 0 0 29564 28722 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-10544) (-1096) 0 0 0) (f7 0 (-5255) (-758) (-72) (-910) 17 0) (f7 (-9973) (-758) 266 (-2048) 0 (-1007) (-11250)) (f7 (-7385) 266 0 4024 (-2048) (-72) (-8306)) (f7 (-9689) (-584) 0 0 0 (-832) (-1856)) (f7 0 0 (-680) 192 (-832) (-943) 0) (f7 0 0 (-11012) (-7118) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 1856 69 0 0 0) (f7 0 943 832 (-192) 680 1608 0) (f7 1856 832 (-3017) (-6601) (-3017) 584 1608) (f7 350 72 (-6601) (-10185) (-3000) (-554) (-571)) (f7 (-418) 1007 (-3017) (-6601) (-3017) 758 1782) (f7 0 0 910 72 758 1782 0) (f7 0 0 1934 1096 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-5780) 0 0 0) (f7 0 (-1048) 104 374 (-48) 0 0) (f7 (-7831) 104 1256 1526 1007 (-145) 0) (f7 104 1256 0 0 0 640 (-512)) (f7 0 279 94 0 94 30 (-1122)) (f7 0 0 182 922 30 (-3699) 0) (f7 0 0 922 (-5232) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-855) 230 0 0 0) (f7 0 1122 (-30) (-1611) (-182) 873 0) (f7 1122 (-30) (-4647) (-8487) (-94) (-279) 0) (f7 512 (-1046) (-8487) (-12327) (-8487) (-1672) (-104)) (f7 0 145 (-4647) (-8487) (-4647) (-104) 1048) (f7 0 0 48 (-374) (-104) 1048 0) (f7 0 0 1200 778 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 10586 10620 0 0 0) (f7 0 10653 10620 10653 10753 10919 0) (f7 10853 10753 10719 10753 10853 11019 11252) (f7 11019 10919 10886 10919 11019 11185 11418) (f7 11252 11152 11119 11152 11252 11418 11651) (f7 0 0 11418 11451 11551 11718 0) (f7 0 0 11784 11818 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-5338) (-1358) 0 0 0) (f7 0 (-801) 607 50 455 (-2461) 0) (f7 (-4768) 607 2015 (-3754) 2015 358 (-1050)) (f7 (-128) 1280 0 7647 607 358 (-1050)) (f7 0 1408 (-938) 607 (-938) 533 (-875)) (f7 0 0 1408 640 533 (-875) 0) (f7 0 0 640 (-2681) 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 875 768 0 0 0) (f7 0 875 (-1540) (-2015) (-1408) 0 0) (f7 875 (-607) (-7694) (-6239) (-7694) (-1408) 0) (f7 1050 (-2015) (-12046) 801 (-12046) (-3695) 128) (f7 1050 (-1365) (-7694) (-6239) (-4831) (-1614) (-935)) (f7 0 0 (-607) (-3086) (-607) 801 0) (f7 0 0 953 1358 0 0 0)
private def a0 : Fin 7 → ℤ := f7 4599 4471 4599 4983 4180 6519 7671
private def a1 : Fin 7 → ℤ := f7 (-4471) (-4471) (-4471) (-4471) (-4471) (-4471) (-4471)
private def a2 : Fin 7 → ℤ := f7 253 253 0 253 253 (-504) 253
private def a3 : Fin 7 → ℤ := f7 0 0 0 (-882) 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-253) (-253) (-1265) (-253) (-253) (-253) (-253)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 4608 3200 834 1152 512 128 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 4 0 (-4) 8 4 0 13
private def a8 : Fin 7 → ℤ := f7 4 0 (-4) 8 4 0 13
private def a9 : Fin 7 → ℤ := f7 (-8) (-8) (-8) (-8) (-8) (-8) (-8)
private def a10 : Fin 7 → ℤ := f7 (-170) 0 0 0 (-4) (-4) (-8)
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 (-497) (-612) (-633) (-689) (-770) (-689) (-804)
private def b8 : Fin 7 → ℤ := f7 136 21 0 (-55) (-216) (-55) (-170)
private def b9 : Fin 7 → ℤ := f7 (-12656) (-5229) (-5272) (-5272) (-5272) (-5400) (-5400)
private def b10 : Fin 7 → ℤ := f7 170 128 42 42 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 (-128) (-128) (-3552) (-227) (-242) (-298)
private def b12 : Fin 7 → ℤ := f7 5272 5229 5172 5229 5101 5101 5101
private def b13 : Fin 7 → ℤ := f7 170 42 (-86) 42 (-86) 0 (-86)
private def a14 : Fin 7 → ℤ := f7 (-512) (-384) 0 128 512 640 1024
private def a15 : Fin 7 → ℤ := f7 (-15268) (-1280) (-896) (-768) (-384) (-3384) 128
private def a16 : Fin 7 → ℤ := f7 (-3505) (-384) 0 128 512 (-306) 1024
private def b14 : Fin 7 → ℤ := f7 15589 15973 16357 16410 16794 17178 17562
private def b15 : Fin 7 → ℤ := f7 (-1589) (-1205) (-821) (-437) (-6842) 0 384
private def b16 : Fin 7 → ℤ := f7 181 565 949 1259 1387 1771 2155
private def a17 : Fin 7 → ℤ := f7 (-14056) (-14056) (-14056) (-14056) (-14056) (-14056) (-14056)
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 (-3344) 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 16 56 (-40) 0 (-97) (-192) (-153)
private def b18 : Fin 7 → ℤ := f7 (-21055) 208 113 16 56 (-40) 0
private def b19 : Fin 7 → ℤ := f7 400 305 208 249 152 192 95
private def b20 : Fin 7 → ℤ := f7 56 153 56 97 0 (-95) (-386)
private def a21 : Fin 7 → ℤ := f7 345 (-4145) 423 423 0 0 39
private def a22 : Fin 7 → ℤ := f7 6787 6787 6787 6826 6865 6865 2946
private def a23 : Fin 7 → ℤ := f7 384 0 0 0 0 39 78
private def a24 : Fin 7 → ℤ := f7 (-11754) (-7366) (-7463) (-7327) (-7288) (-7288) (-8440)
private def b21 : Fin 7 → ℤ := f7 0 (-14734) 0 0 (-7549) 0 0
private def b22 : Fin 7 → ℤ := f7 (-4162) 0 0 0 (-95) 0 (-4914)
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 1525 0 715 544 700 719 875
private def a26 : Fin 7 → ℤ := f7 (-6084) (-1525) (-982) (-963) (-807) (-978) (-1618)
private def a27 : Fin 7 → ℤ := f7 92 (-548) (-828) (-562) (-543) 0 640
private def b25 : Fin 7 → ℤ := f7 1988 965 873 390 (-4774) (-176) 1912
private def b26 : Fin 7 → ℤ := f7 (-1317) (-1172) (-873) (-1174) (-1025) (-1665) (-2538)
private def b27 : Fin 7 → ℤ := f7 1432 792 40 301 (-2415) 298 444
private def a28 : Fin 7 → ℤ := f7 (-8157) (-5667) 0 142 285 427 (-8625)
private def a29 : Fin 7 → ℤ := f7 (-142) 0 142 285 427 569 711
private def a30 : Fin 7 → ℤ := f7 (-711) (-569) (-427) (-285) (-142) 0 142
private def a31 : Fin 7 → ℤ := f7 (-285) (-142) 0 142 285 313 569
private def b28 : Fin 7 → ℤ := f7 239 0 (-239) (-346) (-581) (-688) (-927)
private def b29 : Fin 7 → ℤ := f7 281 174 0 (-107) (-213) (-452) (-691)
private def b30 : Fin 7 → ℤ := f7 (-1050) (-1156) (-1392) (-1437) (-1544) (-1783) (-2022)
private def b31 : Fin 7 → ℤ := f7 1996 1063 1518 1411 1305 1049 1024
private def a32 : Fin 7 → ℤ := f7 (-416) (-94) (-322) 0 (-147) 279 132
private def a33 : Fin 7 → ℤ := f7 (-322) 0 (-229) 94 (-54) 373 225
private def a34 : Fin 7 → ℤ := f7 (-319) (-466) (-657) (-373) (-50) (-94) 229
private def b32 : Fin 7 → ℤ := f7 (-14832) (-8710) (-8906) (-9006) (-8917) (-9156) (-9213)
private def b33 : Fin 7 → ℤ := f7 (-6667) (-6236) (-6476) (-6533) (-6729) (-6683) (-6740)
private def b34 : Fin 7 → ℤ := f7 768 815 618 561 (-207) 411 311
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a29 (xIdx s) + b29 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => a26 (xIdx s) + b26 (yIdx s)
  | 12 => a32 (xIdx s) + b32 (yIdx s)
  | 13 => m4 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 15 => m0 s + m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a25 (xIdx s) + b25 (yIdx s)
  | 22 => m13 s
  | 24 => a30 (xIdx s) + b30 (yIdx s)
  | 25 => a33 (xIdx s) + b33 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m1 s + m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a27 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b27 (yIdx s)
  | 33 => m9 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a31 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b31 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a34 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b34 (yIdx s)
  | 45 => m14 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 36 && s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 46 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((-10 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 94 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ -13 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 96 * ((0 + X s0) ^ 2 + (-10 + Y s0) ^ 2) ≤ 9936 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 128 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 17413 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 128 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 28722 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 8 * ((6 + X s0) ^ 2 + (2 + Y s0) ^ 2) ≤ 10634 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 32 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 1 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 640 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-4), fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -14056 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 0, fun _ => 0), (6, a22, (-4), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun s => 96 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a25, 6, fun _ => 0), (10, a26, 0, fun _ => 0), (32, a27, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a28, 0, fun _ => 0), (4, a29, 4, fun _ => 0), (24, a30, 0, fun _ => 0), (34, a31, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a32, 0, fun _ => 0), (25, a33, 0, fun _ => 0), (38, a34, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -93 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 32 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 1 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -554 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 17179 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, (-4), fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 24 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 306 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-10), fun _ => 0), (6, b22, 6, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 2, fun s => 97 * s ^ 2), (10, b26, 0, fun _ => 0), (32, b27, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 7 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b28, 8, fun _ => 0), (4, b29, (-4), fun _ => 0), (24, b30, 0, fun _ => 0), (34, b31, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b32, 0, fun _ => 0), (25, b33, 0, fun _ => 0), (38, b34, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -14831 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2169367 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1437249 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 4) (hq9 : q 9 = 36) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 46) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3606616 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_4, Xf_48, Xf_7, Xf_0, Yf_4, Yf_48, Yf_7, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 94 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -13 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : m4 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 9936 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_1, Xf_42, Yf_1, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 17413 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 28722 := by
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
  have h2d_22 : m12 (q 21) - 8 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 10634 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_46, Yf_46]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (32 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (1 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (32 * Sx q 4 ^ 2) ≤ 640 := by
    convert chainVal_zero_le_dpList xq sx2 640 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_4, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_46, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ -14056 := by
    convert chainVal_zero_le_dpList xq sx3 (-14056) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_5 : (a25 (xq 21) + a26 (xq 10) + a27 (xq 32)) - (160 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_46]; ring
  have hcx_6 : (a28 (xq 14) + a29 (xq 4) + a30 (xq 24) + a31 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a32 (xq 12) + a33 (xq 25) + a34 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -93 := by
    convert chainVal_zero_le_dpList xq sx7 (-93) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ -554 := by
    convert chainVal_zero_le_dpList yq sy1 (-554) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (32 * Sy q 4 ^ 2) ≤ 17179 := by
    convert chainVal_zero_le_dpList yq sy2 17179 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_4, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_46, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (24 * Sy q 7 ^ 2) ≤ 306 := by
    convert chainVal_zero_le_dpList yq sy3 306 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) - (97 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy5 7 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_46]; ring
  have hcy_6 : (b28 (yq 14) + b29 (yq 4) + b30 (yq 24) + b31 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b32 (yq 12) + b33 (yq 25) + b34 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -14831 := by
    convert chainVal_zero_le_dpList yq sy7 (-14831) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 21) + a26 (xq 10) + a27 (xq 32)) + (a28 (xq 14) + a29 (xq 4) + a30 (xq 24) + a31 (xq 34)) + (a32 (xq 12) + a33 (xq 25) + a34 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) + (b28 (yq 14) + b29 (yq 4) + b30 (yq 24) + b31 (yq 34)) + (b32 (yq 12) + b33 (yq 25) + b34 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a29 (xq 4) + b29 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (a26 (xq 10) + b26 (yq 10)) + 0 + (a32 (xq 12) + b32 (yq 12)) + (m4 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a28 (xq 14) + b3 (yq 14) + b11 (yq 14) + b28 (yq 14)) + (m0 (q 15) + m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a25 (xq 21) + b25 (yq 21)) + (m13 (q 22)) + 0 + (a30 (xq 24) + b30 (yq 24)) + (a33 (xq 25) + b33 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a27 (xq 32) + b5 (yq 32) + b12 (yq 32) + b27 (yq 32)) + (m9 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a31 (xq 34) + b19 (yq 34) + b23 (yq 34) + b31 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a34 (xq 38) + b6 (yq 38) + b13 (yq 38) + b34 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 94 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 8 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 1 * Sx q 9 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 7 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 1 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 32 * Sy q 4 ^ 2 + 24 * Sy q 7 ^ 2 + 97 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1664 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-13345) (-7201) (-20213) 2043 0 0 1) (f7 154880 1 144000 1 267904 17709 1) (f7 0 1 (-5698) 271232 (-3138) 274560 244608) (f7 0 (-1224) 463104 (-1447) 12611 25523 261248) (f7 (-13345) 327808 (-13345) 46776 25019 8793 31923) (f7 467712 (-13345) 11353 0 314496 (-13345) 472320) (f7 (-13345) 200960 284544 20981 (-13345) 518400 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 130838 114315 0 0 0) (f7 0 98738 57928 46781 58407 99595 0) (f7 129325 58246 25889 19617 25889 58407 130827) (f7 113325 46369 19617 13345 19617 47015 114571) (f7 128813 57539 25889 19617 25889 58017 133192) (f7 0 98349 57539 46369 58017 98827 0) (f7 0 0 135558 0 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 41617 41617 0 0 0) (f7 0 41617 41617 41617 41617 41617 0) (f7 41617 41617 41617 41617 41617 41617 41617) (f7 41617 41617 41617 41617 41617 41617 41617) (f7 41617 41617 41617 41617 41617 41617 41617) (f7 0 41617 41617 41617 41617 41617 0) (f7 0 0 41617 0 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 13824 13312 0 0 0) (f7 0 9728 8192 7680 7168 (-10496) 0) (f7 7680 5120 3584 3072 (-45590) 2048 1536) (f7 4096 1536 0 (-512) 0 (-512) (-1024)) (f7 1536 (-20986) (-2560) (-3072) (-42201) (-2048) (-2560)) (f7 0 (-5348) (-4096) (-4608) (-4096) (-3584) 0) (f7 0 0 (-4608) 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 22528 22016 0 0 0) (f7 0 18432 16896 16384 14848 (-2816) 0) (f7 16384 13824 12288 11776 11264 9728 9216) (f7 12800 10240 (-47894) 8192 8704 7168 6656) (f7 9216 7680 (-35033) 5632 (-32473) 5632 5120) (f7 0 5120 4608 4096 4608 5120 0) (f7 0 0 3072 0 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-640) (-1280) 0 0 0) (f7 0 1920 0 (-714) (-1354) (-714) 0) (f7 640 0 (-1920) (-2560) (-10665) (-1354) 566) (f7 0 (-640) (-2560) (-3200) (-2560) (-714) 1206) (f7 566 (-1120) (-1920) (-2560) (-1920) 0 3126) (f7 0 566 (-74) (-640) 0 1920 0) (f7 0 0 1846 0 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 1994 1354 0 0 0) (f7 0 4480 2560 (-2098) 1280 1920 0) (f7 3274 699 640 (-17504) 640 1280 3200) (f7 2634 1920 0 (-640) (-17323) (-2224) 3840) (f7 3200 2560 640 0 (-8287) 2560 (-1926)) (f7 0 3200 2560 1920 2560 4480 0) (f7 0 0 4480 0 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 34560 26112 0 0 0) (f7 0 40704 30720 22272 15360 9984 0) (f7 49920 38400 28416 19968 13056 7680 3840) (f7 49152 37632 27648 19200 12288 6912 3072) (f7 49920 38400 28416 19968 13056 7680 3840) (f7 0 40704 30720 22272 15360 9984 0) (f7 0 0 34560 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 49720 56888 0 0 0) (f7 0 39480 44600 51768 60984 72248 0) (f7 33336 36408 41528 48696 57912 69176 82488) (f7 32312 35384 40504 47672 56888 68152 81464) (f7 33336 36408 41528 48696 57912 69176 82488) (f7 0 39480 44600 51768 60984 72248 0) (f7 0 0 49720 0 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 73901 71608 0 0 0) (f7 0 72632 29946 64440 63416 60344 0) (f7 72632 33213 62392 (-1887) 58296 33052 54200) (f7 59258 29857 1697 (-10847) 55224 56248 53176) (f7 64440 59320 56248 55224 54200 55224 54200) (f7 0 58296 55224 33759 55224 56248 0) (f7 0 0 56248 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 18432 15360 0 0 0) (f7 0 16384 11264 8192 7168 6144 0) (f7 (-2081) (-22010) 6144 (-57110) (-45078) (-21148) 0) (f7 (-1313) 8192 3072 (-66070) (-1024) 0 (-1024)) (f7 10240 5120 2048 (-1024) (-2048) (-1024) 0) (f7 0 1308 1024 (-21465) (-1024) 0 0) (f7 0 0 2048 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 1658 (-868) 0 0 0) (f7 0 (-2438) (-390) 1180 (-868) (-378) 0) (f7 (-19946) (-390) 1658 3228 1180 (-868) (-21448)) (f7 (-14314) 1658 0 (-7647) 3228 156 (-1892)) (f7 (-19434) 0 2048 (-3551) 1569 (-479) (-23814)) (f7 0 868 0 1569 (-479) (-10184) 0) (f7 0 0 1569 0 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 2527 479 0 0 0) (f7 0 2527 479 (-1814) 0 (-868) 0) (f7 2527 479 (-1569) (-14970) (-2048) 0 (-5220)) (f7 1892 (-1402) (-3228) (-1180) 0 (-1658) 390) (f7 2916 868 (-1180) (-3228) (-1658) 390 2438) (f7 0 378 868 (-1180) 390 2438 0) (f7 0 0 2916 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 1914 (-868) 0 0 0) (f7 0 (-8559) (-390) (-122) (-868) (-9416) 0) (f7 1914 (-390) 1914 (-5599) 1436 (-868) (-18888)) (f7 (-390) 289 (-5599) (-10207) (-5599) (-356) (-890)) (f7 (-16874) 0 2304 (-5599) (-991) (-479) (-21254)) (f7 0 (-8170) 0 289 (-479) (-1525) 0) (f7 0 0 (-23619) 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 2783 (-100) 0 0 0) (f7 0 1525 479 (-289) 0 668 0) (f7 2783 479 (-9338) 0 (-9338) 0 2304) (f7 890 (-1914) (-17018) 2304 (-17018) (-289) 390) (f7 (-646) 868 (-9338) (-17018) (-9338) 390 (-1914)) (f7 0 3172 868 122 390 2694 0) (f7 0 0 3172 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 37123 37454 0 0 0) (f7 0 37785 37454 37785 38778 40434 0) (f7 39772 38778 38447 38778 39772 41427 43745) (f7 41427 40434 40103 40434 41427 43083 45401) (f7 43745 42752 42421 42752 43745 45401 47719) (f7 0 45732 45401 45732 46726 48381 0) (f7 0 0 49043 0 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 5632 8448 0 0 0) (f7 0 (-2282) 2816 5632 2337 (-3139) 0) (f7 0 2816 5632 2816 0 2337 33) (f7 (-4964) 3584 (-6489) 0 (-6489) 1825 (-991)) (f7 2048 3584 (-857) (-6489) (-857) 2727 545) (f7 0 768 3584 3328 2727 (-89) 0) (f7 0 0 (-15293) 0 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-2059) (-512) 0 0 0) (f7 0 89 (-2727) (-3328) (-4508) (-768) 0) (f7 (-545) (-2727) (-16918) (-25622) (-16918) (-4508) (-2048)) (f7 991 (-1825) (-25622) (-34326) (-25622) (-3584) (-768)) (f7 (-33) (-3640) 0 (-25622) (-16918) (-2816) 0) (f7 0 479 (-3640) (-5632) (-2816) 0 0) (f7 0 0 (-6778) 0 0 0 0)
private def a0 : Fin 7 → ℤ := f7 256 0 256 1024 (-2109) 4096 6400
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 13501 13501 12759 13501 13501 13501 13501
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-13501) (-13501) (-13501) (-13501) (-14547) (-13501) (-13501)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 5094 2278 (-26) 842 (-4764) 256 0
private def b1 : Fin 7 → ℤ := f7 (-1046) (-1046) (-1046) (-1046) (-1046) (-1046) (-1046)
private def b2 : Fin 7 → ℤ := f7 1046 1046 0 1046 378 1046 1046
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 161 108 54 0 (-54) 74 (-8825)
private def a8 : Fin 7 → ℤ := f7 54 0 (-54) (-108) (-161) (-33) (-87)
private def a9 : Fin 7 → ℤ := f7 (-74) (-74) 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 (-74) 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 128 0 128 0 128 0
private def b8 : Fin 7 → ℤ := f7 0 128 0 128 0 128 0
private def b9 : Fin 7 → ℤ := f7 16106 16362 16106 16362 16106 15850 0
private def b10 : Fin 7 → ℤ := f7 (-17308) (-17475) (-17731) (-17564) (-17820) (-17564) (-17820)
private def b11 : Fin 7 → ℤ := f7 946 690 434 178 345 89 345
private def b12 : Fin 7 → ℤ := f7 601 345 89 256 0 256 0
private def b13 : Fin 7 → ℤ := f7 256 0 (-790) 0 (-256) (-89) (-345)
private def a14 : Fin 7 → ℤ := f7 (-30659) (-963) (-707) (-451) 0 256 707
private def a15 : Fin 7 → ℤ := f7 (-1670) (-1219) (-963) (-707) (-256) 0 451
private def a16 : Fin 7 → ℤ := f7 (-707) (-451) 0 256 707 (-61) (-829)
private def b14 : Fin 7 → ℤ := f7 (-9188) (-3072) (-2304) (-1536) (-768) 0 768
private def b15 : Fin 7 → ℤ := f7 (-3840) (-3072) (-2304) (-1536) (-768) 0 768
private def b16 : Fin 7 → ℤ := f7 1024 1792 2560 1313 4096 4864 5632
private def a17 : Fin 7 → ℤ := f7 (-10229) (-913) (-913) (-1002) (-523) (-523) (-20302)
private def a18 : Fin 7 → ℤ := f7 0 (-991) 0 0 (-2365) (-223) (-223)
private def a19 : Fin 7 → ℤ := f7 0 (-223) (-223) (-223) (-223) (-223) (-223)
private def a20 : Fin 7 → ℤ := f7 (-390) (-167) (-167) 223 223 223 0
private def b17 : Fin 7 → ℤ := f7 (-7491) (-7491) (-7491) (-7969) (-7969) (-7969) (-8448)
private def b18 : Fin 7 → ℤ := f7 8927 8448 (-22762) 8448 7969 0 7969
private def b19 : Fin 7 → ℤ := f7 0 (-479) (-479) (-479) (-957) (-957) (-957)
private def b20 : Fin 7 → ℤ := f7 (-8715) 479 479 0 0 0 (-1436)
private def a21 : Fin 7 → ℤ := f7 27603 27603 27603 27603 27603 27603 27603
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 (-423) 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 (-9094) 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 8715 8715 8715 8715 8715 8715
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 (-1280) (-2538) (-2538) (-2148) (-2148) (-2148)
private def a26 : Fin 7 → ℤ := f7 2148 868 2148 2148 2538 1280 0
private def a27 : Fin 7 → ℤ := f7 0 (-1514) (-2660) (-2148) (-2148) (-868) (-2148)
private def b25 : Fin 7 → ℤ := f7 3681 949 2279 1447 2513 (-2557) 12385
private def b26 : Fin 7 → ℤ := f7 (-4230) (-2950) (-1837) (-2081) (-2315) (-3595) (-5376)
private def b27 : Fin 7 → ℤ := f7 2596 1316 (-1066) (-198) (-4472) 671 1951
private def a28 : Fin 7 → ℤ := f7 (-512) (-10652) 0 (-1024) 512 (-10262) 1024
private def a29 : Fin 7 → ℤ := f7 (-16395) (-3261) (-3261) (-2749) (-2749) (-2237) (-26490)
private def a30 : Fin 7 → ℤ := f7 (-2560) (-2048) (-2048) (-1536) (-1536) (-1024) (-1024)
private def a31 : Fin 7 → ℤ := f7 512 512 1024 1024 1536 1536 2048
private def b28 : Fin 7 → ℤ := f7 16874 16128 0 16228 15649 15482 15750
private def b29 : Fin 7 → ℤ := f7 (-367) (-100) (-267) 0 (-746) (-746) (-479)
private def b30 : Fin 7 → ℤ := f7 (-12422) 134 (-33) 234 0 (-512) (-245)
private def b31 : Fin 7 → ℤ := f7 512 0 (-234) 33 (-479) 33 (-33)
private def a32 : Fin 7 → ℤ := f7 228 45 (-139) (-323) (-412) 456 273
private def a33 : Fin 7 → ℤ := f7 89 0 (-184) (-367) (-551) 412 228
private def a34 : Fin 7 → ℤ := f7 0 (-89) (-1480) (-456) (-968) 323 (-1213)
private def b32 : Fin 7 → ℤ := f7 (-20502) (-20235) (-21281) (-21014) (-21426) (-20736) (-20469)
private def b33 : Fin 7 → ℤ := f7 0 267 (-779) (-1191) (-924) (-234) (-646)
private def b34 : Fin 7 → ℤ := f7 21660 21248 19712 20469 20736 20747 21014
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a29 (xIdx s) + b29 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => a26 (xIdx s) + b26 (yIdx s)
  | 12 => a32 (xIdx s) + b32 (yIdx s)
  | 13 => m5 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 15 => m1 s + m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 21 => m13 s + a25 (xIdx s) + b25 (yIdx s)
  | 22 => m14 s
  | 24 => a30 (xIdx s) + b30 (yIdx s)
  | 25 => a33 (xIdx s) + b33 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m2 s + m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a27 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b27 (yIdx s)
  | 33 => m10 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a31 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b31 (yIdx s)
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a34 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b34 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 45 && s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 46 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 0 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 41617 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 128 * ((-10 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 160 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 1280 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 192 * ((0 + X s0) ^ 2 + (-10 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 256 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 31288 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 54200 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 82 * ((6 + X s0) ^ 2 + (2 + Y s0) ^ 2) ≤ 37235 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 64 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 32 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, 0, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 451 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-4), fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 55 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -520 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 0, fun _ => 0), (6, a22, (-4), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 27603 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a25, 6, fun _ => 0), (10, a26, 0, fun _ => 0), (32, a27, 0, fun s => 320 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a28, 0, fun _ => 0), (4, a29, 6, fun _ => 0), (24, a30, 0, fun _ => 0), (34, a31, 0, fun s => 128 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -3773 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a32, 0, fun _ => 0), (25, a33, 0, fun _ => 0), (38, a34, 0, fun s => 384 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 64 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 32 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 64 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 8, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, (-4), fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 119 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 4 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-10), fun _ => 0), (6, b22, 6, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 8715 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 2, fun s => 237 * s ^ 2), (10, b26, 0, fun _ => 0), (32, b27, 0, fun s => 320 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 3 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b28, 8, fun _ => 0), (4, b29, 0, fun _ => 0), (24, b30, 0, fun _ => 0), (34, b31, 0, fun s => 128 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 16875 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b32, 0, fun _ => 0), (25, b33, 0, fun _ => 0), (38, b34, 0, fun s => 384 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 4738177 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2372276 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 4) (hq9 : q 9 = 45) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 46) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7110453 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 41617 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 128 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_4, Xf_48, Xf_7, Xf_0, Yf_4, Yf_48, Yf_7, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 160 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 1280 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : m5 (q 13) - 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_1, Xf_42, Yf_1, Yf_42]; linarith
  have h2d_15 : m6 (q 14) - 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 31288 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 256 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 54200 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m13 (q 21) - 82 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 37235 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_46, Yf_46]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (64 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (32 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (64 * Sx q 4 ^ 2) ≤ 451 := by
    convert chainVal_zero_le_dpList xq sx2 451 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_4, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_46, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (55 * Sx q 7 ^ 2) ≤ -520 := by
    convert chainVal_zero_le_dpList xq sx3 (-520) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 27603 := by
    convert chainVal_zero_le_dpList xq sx4 27603 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a25 (xq 21) + a26 (xq 10) + a27 (xq 32)) - (320 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_46]; ring
  have hcx_6 : (a28 (xq 14) + a29 (xq 4) + a30 (xq 24) + a31 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ -3773 := by
    convert chainVal_zero_le_dpList xq sx6 (-3773) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_45, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a32 (xq 12) + a33 (xq 25) + a34 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (64 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (32 * Sy q 9 ^ 2 + 64 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (64 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_4, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_46, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (119 * Sy q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy3 4 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (0) ≤ 8715 := by
    convert chainVal_zero_le_dpList yq sy4 8715 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) - (237 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy5 3 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_46]; ring
  have hcy_6 : (b28 (yq 14) + b29 (yq 4) + b30 (yq 24) + b31 (yq 34)) - (128 * Sy q 5 ^ 2) ≤ 16875 := by
    convert chainVal_zero_le_dpList yq sy6 16875 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_45, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b32 (yq 12) + b33 (yq 25) + b34 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 64 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_45, Xf_41, Xf_5, Xf_7, Yf_45, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 13)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 21) + a26 (xq 10) + a27 (xq 32)) + (a28 (xq 14) + a29 (xq 4) + a30 (xq 24) + a31 (xq 34)) + (a32 (xq 12) + a33 (xq 25) + a34 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) + (b28 (yq 14) + b29 (yq 4) + b30 (yq 24) + b31 (yq 34)) + (b32 (yq 12) + b33 (yq 25) + b34 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a29 (xq 4) + b29 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (a26 (xq 10) + b26 (yq 10)) + 0 + (a32 (xq 12) + b32 (yq 12)) + (m5 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a28 (xq 14) + b3 (yq 14) + b11 (yq 14) + b28 (yq 14)) + (m1 (q 15) + m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (m13 (q 21) + a25 (xq 21) + b25 (yq 21)) + (m14 (q 22)) + 0 + (a30 (xq 24) + b30 (yq 24)) + (a33 (xq 25) + b33 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a27 (xq 32) + b5 (yq 32) + b12 (yq 32) + b27 (yq 32)) + (m10 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a31 (xq 34) + b19 (yq 34) + b23 (yq 34) + b31 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a34 (xq 38) + b6 (yq 38) + b13 (yq 38) + b34 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 128 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 160 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 256 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 82 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 64 * Sx q 6 ^ 2 + 32 * Sx q 9 ^ 2 + 64 * Sx q 4 ^ 2 + 55 * Sx q 7 ^ 2 + 320 * Sx q 11 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 64 * Sy q 6 ^ 2 + 32 * Sy q 9 ^ 2 + 64 * Sy q 3 ^ 2 + 64 * Sy q 4 ^ 2 + 119 * Sy q 7 ^ 2 + 237 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 4864 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-6669) (-5133) 7259 (-2159) (-638) 0 0) (f7 38720 170 1 1 66976 0 0) (f7 0 0 (-4828) 67808 (-4075) 68640 61152) (f7 0 (-3636) 115776 (-4676) 288 1 65312) (f7 (-6669) 81952 (-6669) 1 1 (-4876) 5338) (f7 116928 (-6669) (-644) 1 78624 (-6669) 118080) (f7 (-6669) 50240 71136 1956 (-6669) 129600 (-3355))
private def V : Fin 49 → ℤ := f49 (f7 0 0 35835 31843 0 0 0) (f7 0 28020 17949 15093 17948 28061 0) (f7 35924 18029 9805 8237 9805 17859 35838) (f7 31765 15024 8237 6669 8237 15069 31741) (f7 35855 17901 9805 8237 9805 17789 36445) (f7 0 27950 17812 14955 17811 27860 0) (f7 0 0 36342 31638 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 3840 3200 0 0 0) (f7 0 3328 2688 2048 0 1536 0) (f7 2816 2176 1792 1152 768 (-3471) 768) (f7 1920 0 896 0 128 0 128) (f7 1024 (-4383) 256 128 (-256) (-3529) (-256)) (f7 0 (-320) (-4862) (-6069) (-384) (-512) 0) (f7 0 0 (-512) (-384) 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 4736 4096 0 0 0) (f7 0 4224 3584 2944 2560 2432 0) (f7 3712 3072 2688 2048 1664 1536 1664) (f7 2816 (-5442) 1792 1408 1024 896 1024) (f7 1920 1536 1152 (-12054) 640 512 640) (f7 0 896 768 (-5173) (-2527) 384 0) (f7 0 0 384 512 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 135 0 0 0 0) (f7 0 135 0 (-135) (-270) (-135) 0) (f7 (-199) 270 135 0 (-135) 0 405) (f7 270 135 0 (-135) 0 135 (-273)) (f7 135 0 (-2893) 0 135 (-448) 946) (f7 0 135 270 405 (-200) 946 0) (f7 0 0 (-1290) 1081 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-441) 0 0 0 0) (f7 0 135 0 (-135) (-270) (-135) 0) (f7 135 0 (-2430) (-270) (-135) 0 405) (f7 270 135 (-4787) (-135) (-4843) 405 810) (f7 135 0 (-135) 0 (-2614) 540 1216) (f7 0 135 0 135 540 946 0) (f7 0 0 405 540 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 4736 5120 0 0 0) (f7 0 3200 3328 3712 4352 5248 0) (f7 2176 2048 2176 2560 3200 4096 5248) (f7 1280 1152 1280 1664 2304 3200 4352) (f7 640 512 640 1024 1664 2560 3712) (f7 0 128 256 640 1280 2176 0) (f7 0 0 128 512 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 8640 6528 0 0 0) (f7 0 10176 7680 5568 3840 2496 0) (f7 12480 9600 7104 4992 3264 1920 960) (f7 12288 9408 6912 4800 3072 1728 768) (f7 12480 9600 7104 4992 3264 1920 960) (f7 0 10176 7680 5568 3840 2496 0) (f7 0 0 8640 6528 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 4608 6400 0 0 0) (f7 0 2048 3328 5120 7424 10240 0) (f7 512 1280 2560 4352 6656 9472 12800) (f7 256 1024 2304 4096 6400 9216 12544) (f7 512 1280 2560 4352 6656 9472 12800) (f7 0 2048 3328 5120 7424 10240 0) (f7 0 0 4608 6400 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 3840 3072 0 0 0) (f7 0 3328 (-5438) 1280 512 (-256) 0) (f7 571 2048 (-12374) 0 (-10937) (-1024) (-1280)) (f7 3072 (-5058) 0 (-16982) (-13433) (-6409) (-1536)) (f7 2304 1024 (-256) (-1024) (-10041) (-1024) (-1280)) (f7 0 768 0 (-768) (-4063) (-256) 0) (f7 0 0 256 0 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 14307 13539 0 0 0) (f7 0 13795 5030 3693 10979 10211 0) (f7 14307 4932 (-1907) (-4531) (-469) 9443 9187) (f7 13539 11747 10467 9699 9443 4059 8931) (f7 12771 6468 10211 9443 9187 6299 9187) (f7 0 11235 10467 9699 9443 10211 0) (f7 0 0 10723 10467 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-5086) 227 0 0 0) (f7 0 (-2455) (-160) 344 (-159) (-582) 0) (f7 329 (-183) 329 (-816) 353 (-70) (-582)) (f7 (-183) 329 0 1513 925 413 (-70)) (f7 329 (-113) 399 994 489 0 0) (f7 0 (-2385) (-23) 482 (-23) (-2295) 0) (f7 0 0 489 (-3482) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 4240 3729 0 0 0) (f7 0 4217 3728 3223 3729 3696 0) (f7 2553 3705 3216 0 3216 3818 3376) (f7 3351 3292 2704 (-1792) 2704 3248 3888) (f7 4287 3775 3216 0 3216 3888 2032) (f7 0 4287 3865 3361 3865 4377 0) (f7 0 0 3990 3478 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-4559) (-3287) 0 0 0) (f7 0 (-2185) (-273) (-138) (-273) (-759) 0) (f7 (-4649) (-296) 280 (-1441) 303 (-183) (-113)) (f7 (-296) (-69) 576 2166 (-1441) (-113) (-3185)) (f7 280 (-226) (-289) 576 (-289) (-55) (-5169)) (f7 0 (-713) (-137) 0 (-136) (-631) 0) (f7 0 0 (-5067) (-194) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 712 194 0 0 0) (f7 0 631 136 0 137 713 0) (f7 (-399) 55 (-2184) (-4104) (-2184) 226 (-280)) (f7 689 (-428) (-4104) 0 (-1590) 0 296) (f7 (-330) 183 (-2184) (-1590) (-1014) 296 872) (f7 0 759 273 138 273 849 0) (f7 0 0 849 714 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 6405 6423 0 0 0) (f7 0 6441 6423 6441 6494 6583 0) (f7 6547 6494 6476 6494 6547 6636 6760) (f7 6636 6583 6565 6583 6636 6725 6849) (f7 6760 6707 6689 6707 6760 6849 6973) (f7 0 6867 6849 6867 6920 7009 0) (f7 0 0 7044 7062 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 447 (-257) 0 0 0) (f7 0 (-576) 567 447 568 (-47) 0) (f7 (-2528) 567 1271 (-1625) (-217) 657 (-47)) (f7 0 704 (-1625) 4224 (-1625) 471 (-233)) (f7 (-2459) 704 (-217) (-1625) 1431 727 439) (f7 0 (-506) 704 806 727 23 0) (f7 0 0 806 (-1218) 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-23) (-102) 0 0 0) (f7 0 (-23) (-727) (-1408) (-1183) 0 0) (f7 (-439) (-727) (-2816) (-6448) (-4272) (-704) (-353)) (f7 233 (-1408) (-3520) (-23) (-3520) (-2048) 0) (f7 47 (-1137) (-4272) (-3520) (-4272) (-704) 0) (f7 0 47 (-1047) (-1408) (-1047) 137 0) (f7 0 0 136 257 0 0 0)
private def a0 : Fin 7 → ℤ := f7 3104 3040 3104 3296 3616 4064 4640
private def a1 : Fin 7 → ℤ := f7 (-6867) (-3040) (-3040) (-3040) (-3040) (-3040) (-3040)
private def a2 : Fin 7 → ℤ := f7 19 19 19 19 19 19 19
private def a3 : Fin 7 → ℤ := f7 0 0 0 (-41) 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-19) (-19) (-254) (-19) (-354) (-19) (-19)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 (-110) 0 0
private def b0 : Fin 7 → ℤ := f7 2175 1472 897 0 132 (-59) (-122)
private def b1 : Fin 7 → ℤ := f7 (-2) (-1) 0 1 2 4 (-3754)
private def b2 : Fin 7 → ℤ := f7 0 1 2 4 (-233) 6 7
private def b3 : Fin 7 → ℤ := f7 0 1 2 4 5 6 7
private def b4 : Fin 7 → ℤ := f7 (-2) (-1) 0 1 2 4 5
private def b5 : Fin 7 → ℤ := f7 (-11) (-10) (-9) (-7) (-6) (-5) (-4)
private def b6 : Fin 7 → ℤ := f7 (-1) 0 1 2 4 5 6
private def a7 : Fin 7 → ℤ := f7 (-66) 71 (-228) (-90) 0 138 275
private def a8 : Fin 7 → ℤ := f7 147 285 (-14) 123 214 351 489
private def a9 : Fin 7 → ℤ := f7 (-228) (-194) (-161) (-194) (-161) (-128) (-3851)
private def a10 : Fin 7 → ℤ := f7 (-100) (-66) (-100) (-66) (-100) (-66) (-100)
private def a11 : Fin 7 → ℤ := f7 (-66) (-78) 0 (-55) 0 (-33) 0
private def a12 : Fin 7 → ℤ := f7 (-33) 0 (-33) 0 (-33) 0 33
private def a13 : Fin 7 → ℤ := f7 (-33) 0 (-33) 0 (-33) 0 33
private def b7 : Fin 7 → ℤ := f7 (-165) 4 2 0 56 225 395
private def b8 : Fin 7 → ℤ := f7 (-170) 0 (-2) (-4) 51 221 390
private def b9 : Fin 7 → ℤ := f7 (-8678) (-8679) (-8678) (-8679) (-8680) (-8682) (-8683)
private def b10 : Fin 7 → ℤ := f7 5 4 (-1016) 1 0 1 0
private def b11 : Fin 7 → ℤ := f7 8684 8683 8677 8675 8674 8673 8672
private def b12 : Fin 7 → ℤ := f7 (-5) (-6) (-7) (-6) (-7) (-9) (-10)
private def b13 : Fin 7 → ℤ := f7 5 4 2 1 0 (-1) 0
private def a14 : Fin 7 → ℤ := f7 3645 8193 10250 10314 10378 10442 10506
private def a15 : Fin 7 → ℤ := f7 (-320) (-2249) (-192) (-128) (-64) 0 64
private def a16 : Fin 7 → ℤ := f7 (-128) (-111) 0 (-99) 128 25 (-295)
private def b14 : Fin 7 → ℤ := f7 (-3161) (-1719) (-192) 0 (-606) (-414) 1114
private def b15 : Fin 7 → ℤ := f7 (-2036) (-2641) (-1114) (-922) (-1527) (-1335) 192
private def b16 : Fin 7 → ℤ := f7 (-695) (-350) (-158) (-405) (-157) (-179) (-1546)
private def a17 : Fin 7 → ℤ := f7 (-170) (-137) (-103) (-68) (-33) 0 (-174)
private def a18 : Fin 7 → ℤ := f7 (-2108) (-2074) 140 174 (-466) 33 (-2615)
private def a19 : Fin 7 → ℤ := f7 (-103) (-277) (-244) (-210) (-177) (-142) (-107)
private def a20 : Fin 7 → ℤ := f7 (-554) (-33) 0 35 70 103 (-417)
private def b17 : Fin 7 → ℤ := f7 2371 2371 2371 2371 2371 2371 2371
private def b18 : Fin 7 → ℤ := f7 0 (-7527) (-5316) 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 5509 5453 5509 2753 1566 5566 5622
private def b22 : Fin 7 → ℤ := f7 (-7859) (-5678) (-5622) (-5678) (-5622) (-5566) (-5621)
private def b23 : Fin 7 → ℤ := f7 (-1) (-56) 0 56 1 57 113
private def b24 : Fin 7 → ℤ := f7 (-112) (-56) 0 (-55) 1 57 (-111)
private def a21 : Fin 7 → ℤ := f7 320 0 (-255) (-193) (-185) (-123) (-114)
private def a22 : Fin 7 → ℤ := f7 (-138) 182 505 513 575 320 0
private def a23 : Fin 7 → ℤ := f7 (-320) (-640) (-1025) (-833) (-825) (-505) (-182)
private def b25 : Fin 7 → ℤ := f7 344 (-413) 0 (-282) (-3162) 1002 2602
private def b26 : Fin 7 → ℤ := f7 (-6646) (-4146) (-3891) (-3883) (-3890) (-4123) (-4443)
private def b27 : Fin 7 → ℤ := f7 3932 3612 3254 3372 3379 3634 3954
private def a24 : Fin 7 → ℤ := f7 (-70) (-70) 0 (-1) 69 69 138
private def a25 : Fin 7 → ℤ := f7 (-6552) (-3403) (-3404) (-3334) (-3334) (-3265) (-3265)
private def a26 : Fin 7 → ℤ := f7 3194 736 1728 2782 3333 3331 3402
private def a27 : Fin 7 → ℤ := f7 (-1) 69 68 138 138 207 (-2876)
private def a28 : Fin 7 → ℤ := f7 (-207) (-207) (-138) (-138) (-197) (-206) 1
private def b28 : Fin 7 → ℤ := f7 0 (-128) (-86) (-172) (-11343) (-217) (-258)
private def b29 : Fin 7 → ℤ := f7 (-256) (-172) (-300) (-172) (-307) (-217) (-3289)
private def b30 : Fin 7 → ℤ := f7 172 44 128 0 84 (-44) (-2)
private def b31 : Fin 7 → ℤ := f7 310 394 266 394 266 350 222
private def b32 : Fin 7 → ℤ := f7 (-177) (-305) (-222) (-350) (-266) (-394) (-266)
private def a29 : Fin 7 → ℤ := f7 (-4322) (-4255) (-4365) (-4298) (-4365) (-4117) (-4184)
private def a30 : Fin 7 → ℤ := f7 (-66) 0 (-110) (-43) (-110) 138 71
private def a31 : Fin 7 → ℤ := f7 1633 1566 1590 1523 1320 1704 1771
private def b33 : Fin 7 → ℤ := f7 (-2987) 154 0 42 0 176 22
private def b34 : Fin 7 → ℤ := f7 (-618) (-404) (-558) (-516) (-558) (-382) (-535)
private def b35 : Fin 7 → ℤ := f7 404 362 404 250 (-798) 384 426
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a25 (xIdx s) + b29 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m4 s + a26 (xIdx s) + b30 (yIdx s)
  | 10 => a22 (xIdx s) + b26 (yIdx s)
  | 12 => a29 (xIdx s) + b33 (yIdx s)
  | 13 => m5 s + a18 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a11 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 15 => m0 s + m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 21 => m13 s + a21 (xIdx s) + b25 (yIdx s)
  | 22 => m14 s
  | 24 => a27 (xIdx s) + b31 (yIdx s)
  | 25 => a30 (xIdx s) + b34 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m1 s + m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a23 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b27 (yIdx s)
  | 33 => m10 s
  | 34 => a19 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b32 (yIdx s)
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 46 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 36)) && (!(i.val == 9 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 32 * ((-10 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 33 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 31 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 32 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 48 * ((0 + X s0) ^ 2 + (-10 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 64 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 64 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 8931 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 3706 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 4 * ((6 + X s0) ^ 2 + (2 + Y s0) ^ 2) ≤ 6470 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 16 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 14 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 5 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 10442 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-4), fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 43 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 2 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a21, 6, fun _ => 0), (10, a22, 0, fun _ => 0), (32, a23, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a24, 0, fun _ => 0), (4, a25, 0, fun _ => 0), (9, a26, 0, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -2593 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 16 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -97 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 14 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 12 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -413 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, (-4), fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 2371 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-10), fun _ => 0), (6, b22, 6, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 14 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 2, fun s => 57 * s ^ 2), (10, b26, 0, fun _ => 0), (32, b27, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -505 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b28, 8, fun _ => 0), (4, b29, 0, fun _ => 0), (9, b30, 0, fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 23 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1065258 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 737193 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 4) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 46) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_9_36 : q 9 ≠ 36) (hne_9_45 : q 9 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 9 && (q i).val == 36)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 36) = false := beq_false_of_ne (fun e => hne_9_36 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 45)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 45) = false := beq_false_of_ne (fun e => hne_9_45 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1802451 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 32 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_4, Xf_48, Xf_7, Xf_0, Yf_4, Yf_48, Yf_7, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 33 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 31 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m4 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : m5 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_1, Xf_42, Yf_1, Yf_42]; linarith
  have h2d_15 : m6 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 64 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 8931 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 3706 := by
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
  have h2d_22 : m13 (q 21) - 4 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 6470 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_46, Yf_46]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (16 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (14 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx1 5 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (16 * Sx q 4 ^ 2) ≤ 10442 := by
    convert chainVal_zero_le_dpList xq sx2 10442 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_4, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_46, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (43 * Sx q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx3 2 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_5 : (a21 (xq 21) + a22 (xq 10) + a23 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_46]; ring
  have hcx_6 : (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ -1 := by
    convert chainVal_zero_le_dpList xq sx6 (-1) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -2593 := by
    convert chainVal_zero_le_dpList xq sx7 (-2593) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (16 * Sy q 6 ^ 2) ≤ -97 := by
    convert chainVal_zero_le_dpList yq sy0 (-97) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (14 * Sy q 9 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy1 12 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_35, Yf_6, Yf_47]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (16 * Sy q 4 ^ 2) ≤ -413 := by
    convert chainVal_zero_le_dpList yq sy2 (-413) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_4, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_46, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 2371 := by
    convert chainVal_zero_le_dpList yq sy3 2371 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (14 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) - (57 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ -505 := by
    convert chainVal_zero_le_dpList yq sy5 (-505) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_46]; ring
  have hcy_6 : (b28 (yq 14) + b29 (yq 4) + b30 (yq 9) + b31 (yq 24) + b32 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 23 := by
    convert chainVal_zero_le_dpList yq sy7 23 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9)) + (m5 (q 13)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 21) + a22 (xq 10) + a23 (xq 32)) + (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) + (b28 (yq 14) + b29 (yq 4) + b30 (yq 9) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a25 (xq 4) + b29 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m4 (q 9) + a26 (xq 9) + b30 (yq 9)) + (a22 (xq 10) + b26 (yq 10)) + 0 + (a29 (xq 12) + b33 (yq 12)) + (m5 (q 13) + a18 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a24 (xq 14) + b3 (yq 14) + b11 (yq 14) + b28 (yq 14)) + (m0 (q 15) + m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (m13 (q 21) + a21 (xq 21) + b25 (yq 21)) + (m14 (q 22)) + 0 + (a27 (xq 24) + b31 (yq 24)) + (a30 (xq 25) + b34 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a23 (xq 32) + b5 (yq 32) + b12 (yq 32) + b27 (yq 32)) + (m10 (q 33)) + (a19 (xq 34) + a28 (xq 34) + b19 (yq 34) + b23 (yq 34) + b32 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 33 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 64 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 4 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 6 ^ 2 + 14 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 16 * Sx q 4 ^ 2 + 43 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 6 ^ 2 + 14 * Sy q 9 ^ 2 + 16 * Sy q 4 ^ 2 + 14 * Sy q 7 ^ 2 + 57 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-108544) (-59392) 0 235813 (-30720) 0 1) (f7 1115136 1 0 (-8631) 2143232 145994 0) (f7 0 1 (-28672) 2169856 (-36425) 2196480 1956864) (f7 1 (-4096) 3704832 198656 85333 1 2089984) (f7 (-108544) 2622464 (-108544) 1484800 1 43447 259365) (f7 3741696 (-108544) 68023 1 2515968 (-108544) 3778560) (f7 (-108544) 1607680 2276352 153600 (-108544) 4147200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 1047050 0 1045504 0 0) (f7 0 796672 471625 382537 471625 806034 0) (f7 1038336 471625 208896 158720 208896 471625 1052818) (f7 914334 373175 158720 108544 158720 380489 922478) (f7 1031753 465920 208896 158720 208896 465920 0) (f7 0 790967 465920 373175 465920 790967 0) (f7 0 0 1044480 906240 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-200558) 0 (-184174) 0 0) (f7 0 (-208750) (-206702) (-221038) (-210798) (-247223) 0) (f7 (-212846) (-210798) (-246053) (-202606) (-246053) (-186222) (-295351)) (f7 (-210798) (-208750) (-295205) (-344357) (-295205) (-188270) (-178030)) (f7 (-274286) (-202606) (-246053) (-295205) (-196462) (-205093) 0) (f7 0 (-196462) (-198510) (-196462) (-205093) (-188270) 0) (f7 0 0 (-287013) (-194414) 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-184988) 0 (-183442) 0 0) (f7 0 (-141458) 204654 (-272091) (-224987) (-150821) 0) (f7 (-45202) 196462 (-305298) 200558 (-305298) 216942 231278) (f7 196462 (-131657) (-325778) 198510 (-325778) (-138971) 0) (f7 198510 200558 (-174226) (-260242) (-174226) (-22674) 0) (f7 0 206702 204654 (-585) 212846 218990 0) (f7 0 0 210798 212846 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 256411 0 256411 0 0) (f7 0 256411 256411 256411 256411 256411 0) (f7 256411 256411 256411 256411 256411 256411 256411) (f7 256411 256411 256411 256411 256411 256411 256411) (f7 256411 256411 256411 256411 256411 256411 0) (f7 0 256411 256411 256411 256411 256411 0) (f7 0 0 256411 256411 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 204800 0 204800 0 0) (f7 0 163840 151552 147456 151552 163840 0) (f7 139264 118784 106496 102400 106496 118784 139264) (f7 102400 81920 69632 65536 69632 81920 102400) (f7 73728 53248 40960 36864 40960 53248 0) (f7 0 32768 20480 16384 20480 32768 0) (f7 0 0 8192 4096 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-5154) 0 (-2577) 0 0) (f7 0 0 (-1289) (-2577) (-3866) (-2577) 0) (f7 0 (-1289) (-2577) (-3866) (-2577) (-1289) 2577) (f7 (-1289) (-2577) (-148201) (-5154) (-147170) 0 3866) (f7 (-2577) (-1289) (-2577) (-3866) (-2577) 1289 0) (f7 0 (-1631) 1289 (-22152) 1289 5154 0) (f7 0 0 (-23427) 6443 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 (-3866) 0 (-1289) 0 0) (f7 0 1289 0 (-1289) (-2577) (-1289) 0) (f7 (-1289) 0 (-1289) (-2577) (-75546) (-2577) 1289) (f7 0 (-1289) (-2577) (-3866) (-145881) (-31953) 2577) (f7 (-1289) 0 (-1289) (-2577) (-81365) (-2691) 0) (f7 0 1289 2577 1289 2577 6443 0) (f7 0 0 6443 7731 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 151552 0 184320 0 0) (f7 0 102400 106496 118784 139264 167936 0) (f7 69632 65536 69632 81920 102400 131072 167936) (f7 40960 36864 40960 53248 73728 102400 139264) (f7 20480 16384 20480 32768 53248 81920 0) (f7 0 4096 8192 20480 40960 69632 0) (f7 0 0 4096 16384 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 147456 0 278528 0 0) (f7 0 65536 106496 163840 237568 327680 0) (f7 16384 40960 81920 139264 212992 303104 409600) (f7 8192 32768 73728 131072 204800 294912 401408) (f7 16384 40960 81920 139264 212992 303104 0) (f7 0 65536 106496 163840 237568 327680 0) (f7 0 0 147456 204800 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 417938 0 417938 0 0) (f7 0 368786 344210 336018 344210 368786 0) (f7 352402 311442 286866 278674 286866 311442 352402) (f7 311442 270482 245906 237714 245906 270482 311442) (f7 286866 245906 221330 213138 221330 245906 0) (f7 0 237714 213138 204946 213138 237714 0) (f7 0 0 221330 213138 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-188938) 0 (-187392) 0 0) (f7 0 (-104448) (-28233) (-22089) (-28233) (-113810) 0) (f7 (-180224) (-28233) (-11849) (-5705) (-11849) (-28233) (-11849)) (f7 (-139166) (-11849) (-47104) (-79872) (-47104) (-20041) (-9899)) (f7 (-173641) (-22528) (-6144) (-47104) (-6144) (-22528) 0) (f7 0 (-98743) (-22528) (-6144) (-22528) (-98743) 0) (f7 0 0 (-186368) (-131072) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 38912 0 0 0 0) (f7 0 20041 22528 4096 22528 10679 0) (f7 0 22528 (-37303) 22528 (-37303) 22528 (-21065)) (f7 9899 20041 0 (-151991) 22528 6144 1755) (f7 0 28233 (-37303) 5705 11849 28233 0) (f7 0 44617 28233 22089 28233 44617 0) (f7 0 0 (-12727) 17993 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 12288 0 12288 0 0) (f7 0 (-18432) 0 12288 0 (-73289) 0) (f7 18432 0 18432 (-35255) 18432 0 7753) (f7 (-94549) 11410 (-35255) (-72119) (-35255) 4096 (-102693)) (f7 24137 5705 1609 (-35255) 24137 5705 0) (f7 0 (-58222) 5705 24137 5705 (-58222) 0) (f7 0 0 (-137655) (-86455) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 36864 0 36864 0 0) (f7 0 36864 18432 0 18432 18871 0) (f7 9801 18432 0 0 (-53687) 18432 (-4681)) (f7 22187 20041 (-115127) (-176567) (-115127) (-2048) 18432) (f7 16384 24137 5705 (-115127) (-53687) 24137 0) (f7 0 42569 24137 5266 24137 42569 0) (f7 0 0 11849 30281 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 293 0 0) (f7 0 146 73 146 366 731 0) (f7 585 366 293 366 585 951 1463) (f7 951 731 658 731 951 1317 1829) (f7 1463 1243 1170 1243 1463 1829 0) (f7 0 1902 1829 1902 2121 2487 0) (f7 0 0 2633 2706 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 2487 0 0 0 0) (f7 0 (-13897) 8631 2487 8631 (-13897) 0) (f7 0 8631 (-14336) (-59392) 12190 8631 (-96402)) (f7 (-53150) 20334 42862 0 (-59392) 12190 (-10338)) (f7 (-8192) 14336 (-14336) (-59392) (-14336) 14336 0) (f7 0 1024 23552 46080 14336 (-8192) 0) (f7 0 0 1024 (-45056) 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-1024) 0 (-1024) 0 0) (f7 0 8192 (-26185) (-46080) (-26185) (-1024) 0) (f7 8192 (-26185) (-122880) (-192512) (-122880) (-14336) 8192) (f7 10338 (-47543) 10338 (-262144) (-192512) (-20334) 2194) (f7 13897 (-8631) (-122880) (-192512) (-122880) (-20480) 0) (f7 0 13897 (-8631) (-2487) (-8631) 13897 0) (f7 0 0 0 20041 0 0 0)
private def a0 : Fin 7 → ℤ := f7 (-878) (-2633) 0 6437 17225 31890 50834
private def a1 : Fin 7 → ℤ := f7 (-1463) (-878) (-293) 0 549 878 1390
private def a2 : Fin 7 → ℤ := f7 (-3511) (-2926) (-2633) (-2048) (-3193) (-1207) (-878)
private def a3 : Fin 7 → ℤ := f7 (-2048) (-1463) (-878) (-585) 0 293 768
private def a4 : Fin 7 → ℤ := f7 1170 1755 2048 2633 2926 3474 3803
private def a5 : Fin 7 → ℤ := f7 (-2048) (-1755) (-1170) (-878) (-293) 0 585
private def a6 : Fin 7 → ℤ := f7 (-2341) (-1755) (-1463) (-878) (-585) 0 293
private def b0 : Fin 7 → ℤ := f7 75922 52955 7085 19310 8631 2048 (-439)
private def b1 : Fin 7 → ℤ := f7 (-104448) (-104887) (-105326) (-105765) (-106203) (-106642) (-107081)
private def b2 : Fin 7 → ℤ := f7 439 0 (-439) (-878) (-1317) (-1755) (-2194)
private def b3 : Fin 7 → ℤ := f7 0 (-60075) (-878) (-1317) (-1755) (-2194) (-2633)
private def b4 : Fin 7 → ℤ := f7 105326 104887 104448 104009 103570 103131 102693
private def b5 : Fin 7 → ℤ := f7 1755 1317 878 439 0 (-439) (-878)
private def b6 : Fin 7 → ℤ := f7 3072 2633 2194 1755 1317 878 439
private def a7 : Fin 7 → ℤ := f7 93839 100101 94514 100776 99456 105718 112049
private def a8 : Fin 7 → ℤ := f7 (-675) 5587 0 6262 4942 11204 17534
private def a9 : Fin 7 → ℤ := f7 (-6262) (-6262) (-6262) (-6262) (-7103) (-6262) (-6262)
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 (-5510) 0 0
private def b7 : Fin 7 → ℤ := f7 10763 15465 4855 0 4702 10435 15137
private def b8 : Fin 7 → ℤ := f7 (-5580) (-878) (-11487) (-16342) (-11641) (-5907) (-1206)
private def b9 : Fin 7 → ℤ := f7 (-57128) 69750 68873 69750 69750 68873 (-62638)
private def b10 : Fin 7 → ℤ := f7 (-70628) (-70628) (-70628) (-70628) (-70628) (-70628) (-69750)
private def b11 : Fin 7 → ℤ := f7 (-202898) (-203776) (-203776) (-203776) (-203776) (-203776) (-203776)
private def b12 : Fin 7 → ℤ := f7 203776 202898 202898 203776 202898 202898 203776
private def b13 : Fin 7 → ℤ := f7 0 (-878) (-878) 0 (-878) (-878) 0
private def a14 : Fin 7 → ℤ := f7 (-114103) (-439) (-6583) (-1317) (-878) (-439) (-6583)
private def a15 : Fin 7 → ℤ := f7 123465 123904 124343 124635 0 65097 119369
private def a16 : Fin 7 → ℤ := f7 5413 (-731) (-439) 0 439 (-878) (-439)
private def a17 : Fin 7 → ℤ := f7 (-6144) 0 (-6144) (-878) (-439) 0 (-18432)
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 0 (-245760) 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 49152 18432 0 (-6144) 0 18432 49152
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-61001)
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 552521 460800 381367 313344 257609 215040 184759
private def b19 : Fin 7 → ℤ := f7 (-74362) 878 439 0 439 878 (-82505)
private def b20 : Fin 7 → ℤ := f7 (-439) (-878) (-1317) (-878) (-439) (-2926) (-1317)
private def b21 : Fin 7 → ℤ := f7 (-74801) 439 0 (-439) 0 439 (-878)
private def a22 : Fin 7 → ℤ := f7 9362 (-15773) (-6875) (-19432) (-1170) 8485 12387
private def a23 : Fin 7 → ℤ := f7 (-19602) (-9362) 293 3950 5998 0 (-10240)
private def a24 : Fin 7 → ℤ := f7 878 (-9362) (-15360) (-13312) (-9655) 0 10240
private def b22 : Fin 7 → ℤ := f7 329874 308491 305508 304395 306761 369804 431646
private def b23 : Fin 7 → ℤ := f7 (-10094) (-3950) 2048 0 2633 (-7607) (-17847)
private def b24 : Fin 7 → ℤ := f7 11703 1463 (-10616) (-6144) (-8192) (-2194) 3950
private def a25 : Fin 7 → ℤ := f7 (-65341) (-32670) 0 (-12483) 5705 7314 8923
private def a26 : Fin 7 → ℤ := f7 (-38376) (-5705) (-4096) 0 1609 5705 7314
private def a27 : Fin 7 → ℤ := f7 187343 124928 169984 194658 227328 228937 233033
private def a28 : Fin 7 → ℤ := f7 (-265801) (-234642) (-233033) (-228937) (-227328) (-225280) (-221623)
private def a29 : Fin 7 → ℤ := f7 (-5705) (-15653) 0 1609 5705 (-439) 8192
private def b25 : Fin 7 → ℤ := f7 592896 590848 588800 587045 585143 583241 581339
private def b26 : Fin 7 → ℤ := f7 7314 5705 3657 2048 0 (-1609) (-3657)
private def b27 : Fin 7 → ℤ := f7 2048 0 (-1609) (-3657) (-5705) (-7461) (-9362)
private def b28 : Fin 7 → ℤ := f7 6875 5266 3218 1609 (-439) (-2048) (-4096)
private def b29 : Fin 7 → ℤ := f7 3657 1609 0 (-2048) (-3657) (-5705) (-7314)
private def a30 : Fin 7 → ℤ := f7 (-146334) (-3608) (-6046) (-1658) (-1853) 5754 7412
private def a31 : Fin 7 → ℤ := f7 (-5754) 0 (-2438) 1950 3608 11215 11020
private def a32 : Fin 7 → ℤ := f7 (-9362) (-9557) (-11215) (-7607) 0 1658 6046
private def b30 : Fin 7 → ℤ := f7 (-275310) (-169350) (-174763) (-176762) (-174763) (-174860) (-180273)
private def b31 : Fin 7 → ℤ := f7 8923 10923 5510 3511 3413 5413 0
private def b32 : Fin 7 → ℤ := f7 169350 171349 169350 163938 163840 165839 163840
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => m0 s
  | 4 => a26 (xIdx s) + b26 (yIdx s)
  | 5 => m2 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a14 (xIdx s) + a19 (xIdx s) + b14 (yIdx s) + b19 (yIdx s)
  | 8 => m4 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m6 s + a27 (xIdx s) + b27 (yIdx s)
  | 10 => a23 (xIdx s) + b23 (yIdx s)
  | 12 => a30 (xIdx s) + b30 (yIdx s)
  | 13 => a15 (xIdx s) + a18 (xIdx s) + b15 (yIdx s) + b18 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 15 => m1 s + m3 s + m8 s
  | 16 => m9 s
  | 18 => m11 s
  | 21 => m13 s + a22 (xIdx s) + b22 (yIdx s)
  | 22 => m14 s
  | 24 => a28 (xIdx s) + b28 (yIdx s)
  | 25 => a31 (xIdx s) + b31 (yIdx s)
  | 26 => m5 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a24 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b24 (yIdx s)
  | 33 => m10 s
  | 34 => a16 (xIdx s) + a20 (xIdx s) + a29 (xIdx s) + b16 (yIdx s) + b20 (yIdx s) + b29 (yIdx s)
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a32 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b32 (yIdx s)
  | 45 => m15 s
  | 48 => a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 31 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 3 && s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 34 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 46 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 256 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_4_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 512 * ((-4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 0 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 256411 := by decide +kernel
private lemma b2_8_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 1024 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 322 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ -3860 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 1024 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 2048 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 2048 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 204946 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 4096 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 4608 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 24137 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 18 * ((6 + X s0) ^ 2 + (2 + Y s0) ^ 2) ≤ 42 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 5632 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 512 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 146 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -4388 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 313 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 100106 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, (-4), fun _ => 0), (13, a15, 0, fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 123465 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a18, 0, fun s => 1536 * s ^ 2), (6, a19, (-4), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -6144 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a22, 6, fun _ => 0), (10, a23, 0, fun _ => 0), (32, a24, 0, fun s => 2560 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a25, 0, fun _ => 0), (4, a26, 0, fun _ => 0), (9, a27, 0, fun _ => 0), (24, a28, 0, fun _ => 0), (34, a29, 0, fun s => 1024 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a30, 0, fun _ => 0), (25, a31, 0, fun _ => 0), (38, a32, 0, fun s => 3072 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 512 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 109 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 5 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 1213 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 219 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 6 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, (-4), fun _ => 0), (13, b15, 0, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun _ => 0)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b18, (-10), fun s => 1536 * s ^ 2), (6, b19, 6, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 109 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 160186 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b22, 2, fun s => 2281 * s ^ 2), (10, b23, 0, fun _ => 0), (32, b24, 0, fun s => 2560 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 299413 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 8, fun _ => 0), (4, b26, 0, fun _ => 0), (9, b27, 0, fun _ => 0), (24, b28, 0, fun _ => 0), (34, b29, 0, fun s => 1024 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 592896 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 3072 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 37813599 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 19026197 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 3) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq31 : q 31 = 34) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 46) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq31.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    by_cases hk31 : i = 31
    · subst hk31; rw [hq31]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk31 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 256 * (∑ i : Fin 49, W i * R (q i)) ≤ 56839796 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 256 * W i * R (q i)) = 256 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_4 : (m0 (q 3) + m1 (q 15)) - 512 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) ≤ 0 := by
    have hne : q 3 ≠ q 15 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_4_ok (q 3) (q 15) hne (hokS 3 (by decide)) (hokS 15 (by decide))
    have heq : (Sx q 4 ^ 2 + Sy q 4 ^ 2) = (-4 + X (q 3) + X (q 15)) ^ 2 + (6 + Y (q 3) + Y (q 15)) ^ 2 := by
      rw [Sx_4, Sy_4, hq7, hq11, hq19, hq23, hq27, hq31, hq35, hq39, hq43, hq47, Xf_3, Xf_43, Xf_41, Xf_48, Xf_1, Xf_34, Xf_6, Xf_7, Xf_46, Xf_0, Yf_3, Yf_43, Yf_41, Yf_48, Yf_1, Yf_34, Yf_6, Yf_7, Yf_46, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_6 : m2 (q 5) - 0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 256411 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : m3 (q 15) - 1024 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hb := b2_8_ok (q 15) (hokS 15 (by decide))
    rw [Sx_8, Sy_8, hq7, hq23, hq31, hq39, hq47, Xf_3, Xf_48, Xf_34, Xf_7, Xf_0, Yf_3, Yf_48, Yf_34, Yf_7, Yf_0]; linarith
  have h2d_9 : (m4 (q 8) + m5 (q 26)) - 322 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -3860 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m6 (q 9) - 1024 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_15 : m7 (q 14) - 2048 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : m8 (q 15) - 2048 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 204946 := by
    have hb := b2_16_ok (q 15) (hokS 15 (by decide))
    rw [Sx_16, Sy_16, hq31, hq47, Xf_34, Xf_0, Yf_34, Yf_0]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 24137 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m13 (q 21) - 18 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 42 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_46, Yf_46]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (512 * Sx q 6 ^ 2 + 146 * Sx q 3 ^ 2) ≤ -4388 := by
    convert chainVal_zero_le_dpList xq sx0 (-4388) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (313 * Sx q 9 ^ 2) ≤ 100106 := by
    convert chainVal_zero_le_dpList xq sx1 100106 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a14 (xq 6) + a15 (xq 13) + a16 (xq 34) + a17 (xq 48)) - (1536 * Sx q 7 ^ 2) ≤ 123465 := by
    convert chainVal_zero_le_dpList xq sx2 123465 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_3 : (a18 (xq 13) + a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (1536 * Sx q 14 ^ 2) ≤ -6144 := by
    convert chainVal_zero_le_dpList xq sx3 (-6144) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq27, hq41, Xf_1, Xf_42]; ring
  have hcx_4 : (a22 (xq 21) + a23 (xq 10) + a24 (xq 32)) - (2560 * Sx q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_46]; ring
  have hcx_5 : (a25 (xq 14) + a26 (xq 4) + a27 (xq 9) + a28 (xq 24) + a29 (xq 34)) - (1024 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_6 : (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) - (3072 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (512 * Sy q 6 ^ 2 + 109 * Sy q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy0 5 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1213 * Sy q 9 ^ 2 + 219 * Sy q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy1 6 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 6) + b15 (yq 13) + b16 (yq 34) + b17 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq]; ring
  have hcy_3 : (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (1536 * Sy q 14 ^ 2 + 109 * Sy q 7 ^ 2) ≤ 160186 := by
    convert chainVal_zero_le_dpList yq sy3 160186 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_4 : (b22 (yq 21) + b23 (yq 10) + b24 (yq 32)) - (2281 * Sy q 22 ^ 2 + 2560 * Sy q 11 ^ 2) ≤ 299413 := by
    convert chainVal_zero_le_dpList yq sy4 299413 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_46]; ring
  have hcy_5 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 9) + b28 (yq 24) + b29 (yq 34)) - (1024 * Sy q 5 ^ 2) ≤ 592896 := by
    convert chainVal_zero_le_dpList yq sy5 592896 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_6 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (3072 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 3) + m1 (q 15)) + (m2 (q 5)) + (m3 (q 15)) + (m4 (q 8) + m5 (q 26)) + (m6 (q 9)) + (m7 (q 14)) + (m8 (q 15)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 6) + a15 (xq 13) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 13) + a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 21) + a23 (xq 10) + a24 (xq 32)) + (a25 (xq 14) + a26 (xq 4) + a27 (xq 9) + a28 (xq 24) + a29 (xq 34)) + (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 6) + b15 (yq 13) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 21) + b23 (yq 10) + b24 (yq 32)) + (b25 (yq 14) + b26 (yq 4) + b27 (yq 9) + b28 (yq 24) + b29 (yq 34)) + (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (m0 (q 3)) + (a26 (xq 4) + b26 (yq 4)) + (m2 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a14 (xq 6) + a19 (xq 6) + b14 (yq 6) + b19 (yq 6)) + 0 + (m4 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m6 (q 9) + a27 (xq 9) + b27 (yq 9)) + (a23 (xq 10) + b23 (yq 10)) + 0 + (a30 (xq 12) + b30 (yq 12)) + (a15 (xq 13) + a18 (xq 13) + b15 (yq 13) + b18 (yq 13)) + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a25 (xq 14) + b3 (yq 14) + b11 (yq 14) + b25 (yq 14)) + (m1 (q 15) + m3 (q 15) + m8 (q 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (m13 (q 21) + a22 (xq 21) + b22 (yq 21)) + (m14 (q 22)) + 0 + (a28 (xq 24) + b28 (yq 24)) + (a31 (xq 25) + b31 (yq 25)) + (m5 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + 0 + (a5 (xq 32) + a12 (xq 32) + a24 (xq 32) + b5 (yq 32) + b12 (yq 32) + b24 (yq 32)) + (m10 (q 33)) + (a16 (xq 34) + a20 (xq 34) + a29 (xq 34) + b16 (yq 34) + b20 (yq 34) + b29 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a32 (xq 38) + b6 (yq 38) + b13 (yq 38) + b32 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a17 (xq 48) + a21 (xq 48) + b17 (yq 48) + b21 (yq 48)) = _; abel
  have hbud : (512 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) + 0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 1024 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 322 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 1024 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 2048 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 2048 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 18 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 512 * Sx q 6 ^ 2 + 146 * Sx q 3 ^ 2 + 313 * Sx q 9 ^ 2 + 1536 * Sx q 7 ^ 2 + 1536 * Sx q 14 ^ 2 + 2560 * Sx q 11 ^ 2 + 1024 * Sx q 5 ^ 2 + 3072 * Sx q 13 ^ 2 + 512 * Sy q 6 ^ 2 + 109 * Sy q 3 ^ 2 + 1213 * Sy q 9 ^ 2 + 219 * Sy q 3 ^ 2 + 1536 * Sy q 14 ^ 2 + 109 * Sy q 7 ^ 2 + 2281 * Sy q 22 ^ 2 + 2560 * Sy q 11 ^ 2 + 1024 * Sy q 5 ^ 2 + 3072 * Sy q 13 ^ 2) + 22528 ≤ 256 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_4, h2d_6, h2d_8, h2d_9, h2d_10, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-244180) (-195028) 1 (-99430) 0 0 1) (f7 1115136 1 0 1 2143232 (-160747) 0) (f7 1 1 (-178643) 2169856 (-180359) 2196480 1956864) (f7 1 (-159772) 3704832 (-166013) (-47855) 1 2089984) (f7 (-244180) 2622464 (-244180) 1 0 (-77852) 0) (f7 3741696 (-244180) (-35177) 30604 2515968 (-244180) 3778560) (f7 (-244180) 1607680 2276352 42208 (-244180) 4147200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 1176059 0 1176937 0 0) (f7 0 928105 607261 518173 607261 941670 0) (f7 1169769 607261 344532 294356 344532 607261 1184251) (f7 1045768 508810 294356 244180 294356 516125 1053911) (f7 1163186 601556 344532 294356 344532 601556 1190103) (f7 0 922400 601556 508810 601556 922400 0) (f7 0 0 1175913 1037673 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 34816 0 10240 0 0) (f7 0 51200 32768 18432 8192 2048 0) (f7 75776 53248 34816 20480 10240 4096 2048) (f7 81920 59392 40960 26624 16384 10240 8192) (f7 92160 69632 51200 36864 26624 20480 18432) (f7 0 83968 65536 51200 40960 34816 0) (f7 0 0 83968 69632 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 97677 0 49152 0 0) (f7 0 73101 52621 32768 12288 0 0) (f7 64909 36237 15757 3469 (-410229) (-28672) (-32768)) (f7 20480 0 (-12915) (-25203) (-502619) (-49152) (-62046)) (f7 (-16384) (-36864) (-444899) (-53248) (-409247) (-61440) (-65536)) (f7 0 (-65536) (-77824) (-81920) (-77824) (-81920) 0) (f7 0 0 (-98304) (-102400) 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 245760 0 221184 0 0) (f7 0 68942 (-97052) 188416 184320 172032 0) (f7 204800 184320 163840 151552 147456 143360 133057) (f7 167936 147456 135168 122880 (-319741) (-100772) 118784) (f7 139264 118784 106496 102400 98304 46789 74355) (f7 0 98304 86016 (-128127) 77824 66163 0) (f7 0 0 73728 69632 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 8290 0 8290 0 0) (f7 0 24257 6064 0 6064 12128 0) (f7 12239 30321 (-72558) (-6064) 0 6064 24257) (f7 18303 24257 6064 0 6064 (-17860) 30321) (f7 16078 22142 12128 6064 12128 30321 48514) (f7 0 28207 22142 6423 30321 48514 0) (f7 0 0 40335 46399 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 16078 (-2114) (-8179) (-2225) 3839 0) (f7 16078 22142 (-8179) (-14243) (-8179) 9903 28096) (f7 10014 16078 (-145732) (-8179) (-2114) 15967 34160) (f7 6778 13853 3950 (-2114) 3950 22142 (-16548)) (f7 0 19917 13853 16078 1724 40335 0) (f7 0 0 32045 38110 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 74655 0 107423 0 0) (f7 0 25503 29599 41887 62367 91039 0) (f7 (-7265) (-11361) (-7265) 5023 25503 54175 91039) (f7 (-35937) (-40033) (-35937) (-23649) (-3169) 25503 62367) (f7 (-56417) (-60513) (-56417) (-44129) (-23649) 5023 41887) (f7 0 (-72801) (-68705) (-56417) (-35937) (-7265) 0) (f7 0 0 (-72801) (-60513) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 276480 0 153600 0 0) (f7 0 325632 245760 178176 122880 79872 0) (f7 399360 307200 227328 159744 104448 61440 30720) (f7 393216 301056 221184 153600 98304 55296 24576) (f7 399360 307200 227328 159744 104448 61440 30720) (f7 0 325632 245760 178176 122880 79872 0) (f7 0 0 276480 208896 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 147456 0 278528 0 0) (f7 0 65536 106496 163840 237568 327680 0) (f7 16384 40960 81920 139264 212992 303104 409600) (f7 8192 32768 73728 131072 204800 294912 401408) (f7 16384 40960 81920 139264 212992 303104 409600) (f7 0 65536 106496 163840 237568 327680 0) (f7 0 0 147456 204800 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-1954) 0 59653 0 0) (f7 0 92191 (-162064) 48807 (-107771) 16269 0) (f7 3333 65076 37961 (-508972) 16269 0 (-11630)) (f7 86768 48807 21692 5423 0 (-229075) (-10846)) (f7 70499 43384 16269 0 (-5423) 0 (-5423)) (f7 0 27115 10846 5423 0 5423 0) (f7 0 0 5423 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 226695 0 264353 0 0) (f7 0 286045 258930 242661 237238 115558 0) (f7 296891 35717 (-195028) 215546 210123 204700 199277) (f7 114686 242661 (-275014) (-360309) 193854 199277 193854) (f7 253507 226392 (-68950) (-162437) (-46798) 193854 177585) (f7 0 220969 40148 199277 193854 199277 0) (f7 0 0 210123 204700 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-7753) 0 (-7753) 0 0) (f7 0 (-30281) (-13897) (-7753) (-13897) (-15613) 0) (f7 (-161686) (-13897) 2487 8631 0 (-13897) (-176168)) (f7 (-13897) 2487 (-32768) 32768 (-32768) 878 (-128771)) (f7 (-155103) (-8192) 8192 (-32768) 8192 (-8192) (-24576)) (f7 0 (-80204) (-8192) 8192 (-8192) (-80204) 0) (f7 0 0 (-167830) (-112534) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 24576 0 (-23884) 0 0) (f7 0 24576 8192 (-8192) 8192 24576 0) (f7 24576 8192 (-51639) (-108983) (-51639) 8192 (-31199)) (f7 (-235) (-878) (-108983) (-166327) (-108983) (-2487) (-8378)) (f7 (-10134) 13897 0 (-108983) (-51639) 13897 30281) (f7 0 15613 13897 7753 13897 30281 0) (f7 0 0 (-22860) 24137 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-125300) 0 16384 0 0) (f7 0 (-51426) 8298 10346 8298 (-10134) 0) (f7 (-119010) 8298 9908 38141 9908 8298 (-133492)) (f7 8298 19709 1277 (-63820) (-26956) 18432 0) (f7 26730 14004 19709 38141 32436 14004 (-139344)) (f7 0 (-4428) 14004 32436 14004 0 0) (f7 0 0 (-125154) (-73954) 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 4428 0 (-25600) 0 0) (f7 0 0 (-14004) (-32436) (-14004) 4428 0) (f7 0 (-14004) (-32436) (-38141) (-19709) (-14004) (-32914)) (f7 0 (-18432) (-147562) (-19709) (-1277) (-19709) (-8298)) (f7 0 (-8298) (-86122) (-38141) (-86122) (-8298) 10134) (f7 0 10134 (-8298) (-19709) (-8298) 10134 0) (f7 0 0 (-16384) 2048 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 15653 0 0) (f7 0 7826 3913 7826 19566 39131 0) (f7 31305 19566 15653 19566 31305 50871 78263) (f7 50871 39131 35218 39131 50871 70437 97829) (f7 78263 66523 62610 66523 78263 97829 125221) (f7 0 101742 97829 101742 113481 133047 0) (f7 0 0 140873 144786 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-63967) 0 0 0 0) (f7 0 6144 28672 22528 28672 (-20041) 0) (f7 34231 28672 5705 0 22528 28672 (-72159)) (f7 11703 34231 0 0 0 24576 2048) (f7 11849 34377 56905 0 5705 34377 11849) (f7 0 25414 34377 56905 34377 (-771) 0) (f7 0 0 11849 34377 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-11849) 0 (-11849) 0 0) (f7 0 (-11849) (-50429) (-56905) (-34377) (-25414) 0) (f7 (-11849) (-50429) (-147124) (-216756) (-56905) (-34377) (-11849)) (f7 (-2048) (-71786) (-216756) (-286388) (-216756) (-79101) (-11703)) (f7 (-7314) (-28672) (-147124) 0 (-147124) (-28672) (-34231)) (f7 0 (-6144) (-28672) (-22528) (-28672) (-6144) 0) (f7 0 0 (-6144) 0 0 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 (-165376) (-165376) (-165376) (-165376) (-165376) (-165376) (-165376)
private def a2 : Fin 7 → ℤ := f7 (-2185) 0 0 0 (-1011) 0 0
private def a3 : Fin 7 → ℤ := f7 257979 257979 257979 243887 257979 257979 257979
private def a4 : Fin 7 → ℤ := f7 (-36068) (-33883) (-46011) (-33883) (-33883) (-33883) (-33883)
private def a5 : Fin 7 → ℤ := f7 (-58721) (-58721) (-58721) (-58721) (-58721) (-58721) (-58721)
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 43848 43848 43848 43848 43848 39167 39167
private def b2 : Fin 7 → ℤ := f7 (-43848) (-43848) (-43848) (-60977) (-43848) (-43848) (-43848)
private def b3 : Fin 7 → ℤ := f7 0 0 0 (-4681) (-251173) (-4681) (-4681)
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-1755) (-359) (-878) 519 0 1396 878
private def a8 : Fin 7 → ℤ := f7 (-2274) (-878) (-1396) 0 (-519) 878 359
private def a9 : Fin 7 → ℤ := f7 (-53326) (-53033) (-52448) (-52155) (-51570) (-51278) (-165420)
private def a10 : Fin 7 → ℤ := f7 51863 47953 52741 53033 53618 53911 54496
private def a11 : Fin 7 → ℤ := f7 (-1170) (-878) (-293) 0 585 878 1463
private def a12 : Fin 7 → ℤ := f7 (-1170) (-878) (-293) 0 585 878 1463
private def a13 : Fin 7 → ℤ := f7 (-1463) (-878) (-585) 0 (-7070) 878 1170
private def b7 : Fin 7 → ℤ := f7 2234 1157 80 (-997) (-798) (-279) (-1356)
private def b8 : Fin 7 → ℤ := f7 1077 0 (-1077) (-2154) (-1955) (-1436) (-2513)
private def b9 : Fin 7 → ℤ := f7 (-3790) (-3351) (-4668) (-4229) (-4668) (-5984) (-5546)
private def b10 : Fin 7 → ℤ := f7 2633 1317 878 (-46665) 0 (-439) 0
private def b11 : Fin 7 → ℤ := f7 0 (-1317) (-2194) (-1317) (-2633) (-3072) (-2633)
private def b12 : Fin 7 → ℤ := f7 5266 3950 3511 3950 2633 2194 2633
private def b13 : Fin 7 → ℤ := f7 1317 0 (-1317) 0 (-1317) (-1755) (-1317)
private def a14 : Fin 7 → ℤ := f7 (-147331) (-115766) 0 10355 20710 31065 41420
private def a15 : Fin 7 → ℤ := f7 (-178395) (-41420) (-31065) (-20710) (-99798) 0 10355
private def a16 : Fin 7 → ℤ := f7 2769 721 2769 4817 8474 6426 (-38523)
private def b14 : Fin 7 → ℤ := f7 246789 361069 360348 359627 346388 345667 344946
private def b15 : Fin 7 → ℤ := f7 28641 (-53833) 14681 13960 721 0 (-721)
private def b16 : Fin 7 → ℤ := f7 (-16008) (-13960) (-11912) (-5768) (-11912) (-13960) (-11912)
private def a17 : Fin 7 → ℤ := f7 (-243781) (-140902) (-136367) (-136074) (-135636) (-135197) (-141341)
private def a18 : Fin 7 → ℤ := f7 146071 122266 146949 147241 141097 141536 141975
private def a19 : Fin 7 → ℤ := f7 (-1170) (-7314) (-7022) (-6583) (-6144) (-5851) (-5413)
private def a20 : Fin 7 → ℤ := f7 (-5705) 439 4974 5266 5705 6144 (-49152)
private def b17 : Fin 7 → ℤ := f7 (-70598) 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 (-162377) 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 (-4974) 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 141780 141780 141780 141780 141780 141780 141780
private def a24 : Fin 7 → ℤ := f7 (-141780) (-141780) (-141780) (-141780) (-141780) (-141780) (-141780)
private def b21 : Fin 7 → ℤ := f7 (-878) (-439) 0 (-439) (-114688) (-54272) 0
private def b22 : Fin 7 → ℤ := f7 (-439) 0 (-439) (-878) (-439) 0 (-439)
private def b23 : Fin 7 → ℤ := f7 439 0 (-439) 0 439 0 (-439)
private def b24 : Fin 7 → ℤ := f7 (-878) 439 0 (-439) 0 439 (-878)
private def a25 : Fin 7 → ℤ := f7 185861 170723 169623 137867 129248 184983 195223
private def a26 : Fin 7 → ℤ := f7 (-35032) (-24792) (-15137) (-11480) (-9432) (-15430) (-25670)
private def a27 : Fin 7 → ℤ := f7 10533 293 (-5705) (-3657) 0 9655 19895
private def b25 : Fin 7 → ℤ := f7 (-8777) (-17119) 0 (-151954) (-16530) (-61989) (-63878)
private def b26 : Fin 7 → ℤ := f7 (-138930) (-132786) (-126789) (-128837) (-126789) (-136443) (-222207)
private def b27 : Fin 7 → ℤ := f7 128724 118484 108829 110877 108829 114826 120970
private def a28 : Fin 7 → ℤ := f7 (-7314) (-4096) 0 1609 5705 (-88357) 11410
private def a29 : Fin 7 → ℤ := f7 (-172500) (-168404) (-166794) (-162698) (-161089) (-156993) (-155384)
private def a30 : Fin 7 → ℤ := f7 143974 147192 149679 152897 155384 158602 162698
private def a31 : Fin 7 → ℤ := f7 (-5705) (-1609) 0 4096 5705 9801 11410
private def a32 : Fin 7 → ℤ := f7 (-5705) (-4096) 0 1609 5705 (-4096) 6583
private def b28 : Fin 7 → ℤ := f7 0 (-2048) (-3657) (-5705) (-7314) (-9362) (-10971)
private def b29 : Fin 7 → ℤ := f7 3657 2048 0 (-1609) (-3657) (-5266) (-7314)
private def b30 : Fin 7 → ℤ := f7 17847 15799 14190 12142 10533 8485 6875
private def b31 : Fin 7 → ℤ := f7 2877 1267 (-781) (-2390) (-4438) (-6047) (-8095)
private def b32 : Fin 7 → ℤ := f7 (-4486) (-6534) (-8143) (-10191) (-11800) (-13848) (-15457)
private def a33 : Fin 7 → ℤ := f7 (-11215) (-1755) (-4194) 195 0 9460 9265
private def a34 : Fin 7 → ℤ := f7 (-7022) 2438 0 (-1609) 4194 13653 13458
private def a35 : Fin 7 → ℤ := f7 (-1950) (-2146) (-3803) (-195) 9265 9070 13458
private def b33 : Fin 7 → ℤ := f7 0 (-98) (-5510) (-7509) (-5510) (-5608) (-10240)
private def b34 : Fin 7 → ℤ := f7 8241 10240 4827 2828 2731 4730 98
private def b35 : Fin 7 → ℤ := f7 780 2779 0 (-4632) (-4730) (-2731) (-4730)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a29 (xIdx s) + b29 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m5 s + a30 (xIdx s) + b30 (yIdx s)
  | 10 => a26 (xIdx s) + b26 (yIdx s)
  | 12 => a33 (xIdx s) + b33 (yIdx s)
  | 13 => m6 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 15 => m1 s + m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 21 => m14 s + a25 (xIdx s) + b25 (yIdx s)
  | 22 => m15 s
  | 24 => a31 (xIdx s) + b31 (yIdx s)
  | 25 => a34 (xIdx s) + b34 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m2 s + m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a27 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b27 (yIdx s)
  | 33 => m11 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a32 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b32 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a35 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 45 => m16 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 3 && s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 46 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 31 && s.val == 34))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 256 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 512 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 1024 * ((-10 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 1516 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 16080 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 1024 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ -76897 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 1536 * ((0 + X s0) ^ 2 + (-10 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 2048 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 1355 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 193914 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 4096 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 4608 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m14 s0 - 978 * ((6 + X s0) ^ 2 + (2 + Y s0) ^ 2) ≤ 42 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 5632 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -1 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun _ => 0), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 146 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 522 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 692 * s ^ 2), (3, a16, 0, fun s => 512 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 31069 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-4), fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 10875 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 0, fun _ => 0), (6, a22, (-4), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a25, 6, fun _ => 0), (10, a26, 0, fun _ => 0), (32, a27, 0, fun s => 2560 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 170724 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a28, 0, fun _ => 0), (4, a29, 0, fun _ => 0), (9, a30, 0, fun _ => 0), (24, a31, 0, fun _ => 0), (34, a32, 0, fun s => 1024 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a33, 0, fun _ => 0), (25, a34, 0, fun _ => 0), (38, a35, 0, fun s => 3072 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 11704 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 19 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 329 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 61 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 692 * s ^ 2), (3, b16, 6, fun s => 512 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 342907 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, (-4), fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-10), fun _ => 0), (6, b22, 6, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 109 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 3 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 2, fun s => 210 * s ^ 2), (10, b26, 0, fun _ => 0), (32, b27, 0, fun s => 2560 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -17955 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b28, 8, fun _ => 0), (4, b29, 0, fun _ => 0), (9, b30, 0, fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 1024 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 3072 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 33128990 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 24775063 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 3) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 46) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_31_34 : q 31 ≠ 34) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 31 && (q i).val == 34)) = true := by
      by_cases hi : i = 31
      · subst hi; have : ((q 31).val == 34) = false := beq_false_of_ne (fun e => hne_31_34 (Fin.ext e)); simp [this]
      · have : (i.val == 31) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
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
  have hsum_link : 256 * (∑ i : Fin 49, W i * R (q i)) ≤ 57904053 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 256 * W i * R (q i)) = 256 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 512 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 1024 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_3, Xf_48, Xf_7, Xf_0, Yf_3, Yf_48, Yf_7, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 1516 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 16080 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m5 (q 9) - 1024 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -76897 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : m6 (q 13) - 1536 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_1, Xf_42, Yf_1, Yf_42]; linarith
  have h2d_15 : m7 (q 14) - 2048 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 1355 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 193914 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m14 (q 21) - 978 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 42 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_46, Yf_46]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ -1 := by
    convert chainVal_zero_le_dpList xq sx0 (-1) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (146 * Sx q 3 ^ 2) ≤ 522 := by
    convert chainVal_zero_le_dpList xq sx1 522 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (692 * Sx q 16 ^ 2 + 512 * Sx q 4 ^ 2) ≤ 31069 := by
    convert chainVal_zero_le_dpList xq sx2 31069 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_3, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_46, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (1536 * Sx q 7 ^ 2) ≤ 10875 := by
    convert chainVal_zero_le_dpList xq sx3 10875 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a25 (xq 21) + a26 (xq 10) + a27 (xq 32)) - (2560 * Sx q 11 ^ 2) ≤ 170724 := by
    convert chainVal_zero_le_dpList xq sx5 170724 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_46]; ring
  have hcx_6 : (a28 (xq 14) + a29 (xq 4) + a30 (xq 9) + a31 (xq 24) + a32 (xq 34)) - (1024 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) - (3072 * Sx q 13 ^ 2) ≤ 11704 := by
    convert chainVal_zero_le_dpList xq sx7 11704 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (19 * Sy q 9 ^ 2 + 329 * Sy q 3 ^ 2) ≤ 61 := by
    convert chainVal_zero_le_dpList yq sy1 61 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (692 * Sy q 16 ^ 2 + 512 * Sy q 4 ^ 2) ≤ 342907 := by
    convert chainVal_zero_le_dpList yq sy2 342907 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_3, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_46, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (109 * Sy q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy4 3 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) - (210 * Sy q 22 ^ 2 + 2560 * Sy q 11 ^ 2) ≤ -17955 := by
    convert chainVal_zero_le_dpList yq sy5 (-17955) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_46]; ring
  have hcy_6 : (b28 (yq 14) + b29 (yq 4) + b30 (yq 9) + b31 (yq 24) + b32 (yq 34)) - (1024 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (3072 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 9)) + (m6 (q 13)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 21)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 21) + a26 (xq 10) + a27 (xq 32)) + (a28 (xq 14) + a29 (xq 4) + a30 (xq 9) + a31 (xq 24) + a32 (xq 34)) + (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 10) + b27 (yq 32)) + (b28 (yq 14) + b29 (yq 4) + b30 (yq 9) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a29 (xq 4) + b29 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m5 (q 9) + a30 (xq 9) + b30 (yq 9)) + (a26 (xq 10) + b26 (yq 10)) + 0 + (a33 (xq 12) + b33 (yq 12)) + (m6 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a28 (xq 14) + b3 (yq 14) + b11 (yq 14) + b28 (yq 14)) + (m1 (q 15) + m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + (m14 (q 21) + a25 (xq 21) + b25 (yq 21)) + (m15 (q 22)) + 0 + (a31 (xq 24) + b31 (yq 24)) + (a34 (xq 25) + b34 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a27 (xq 32) + b5 (yq 32) + b12 (yq 32) + b27 (yq 32)) + (m11 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a32 (xq 34) + b19 (yq 34) + b23 (yq 34) + b32 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a35 (xq 38) + b6 (yq 38) + b13 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (512 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 1024 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 1516 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 1024 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 1536 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 2048 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 1355 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 978 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 146 * Sx q 3 ^ 2 + 692 * Sx q 16 ^ 2 + 512 * Sx q 4 ^ 2 + 1536 * Sx q 7 ^ 2 + 2560 * Sx q 11 ^ 2 + 1024 * Sx q 5 ^ 2 + 3072 * Sx q 13 ^ 2 + 19 * Sy q 9 ^ 2 + 329 * Sy q 3 ^ 2 + 692 * Sy q 16 ^ 2 + 512 * Sy q 4 ^ 2 + 109 * Sy q 7 ^ 2 + 210 * Sy q 22 ^ 2 + 2560 * Sy q 11 ^ 2 + 1024 * Sy q 5 ^ 2 + 3072 * Sy q 13 ^ 2) + 22528 ≤ 256 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-10489) (-8953) 0 (-6251) (-8101) 0 1) (f7 1 1 0 (-7501) 66976 (-11222) 1) (f7 1 1 (-8813) 67808 (-8086) 68640 61152) (f7 1 (-7318) 115776 (-9739) (-2705) 1 65312) (f7 (-10489) 81952 (-10489) 4995 (-720) (-4824) 2931) (f7 116928 (-10489) (-4271) 1 78624 (-10489) 118080) (f7 (-10489) 50240 71136 (-2183) (-10489) 129600 (-7514))
private def V : Fin 49 → ℤ := f49 (f7 0 0 39954 35647 39428 0 0) (f7 0 31954 21711 18859 21707 32136 0) (f7 39463 21722 13625 12057 13625 21713 39696) (f7 35534 18777 12057 10489 12057 18865 35628) (f7 39406 21685 13625 12057 13625 21676 39884) (f7 0 32010 21691 18789 21687 31919 0) (f7 0 0 39810 35554 0 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 28 0 (-47) 0 0) (f7 0 142 95 (-47) (-95) (-47) 0) (f7 47 95 (-2787) (-56) (-47) 0 142) (f7 95 47 (-4722) (-6663) (-4555) 86 228) (f7 47 0 (-2553) (-56) (-9) 133 371) (f7 0 47 0 (-854) 133 168 0) (f7 0 0 142 190 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 95 47 0 0 0) (f7 0 151 47 0 (-92) 0 0) (f7 56 47 0 (-47) 0 47 190) (f7 142 (-781) (-47) (-95) (-47) 95 237) (f7 95 47 0 (-4447) (-2383) 142 380) (f7 0 95 67 95 142 285 0) (f7 0 0 209 256 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 4736 5120 5760 0 0) (f7 0 3200 3328 3712 4352 5248 0) (f7 2176 2048 2176 2560 3200 4096 5248) (f7 1280 1152 1280 1664 2304 3200 4352) (f7 640 512 640 1024 1664 2560 3712) (f7 0 128 256 640 1280 2176 0) (f7 0 0 128 512 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 4608 6400 8704 0 0) (f7 0 2048 3328 5120 7424 10240 0) (f7 512 1280 2560 4352 6656 9472 12800) (f7 256 1024 2304 4096 6400 9216 12544) (f7 512 1280 2560 4352 6656 9472 12800) (f7 0 2048 3328 5120 7424 10240 0) (f7 0 0 4608 6400 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 409 2661 2494 0 0) (f7 0 (-610) (-4675) 1497 (-3113) (-268) 0) (f7 2535 (-4604) (-10815) 665 499 (-4072) 499) (f7 141 872 (-13673) (-16527) 0 166 141) (f7 883 373 (-126) (-292) (-166) 0 499) (f7 0 207 (-292) (-6420) (-292) 207 0) (f7 0 0 (-126) (-292) 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 409 295 2494 0 0) (f7 0 2827 1995 1497 1330 1164 0) (f7 637 (-3991) 1164 665 499 (-4072) 499) (f7 1703 872 (-13673) 166 0 166 333) (f7 1204 (-3765) (-10627) (-292) (-166) (-3847) 499) (f7 0 207 (-4397) (-5917) (-292) 207 0) (f7 0 0 (-126) (-292) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 (-5221) (-3505) (-445) 0 0) (f7 0 (-2405) 62 524 67 (-445) 0) (f7 (-4729) 52 564 (-651) 572 60 (-4962)) (f7 52 564 1076 572 60 512 0) (f7 564 89 594 (-651) 572 97 (-5151)) (f7 0 (-2460) 82 594 87 250 0) (f7 0 0 (-5076) (-3412) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 425 (-582) 430 0 0) (f7 0 (-250) (-87) (-594) (-82) 423 0) (f7 415 (-97) (-572) (-82) (-2080) (-89) (-564)) (f7 0 (-512) (-60) (-564) (-1076) (-564) (-52)) (f7 452 (-60) (-2080) (-3872) (-564) (-52) 460) (f7 0 445 (-67) (-524) (-62) 450 0) (f7 0 0 445 (-12) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-4668) (-3080) (-596) 0 0) (f7 0 (-601) (-25) 108 (-20) (-2289) 0) (f7 541 (-35) 541 (-1250) (-98) (-26) (-4409)) (f7 (-35) 541 (-1250) 541 0 446 (-130)) (f7 (-4119) 2 572 754 576 11 (-4597)) (f7 0 (-574) (-4) 178 0 (-2073) 0) (f7 0 0 (-580) (-398) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 576 398 580 0 0) (f7 0 565 0 (-178) 4 574 0) (f7 565 (-11) (-2378) (-754) (-572) (-2) (-544)) (f7 130 (-446) 0 (-6218) 4 (-541) 35) (f7 602 26 (-2378) 35 (-2378) 35 (-733)) (f7 0 596 20 (-108) 25 601 0) (f7 0 0 596 468 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 15 60 0 0) (f7 0 30 15 30 75 149 0) (f7 119 75 60 75 119 194 298) (f7 194 149 134 149 194 268 373) (f7 298 253 238 253 298 373 477) (f7 0 388 373 388 432 507 0) (f7 0 0 537 551 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 364 (-340) (-126) 0 0) (f7 0 (-828) 487 364 578 (-1009) 0) (f7 (-2384) 477 (-354) (-1762) (-354) 486 (-2617)) (f7 (-1431) 452 704 (-3170) 704 358 (-1525)) (f7 (-2327) 704 1408 (-1762) (-354) 523 (-2805)) (f7 0 (-883) 508 471 523 (-793) 0) (f7 0 0 (-196) (-1451) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 181 233 196 0 0) (f7 0 181 (-523) (-1699) (-803) 0 0) (f7 181 (-818) (-3953) (-6129) (-3953) (-704) (-72)) (f7 346 (-1617) (-6129) 0 (-6129) (-452) 252) (f7 218 (-781) (-3953) (-6129) (-3953) (-477) 227) (f7 0 126 (-578) (-1629) (-487) 217 0) (f7 0 0 126 340 0 0 0)
private def a0 : Fin 7 → ℤ := f7 (-983) (-1043) (-976) (-780) (-457) (-5) 574
private def a1 : Fin 7 → ℤ := f7 (-4) 0 4 7 11 14 18
private def a2 : Fin 7 → ℤ := f7 (-11) (-7) (-4) 0 4 7 11
private def a3 : Fin 7 → ℤ := f7 3916 3920 3923 3927 3930 3934 3937
private def a4 : Fin 7 → ℤ := f7 (-3937) (-3934) (-3930) (-3927) (-3923) (-3920) (-3916)
private def a5 : Fin 7 → ℤ := f7 (-7) (-4) 0 4 7 11 14
private def a6 : Fin 7 → ℤ := f7 (-21) (-25) (-21) (-11) (-7) (-4) 0
private def b0 : Fin 7 → ℤ := f7 2304 1600 1024 576 256 (-126) 0
private def b1 : Fin 7 → ℤ := f7 3504 3504 3504 3504 3504 3454 (-340)
private def b2 : Fin 7 → ℤ := f7 (-3770) (-3770) (-3770) (-3770) (-3815) (-3770) (-3809)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 266 266 0 266 266 266 266
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 157 105 52 0 (-188) 92 40
private def a8 : Fin 7 → ℤ := f7 0 (-52) (-105) (-157) (-346) (-65) (-118)
private def a9 : Fin 7 → ℤ := f7 (-12933) (-11973) (-11973) (-11973) (-11973) (-11973) (-15782)
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 11973 11973 11973 11721 11973 11973 11973
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 110 30 (-12) (-55) (-135) 0 (-80)
private def b8 : Fin 7 → ℤ := f7 110 30 (-12) (-55) (-135) 0 (-80)
private def b9 : Fin 7 → ℤ := f7 64 54 44 35 25 15 6
private def b10 : Fin 7 → ℤ := f7 58 48 39 (-392) 19 10 0
private def b11 : Fin 7 → ℤ := f7 0 (-10) (-19) (-29) (-39) (-48) (-58)
private def b12 : Fin 7 → ℤ := f7 48 39 29 19 10 0 (-10)
private def b13 : Fin 7 → ℤ := f7 0 (-10) (-19) (-29) (-39) (-48) (-58)
private def a14 : Fin 7 → ℤ := f7 (-246) (-118) 188 (-26) 0 127 434
private def a15 : Fin 7 → ℤ := f7 131 (-1174) 565 351 376 0 811
private def a16 : Fin 7 → ℤ := f7 5464 5400 5275 5211 5403 5979 6555
private def a17 : Fin 7 → ℤ := f7 (-5976) (-5400) (-5336) (-5272) (-5080) (-5016) (-4824)
private def b14 : Fin 7 → ℤ := f7 6112 5894 6282 6064 4724 5370 6017
private def b15 : Fin 7 → ℤ := f7 741 (-90) 911 694 (-646) 0 646
private def b16 : Fin 7 → ℤ := f7 (-5897) (-6378) (-6698) (-6826) (-6880) (-6560) (-5992)
private def b17 : Fin 7 → ℤ := f7 3926 5386 5460 5524 5587 5395 5331
private def a18 : Fin 7 → ℤ := f7 (-2372) 0 104 202 299 397 (-1714)
private def a19 : Fin 7 → ℤ := f7 (-690) (-593) (-495) (-397) (-495) (-397) (-299)
private def a20 : Fin 7 → ℤ := f7 (-196) (-293) (-196) (-98) 0 98 196
private def a21 : Fin 7 → ℤ := f7 (-202) (-104) 0 98 196 293 (-391)
private def a22 : Fin 7 → ℤ := f7 9097 8043 7373 7086 7184 7666 8532
private def a23 : Fin 7 → ℤ := f7 (-7057) (-7151) (-7246) (-7340) (-7434) (-7528) (-7623)
private def a24 : Fin 7 → ℤ := f7 377 283 188 94 0 (-94) (-188)
private def a25 : Fin 7 → ℤ := f7 (-1709) 471 347 283 188 94 (-188)
private def b18 : Fin 7 → ℤ := f7 7470 4604 2122 0 (-1738) (-5140) (-4014)
private def b19 : Fin 7 → ℤ := f7 (-4) 10 0 (-10) 4 18 9
private def b20 : Fin 7 → ℤ := f7 (-14) (-24) (-33) (-19) (-5) (-15) (-25)
private def b21 : Fin 7 → ℤ := f7 (-9) 5 (-4) (-14) 0 14 0
private def a26 : Fin 7 → ℤ := f7 474 154 0 37 (-122) 177 317
private def a27 : Fin 7 → ℤ := f7 (-343) (-23) 117 117 154 0 (-320)
private def a28 : Fin 7 → ℤ := f7 437 44 (-53) 0 0 140 460
private def b22 : Fin 7 → ℤ := f7 2978 2116 2131 2168 2599 4415 6603
private def b23 : Fin 7 → ℤ := f7 (-320) 0 53 105 231 (-89) (-357)
private def b24 : Fin 7 → ℤ := f7 (-17) (-337) (-657) (-479) (-427) (-373) (-53)
private def a29 : Fin 7 → ℤ := f7 (-10801) (-13662) (-10751) (-10829) (-10701) (-13731) (-10678)
private def a30 : Fin 7 → ℤ := f7 (-78) 50 (-28) 100 22 150 (-3045)
private def a31 : Fin 7 → ℤ := f7 (-4623) (-150) (-22) (-100) 28 (-50) 78
private def a32 : Fin 7 → ℤ := f7 (-3744) (-556) (-634) (-506) (-584) (-456) (-534)
private def a33 : Fin 7 → ℤ := f7 406 328 456 378 506 78 556
private def b25 : Fin 7 → ℤ := f7 0 (-128) (-4512) (-6498) (-312) (-440) (-368)
private def b26 : Fin 7 → ℤ := f7 32 104 0 72 (-56) 16 (-112)
private def b27 : Fin 7 → ℤ := f7 17 (-88) (-16) (-144) (-72) (-200) (-128)
private def b28 : Fin 7 → ℤ := f7 0 2348 2244 2316 2188 2260 2132
private def b29 : Fin 7 → ℤ := f7 (-2188) (-2316) (-2444) (-2372) (-2300) (-2404) (-2332)
private def a34 : Fin 7 → ℤ := f7 0 3188 3089 3204 3089 3260 3144
private def a35 : Fin 7 → ℤ := f7 (-1057) (-942) (-1041) (-925) (-1041) (-870) (-985)
private def a36 : Fin 7 → ℤ := f7 (-2219) (-2335) (-2492) (-2318) (-2202) (-2263) (-2147)
private def b30 : Fin 7 → ℤ := f7 0 121 (-51) 56 (-51) 70 (-22)
private def b31 : Fin 7 → ℤ := f7 (-510) (-403) (-624) (-469) (-561) (-440) (-547)
private def b32 : Fin 7 → ℤ := f7 491 384 0 318 440 347 454
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a30 (xIdx s) + b26 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b19 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m2 s + a31 (xIdx s) + b27 (yIdx s)
  | 10 => a27 (xIdx s) + b23 (yIdx s)
  | 12 => a34 (xIdx s) + b30 (yIdx s)
  | 13 => a19 (xIdx s) + a22 (xIdx s) + b18 (yIdx s)
  | 14 => m3 s + a3 (xIdx s) + a11 (xIdx s) + a29 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 15 => m4 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 21 => m10 s + a26 (xIdx s) + b22 (yIdx s)
  | 22 => m11 s
  | 24 => a32 (xIdx s) + b28 (yIdx s)
  | 25 => a35 (xIdx s) + b31 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m5 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b24 (yIdx s)
  | 33 => m7 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a33 (xIdx s) + b20 (yIdx s) + b29 (yIdx s)
  | 37 => m9 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a36 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b32 (yIdx s)
  | 45 => m12 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 46 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 3)) && (!(i.val == 7 && s.val == 4))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 11 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 82 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 64 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 41 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 82 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m10 s0 - 3 * ((6 + X s0) ^ 2 + (2 + Y s0) ^ 2) ≤ 107 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 16 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -962 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 36 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -52 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 22 * s ^ 2), (7, a16, 2, fun s => 32 * s ^ 2), (3, a17, 4, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 736 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-4), fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 24 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 0, fun s => 48 * s ^ 2), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 23 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -62 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, 6, fun _ => 0), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 591 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -10751 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 16 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 36 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 4 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 22 * s ^ 2), (7, b16, 0, fun s => 32 * s ^ 2), (3, b17, 6, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 5296 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b18, (-10), fun s => 48 * s ^ 2), (6, b19, 6, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 3 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -4789 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b22, 2, fun s => 76 * s ^ 2), (10, b23, 0, fun _ => 0), (32, b24, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1775 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 8, fun _ => 0), (4, b26, 0, fun _ => 0), (9, b27, 0, fun _ => 0), (24, b28, 0, fun _ => 0), (34, b29, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 928535 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 910122 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 46) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_7_3 : q 7 ≠ 3) (hne_7_4 : q 7 ≠ 4) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 3)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 3) = false := beq_false_of_ne (fun e => hne_7_3 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 7 && (q i).val == 4)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 4) = false := beq_false_of_ne (fun e => hne_7_4 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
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
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1838657 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 82 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_15 : m3 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 41 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 82 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m10 (q 21) - 3 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 107 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_46, Yf_46]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (16 * Sx q 6 ^ 2) ≤ -962 := by
    convert chainVal_zero_le_dpList xq sx0 (-962) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (36 * Sx q 9 ^ 2) ≤ -52 := by
    convert chainVal_zero_le_dpList xq sx1 (-52) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (22 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 736 := by
    convert chainVal_zero_le_dpList xq sx2 736 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_46, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (48 * Sx q 14 ^ 2 + 23 * Sx q 7 ^ 2) ≤ -62 := by
    convert chainVal_zero_le_dpList xq sx4 (-62) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ 591 := by
    convert chainVal_zero_le_dpList xq sx5 591 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_46]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ -10751 := by
    convert chainVal_zero_le_dpList xq sx6 (-10751) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (16 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (36 * Sy q 9 ^ 2 + 2 * Sy q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy1 4 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (22 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 5296 := by
    convert chainVal_zero_le_dpList yq sy2 5296 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_46, Yf_0]; ring
  have hcy_4 : (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (48 * Sy q 14 ^ 2 + 3 * Sy q 7 ^ 2) ≤ -4789 := by
    convert chainVal_zero_le_dpList yq sy4 (-4789) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_5 : (b22 (yq 21) + b23 (yq 10) + b24 (yq 32)) - (76 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 1775 := by
    convert chainVal_zero_le_dpList yq sy5 1775 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_46]; ring
  have hcy_6 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 9) + b28 (yq 24) + b29 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 14)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 21)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 21) + b23 (yq 10) + b24 (yq 32)) + (b25 (yq 14) + b26 (yq 4) + b27 (yq 9) + b28 (yq 24) + b29 (yq 34)) + (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b26 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b19 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a31 (xq 9) + b27 (yq 9)) + (a27 (xq 10) + b23 (yq 10)) + 0 + (a34 (xq 12) + b30 (yq 12)) + (a19 (xq 13) + a22 (xq 13) + b18 (yq 13)) + (m3 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b25 (yq 14)) + (m4 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + (m10 (q 21) + a26 (xq 21) + b22 (yq 21)) + (m11 (q 22)) + 0 + (a32 (xq 24) + b28 (yq 24)) + (a35 (xq 25) + b31 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a28 (xq 32) + b5 (yq 32) + b12 (yq 32) + b24 (yq 32)) + (m7 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a33 (xq 34) + b20 (yq 34) + b29 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a36 (xq 38) + b6 (yq 38) + b13 (yq 38) + b32 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48)) = _; abel
  have hbud : (11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 41 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 3 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 6 ^ 2 + 36 * Sx q 9 ^ 2 + 22 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 24 * Sx q 7 ^ 2 + 48 * Sx q 14 ^ 2 + 23 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 6 ^ 2 + 36 * Sy q 9 ^ 2 + 2 * Sy q 3 ^ 2 + 22 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 48 * Sy q 14 ^ 2 + 3 * Sy q 7 ^ 2 + 76 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_4, hcy_5, hcy_6, hcy_7]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-12065) (-5921) (-2953) 4036 (-1715) 0 1915) (f7 27405 1 128000 1915 267904 (-1886) 0) (f7 1 54597 (-5765) 271232 (-3205) 274560 244608) (f7 1 (-3337) 463104 (-1238) 14204 1 261248) (f7 (-12065) 327808 (-12065) 60223 1 10383 31300) (f7 467712 (-12065) 12943 22811 314496 (-12065) 472320) (f7 (-12065) 200960 284544 25789 (-12065) 518400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 127682 112024 128541 0 0) (f7 0 96706 57069 46251 57488 98569 0) (f7 126884 57069 24609 18337 24609 57605 129530) (f7 111446 45236 18337 12065 18337 46487 113259) (f7 126407 56817 24609 18337 24609 57354 130283) (f7 0 0 56935 45330 57354 96992 0) (f7 0 0 0 111044 128409 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 482 964 482 0 0) (f7 0 2345 964 482 0 482 0) (f7 1381 898 (-482) (-17564) (-8659) 0 1446) (f7 898 416 (-19657) (-1446) (-17720) (-4214) 1929) (f7 416 (-66) (-482) (-964) (-482) 964 3375) (f7 0 0 898 482 964 2411 0) (f7 0 0 0 2827 404 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 482 (-767) 0 0) (f7 0 1863 482 0 (-482) 0 0) (f7 898 416 (-964) (-1446) (-964) (-482) 964) (f7 416 (-66) (-1446) (-1929) (-18110) (-4696) 1446) (f7 (-66) (-548) (-964) (-1446) (-964) 482 2893) (f7 0 0 416 0 482 1929 0) (f7 0 0 0 2345 2893 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 34560 26112 19200 0 0) (f7 0 40704 30720 22272 15360 9984 0) (f7 49920 38400 28416 19968 13056 7680 3840) (f7 49152 37632 27648 19200 12288 6912 3072) (f7 49920 38400 28416 19968 13056 7680 3840) (f7 0 0 30720 22272 15360 9984 0) (f7 0 0 0 26112 19200 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 18432 25600 34816 0 0) (f7 0 8192 13312 20480 29696 40960 0) (f7 2048 5120 10240 17408 26624 37888 51200) (f7 1024 4096 9216 16384 25600 36864 50176) (f7 2048 5120 10240 17408 26624 37888 51200) (f7 0 0 13312 20480 29696 40960 0) (f7 0 0 0 25600 34816 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 13040 400 6520 0 0) (f7 0 13040 (-20698) 4890 2445 1630 0) (f7 4894 (-3838) 4890 2445 0 (-815) 0) (f7 8570 4495 2050 0 (-815) (-1630) (-815)) (f7 6125 2050 (-395) (-1210) (-1630) (-815) 0) (f7 0 0 (-17594) (-2025) (-1210) (-395) 0) (f7 0 0 0 (-1210) (-395) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 13040 8965 6520 0 0) (f7 0 13040 (-20698) 4890 (-20519) 1630 0) (f7 4894 (-3838) 4890 (-56065) (-44156) (-815) 0) (f7 8570 4495 (-55568) (-66879) (-815) (-1630) (-815)) (f7 6125 (-2834) (-44001) (-1210) (-43403) (-815) 0) (f7 0 0 (-1210) (-23571) (-1210) (-395) 0) (f7 0 0 0 (-1210) (-395) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 (-1511) (-95) 1953 0 0) (f7 0 (-7997) 537 1953 118 2048 0) (f7 (-17439) 537 2585 (-2204) 2048 0 (-20085)) (f7 (-12369) 2585 4633 (-6300) 3907 1859 (-14182)) (f7 (-16962) 788 2718 (-2204) 2299 251 (-20838)) (f7 0 0 670 2299 251 (-1797) 0) (f7 0 0 0 (-11966) (-18964) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-3665) (-251) 1378 0 0) (f7 0 1797 (-251) (-2299) (-670) 1260 0) (f7 (-2867) (-251) (-2299) (-15279) (-8111) (-788) (-5513)) (f7 189 (-1859) (-3907) (-22447) (-15279) (-2585) (-2682)) (f7 2048 0 (-2048) (-15279) (-8111) (-537) 1511) (f7 0 0 (-118) (-1953) (-537) 1511 0) (f7 0 0 0 95 1511 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 474 (-1830) (-16536) 0 0) (f7 0 (-6461) 537 474 118 2304 0) (f7 0 537 2841 (-4252) 356 0 (-17525)) (f7 (-815) 1489 5145 0 (-4252) 307 (-1997)) (f7 (-1516) 788 2841 4007 356 251 307) (f7 0 0 670 1703 251 (-2053) 0) (f7 0 0 0 (-601) (-2053) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 2053 601 1634 0 0) (f7 0 2053 (-251) (-1703) (-670) 104 0) (f7 (-307) (-251) (-1703) (-4007) (-2841) (-788) 1516) (f7 1997 (-2371) (-17327) (-2841) (-17327) (-3621) 815) (f7 170 0 (-9647) (-17327) (-9647) (-537) 0) (f7 0 0 (-118) (-474) (-537) 1767 0) (f7 0 0 0 1830 (-1832) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 39994 39912 39885 0 0) (f7 0 40158 40021 39939 39912 39939 0) (f7 40432 40240 40103 40021 39994 40021 40103) (f7 40568 40377 40240 40158 40131 40158 40240) (f7 40760 40568 40432 40350 40322 40350 40432) (f7 0 0 40678 40596 40568 40596 0) (f7 0 0 0 40897 40869 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 4438 (-1551) 4702 0 0) (f7 0 2972 5788 4702 7366 0 0) (f7 6312 5788 2536 0 4550 5252 (-7153)) (f7 4264 7080 7366 10182 7366 4550 (-2786)) (f7 4550 7366 10182 0 4550 5503 2913) (f7 0 0 7366 5623 5503 2687 0) (f7 0 0 0 2807 2687 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-2687) (-2807) (-4550) 0 0) (f7 0 (-2687) (-5503) (-5623) (-8396) (-4550) 0) (f7 (-2913) (-7977) (-4550) (-29150) (-20446) (-7366) (-4550)) (f7 (-1734) (-4550) (-7366) (-4550) (-7366) (-7080) (-4264)) (f7 (-2436) (-5252) (-4550) (-29150) (-20446) (-5788) (-6312)) (f7 0 0 (-7366) (-4702) (-5788) (-2972) 0) (f7 0 0 0 (-1886) (-4438) 0 0)
private def a0 : Fin 7 → ℤ := f7 25320 25064 25320 26088 24567 29160 31464
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 (-1151) 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 (-39283) (-50480) (-39283) (-41093) (-39283) (-39283) (-39283)
private def a4 : Fin 7 → ℤ := f7 39283 39283 38132 39283 39283 39283 39283
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 9216 6400 4096 1856 1024 256 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 (-26148) (-26148) (-26148) (-26148) (-26148) (-26148) (-26148)
private def b5 : Fin 7 → ℤ := f7 26148 26148 26148 26148 26148 26148 26148
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 271 0 (-27) (-53) (-324) (-351) (-378)
private def a8 : Fin 7 → ℤ := f7 1170 899 872 846 575 548 288
private def a9 : Fin 7 → ℤ := f7 (-1766) (-935) (-920) (-935) (-920) (-905) (-14779)
private def a10 : Fin 7 → ℤ := f7 0 15 30 45 30 45 59
private def a11 : Fin 7 → ℤ := f7 (-30) (-15) 0 (-15) 0 15 (-10894)
private def a12 : Fin 7 → ℤ := f7 (-15) (-30) (-15) 0 15 30 45
private def a13 : Fin 7 → ℤ := f7 0 (-15) 0 15 30 45 59
private def b7 : Fin 7 → ℤ := f7 15581 14613 15581 14613 13644 14613 12737
private def b8 : Fin 7 → ℤ := f7 2028 1060 92 1060 0 1060 (-815)
private def b9 : Fin 7 → ℤ := f7 192 192 0 0 0 (-256) (-10718)
private def b10 : Fin 7 → ℤ := f7 448 207 192 192 (-5) 0 0
private def b11 : Fin 7 → ℤ := f7 (-2255) (-2511) (-2796) (-2781) (-2973) (-3023) (-3037)
private def b12 : Fin 7 → ℤ := f7 448 256 241 256 0 (-256) 0
private def b13 : Fin 7 → ℤ := f7 512 256 0 256 0 64 49
private def a14 : Fin 7 → ℤ := f7 (-198) 638 1474 0 721 (-2333) 2393
private def a15 : Fin 7 → ℤ := f7 (-9892) (-4599) (-3763) (-5238) (-4517) (-7570) (-2845)
private def a16 : Fin 7 → ℤ := f7 2063 1295 1310 542 1310 2773 3285
private def a17 : Fin 7 → ℤ := f7 (-6330) (-1295) (-1551) (-2134) (-527) 753 (-2063)
private def b14 : Fin 7 → ℤ := f7 (-2248) (-16500) 1195 218 598 (-379) 0
private def b15 : Fin 7 → ℤ := f7 (-2637) (-16889) 807 (-170) 209 (-768) (-389)
private def b16 : Fin 7 → ℤ := f7 0 (-1502) (-2270) (-2099) (-2867) (-2697) (-1793)
private def b17 : Fin 7 → ℤ := f7 734 2526 2270 2014 2048 2304 2048
private def a18 : Fin 7 → ℤ := f7 (-8321) 0 15 82 148 133 (-7340)
private def a19 : Fin 7 → ℤ := f7 (-15448) (-998) (-931) (-916) (-1684) (-8627) (-14467)
private def a20 : Fin 7 → ℤ := f7 783 15 0 (-15) 0 67 133
private def a21 : Fin 7 → ℤ := f7 (-1669) 635 532 716 783 768 0
private def b18 : Fin 7 → ℤ := f7 (-597) (-640) (-743) (-785) (-1073) (-1176) (-1219)
private def b19 : Fin 7 → ℤ := f7 622 395 291 (-7273) 146 43 0
private def b20 : Fin 7 → ℤ := f7 682 395 291 249 146 103 0
private def b21 : Fin 7 → ℤ := f7 331 640 537 494 206 103 (-206)
private def b22 : Fin 7 → ℤ := f7 37801 37801 37801 37801 37801 37801 37801
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-8937)
private def a22 : Fin 7 → ℤ := f7 1280 0 (-492) (-1382) (-1574) 921 2083
private def a23 : Fin 7 → ℤ := f7 (-3722) (-2442) (-1280) (-885) (-1029) (-1521) (-2801)
private def a24 : Fin 7 → ℤ := f7 1521 241 (-251) (-512) 0 1162 2442
private def b26 : Fin 7 → ℤ := f7 11275 (-673) 1284 0 534 (-2316) 1099
private def b27 : Fin 7 → ℤ := f7 (-1758) (-698) 618 (-156) 0 (-1280) (-2560)
private def b28 : Fin 7 → ℤ := f7 1862 582 (-698) (-542) (-1315) (-35) 1060
private def a25 : Fin 7 → ℤ := f7 (-1193) (-954) (-716) (-477) (-239) (-31031) (-716)
private def a26 : Fin 7 → ℤ := f7 (-716) (-477) (-239) 0 239 477 716
private def a27 : Fin 7 → ℤ := f7 (-1193) (-954) (-716) (-477) (-239) 0 (-716)
private def a28 : Fin 7 → ℤ := f7 716 954 1193 1431 1670 1909 2147
private def b29 : Fin 7 → ℤ := f7 93802 93445 93089 79463 76463 92194 91838
private def b30 : Fin 7 → ℤ := f7 356 0 (-356) (-538) (-894) (-1251) (-1607)
private def b31 : Fin 7 → ℤ := f7 356 0 (-356) (-538) (-894) (-1251) (-13623)
private def b32 : Fin 7 → ℤ := f7 2501 679 1788 1432 1075 894 538
private def a29 : Fin 7 → ℤ := f7 0 405 (-8) 526 243 1204 791
private def a30 : Fin 7 → ℤ := f7 (-1798) (-1204) (-1617) (-1212) (-1495) (-534) (-817)
private def a31 : Fin 7 → ℤ := f7 291 8 413 0 0 678 1212
private def b33 : Fin 7 → ℤ := f7 0 (-356) (-772) (-1128) (-955) (-1311) (-1668)
private def b34 : Fin 7 → ℤ := f7 1131 1910 1495 1138 782 955 598
private def b35 : Fin 7 → ℤ := f7 0 173 (-242) (-598) (-955) (-782) (-1138)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a26 (xIdx s) + b30 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => a23 (xIdx s) + b27 (yIdx s)
  | 12 => a29 (xIdx s) + b33 (yIdx s)
  | 13 => m2 s + a19 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m3 s + a3 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b29 (yIdx s)
  | 15 => m4 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 21 => m10 s + a22 (xIdx s) + b26 (yIdx s)
  | 22 => m11 s
  | 24 => a27 (xIdx s) + b31 (yIdx s)
  | 25 => a30 (xIdx s) + b34 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m5 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a24 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 33 => m7 s
  | 34 => a20 (xIdx s) + a28 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b32 (yIdx s)
  | 37 => m9 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 45 => m12 s
  | 48 => a21 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 36 && s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 44 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 120 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 438 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 192 * ((0 + X s0) ^ 2 + (-10 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 256 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 203 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -1971 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m10 s0 - 6 * ((6 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 40009 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 64 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 25064 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 71 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 3 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 6 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 52 * s ^ 2), (7, a16, 2, fun s => 128 * s ^ 2), (3, a17, 4, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -2324 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-4), fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 192 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a22, 6, fun _ => 0), (10, a23, 0, fun _ => 0), (32, a24, 0, fun s => 320 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a25, 0, fun _ => 0), (4, a26, 4, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 128 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 384 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 64 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 71 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 64 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 14614 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 52 * s ^ 2), (7, b16, 0, fun s => 128 * s ^ 2), (3, b17, 2, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 10 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, (-4), fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 25 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 4 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, (-10), fun _ => 0), (6, b23, 6, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 37801 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b26, (-2), fun s => 195 * s ^ 2), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 320 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -145 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun _ => 0), (4, b30, (-4), fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 128 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 93802 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 384 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 4653947 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2462620 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 36) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 44) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7116567 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 120 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 438 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : m2 (q 13) - 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_1, Xf_42, Yf_1, Yf_42]; linarith
  have h2d_15 : m3 (q 14) - 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 203 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -1971 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m10 (q 21) - 6 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 40009 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_44, Yf_44]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (64 * Sx q 6 ^ 2) ≤ 25064 := by
    convert chainVal_zero_le_dpList xq sx0 25064 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (71 * Sx q 9 ^ 2 + 3 * Sx q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx1 6 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (52 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ -2324 := by
    convert chainVal_zero_le_dpList xq sx2 (-2324) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_44, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (192 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_5 : (a22 (xq 21) + a23 (xq 10) + a24 (xq 32)) - (320 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_44]; ring
  have hcx_6 : (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (64 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (71 * Sy q 9 ^ 2 + 64 * Sy q 3 ^ 2) ≤ 14614 := by
    convert chainVal_zero_le_dpList yq sy1 14614 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (52 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList yq sy2 10 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_44, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (25 * Sy q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy3 4 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (0) ≤ 37801 := by
    convert chainVal_zero_le_dpList yq sy4 37801 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) - (195 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2) ≤ -145 := by
    convert chainVal_zero_le_dpList yq sy5 (-145) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_44]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) - (128 * Sy q 5 ^ 2) ≤ 93802 := by
    convert chainVal_zero_le_dpList yq sy6 93802 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy7 1 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 13)) + (m3 (q 14)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 21)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 21) + a23 (xq 10) + a24 (xq 32)) + (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a26 (xq 4) + b30 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (a23 (xq 10) + b27 (yq 10)) + 0 + (a29 (xq 12) + b33 (yq 12)) + (m2 (q 13) + a19 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m3 (q 14) + a3 (xq 14) + a11 (xq 14) + a25 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m4 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + (m10 (q 21) + a22 (xq 21) + b26 (yq 21)) + (m11 (q 22)) + 0 + (a27 (xq 24) + b31 (yq 24)) + (a30 (xq 25) + b34 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a24 (xq 32) + b5 (yq 32) + b12 (yq 32) + b28 (yq 32)) + (m7 (q 33)) + (a20 (xq 34) + a28 (xq 34) + b20 (yq 34) + b24 (yq 34) + b32 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a21 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (120 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 203 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 6 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 64 * Sx q 6 ^ 2 + 71 * Sx q 9 ^ 2 + 3 * Sx q 3 ^ 2 + 52 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 192 * Sx q 7 ^ 2 + 320 * Sx q 11 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 64 * Sy q 6 ^ 2 + 71 * Sy q 9 ^ 2 + 64 * Sy q 3 ^ 2 + 52 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 25 * Sy q 7 ^ 2 + 195 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 3328 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-54079) (-29503) 0 18679 (-56160) 1 5917) (f7 101028 0 576000 4924 1071616 1 1) (f7 0 213779 (-25600) 1084928 (-6051) 1098240 978432) (f7 1 14387 1852416 (-5484) 54432 49528 1044992) (f7 (-54079) 1311232 (-54079) 220390 102799 35932 125638) (f7 1870848 (-54079) 36864 82418 1257984 (-54079) 1889280) (f7 (-54079) 803840 1138176 67341 (-54079) 2073600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 515265 452600 518820 0 0) (f7 0 391361 232868 189020 234958 395146 0) (f7 511169 232868 104255 79167 104255 234958 520074) (f7 447841 185558 79167 54079 79167 188769 455050) (f7 509171 230870 104255 79167 104255 232960 521812) (f7 0 389363 230870 186368 232960 391453 0) (f7 0 0 0 0 521812 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 9514 11892 9514 0 0) (f7 0 15138 11892 9514 7135 9514 0) (f7 19028 11064 4757 2378 4757 7135 6509) (f7 16649 9514 2378 0 2378 (-11526) 16649) (f7 14271 11892 4757 2378 4757 11892 (-3941)) (f7 0 14271 11892 9514 11892 19028 0) (f7 0 0 0 0 23785 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 2378 0 (-2378) 0 0) (f7 0 11892 4757 (-22661) (-4757) (-2378) 0) (f7 7135 4757 1512 (-4757) (-7135) (-4757) 2378) (f7 4757 2378 (-867) (-3245) (-4757) (-2378) 4757) (f7 2378 (-4730) 1512 (-867) (-42520) 4757 11892) (f7 0 2378 4757 6269 8647 (-1550) 0) (f7 0 0 0 0 20540 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 138240 104448 76800 0 0) (f7 0 162816 122880 89088 61440 39936 0) (f7 199680 153600 113664 79872 52224 30720 15360) (f7 196608 150528 110592 76800 49152 27648 12288) (f7 199680 153600 113664 79872 52224 30720 15360) (f7 0 162816 122880 89088 61440 39936 0) (f7 0 0 0 0 76800 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 73728 102400 139264 0 0) (f7 0 32768 53248 81920 118784 163840 0) (f7 8192 20480 40960 69632 106496 151552 204800) (f7 4096 16384 36864 65536 102400 147456 200704) (f7 8192 20480 40960 69632 106496 151552 204800) (f7 0 32768 53248 81920 118784 163840 0) (f7 0 0 0 0 139264 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 51475 (-4633) 27251 0 0) (f7 0 9394 36335 21196 12112 9084 0) (f7 51475 (-81861) 27251 (-223383) 3028 (-80476) 3028) (f7 18793 (-102604) 12112 (-266347) (-219774) (-3028) 0) (f7 27251 (-78126) (-176810) 0 3028 0 3028) (f7 0 9084 0 (-3028) 0 (-10578) 0) (f7 0 0 0 0 3028 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 (-403) (-7661) 24223 0 0) (f7 0 54503 33307 (-113677) (-87953) (-21105) 0) (f7 48447 33307 (-181575) (-226411) (-179838) (-3028) 0) (f7 33307 18168 9084 6056 (-227053) (-6056) (-3028)) (f7 24223 9084 (-179838) (-3028) 0 (-3028) 0) (f7 0 6056 (-3028) (-6056) (-3028) (-6056) 0) (f7 0 0 0 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 (-8100) 0 6194 0 0) (f7 0 (-33985) 92 6194 (-1998) (-10190) 0) (f7 (-70849) 92 8284 14386 6194 (-1998) (-8259)) (f7 0 8192 16384 22578 0 6194 (-67)) (f7 (-6102) 2090 10282 16384 8192 0 (-8192)) (f7 0 (-31987) 2090 8192 0 (-8192) 0) (f7 0 0 0 0 (-8192) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 8192 0 6102 0 0) (f7 0 8192 0 (-8192) (-2090) 6102 0) (f7 8192 0 (-32667) (-61339) (-32667) (-2090) 6102) (f7 67 (-6194) (-14386) (-8192) (-61339) (-8192) 0) (f7 8259 1998 (-6194) (-61339) (-8284) (-92) 8100) (f7 0 10190 1998 (-6194) (-92) 8100 0) (f7 0 0 0 0 8100 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-18432) (-9216) (-77568) 0 0) (f7 0 (-37149) (-9216) (-2090) (-11306) (-20522) 0) (f7 (-69917) (-9216) 0 (-1947) (-11163) (-11306) (-78823)) (f7 (-50109) (-1142) 9216 (-92) (-9308) (-8351) (-17567)) (f7 (-1142) (-7218) 1998 9124 (-92) (-9308) (-80560)) (f7 0 (-14454) (-7218) (-6236) (-9308) (-18524) 0) (f7 0 0 0 0 (-18524) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 18524 15452 16434 0 0) (f7 0 18524 9308 92 7218 14454 0) (f7 18524 9308 (-29503) (-60223) (-1998) 7218 1142) (f7 17567 8351 9308 (-90943) (-60223) 0 10358) (f7 20522 11306 11163 (-60223) (-29503) 9216 18432) (f7 0 20522 11306 0 9216 18432 0) (f7 0 0 0 0 18432 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 5594 1399 0 0 0) (f7 0 13986 6993 2797 1399 2797 0) (f7 27971 18181 11188 6993 5594 6993 11188) (f7 34964 25174 18181 13986 12587 13986 18181) (f7 44754 34964 27971 23775 22377 23775 27971) (f7 0 47551 40558 36362 34964 36362 0) (f7 0 0 0 0 50348 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-20438) (-38442) 0 0 0) (f7 0 (-20438) (-9174) (-12943) (-11264) (-22528) 0) (f7 (-9887) (-9174) (-16745) (-45937) 0 (-11264) (-58301)) (f7 (-20744) (-9480) (-5481) 5783 (-1427) (-12691) (-23955)) (f7 (-16745) (-5481) 5783 (-5481) 1998 (-9266) (-60038)) (f7 0 (-16745) (-5481) (-10290) (-9266) (-24912) 0) (f7 0 0 0 0 (-20530) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 20530 21554 16745 0 0) (f7 0 20530 9266 10290 5481 16745 0) (f7 20530 9266 (-51788) 5481 (-51788) 5481 16745) (f7 23955 12691 (-86604) (-121420) (-86604) (-16493) 20744) (f7 22528 11264 0 5481 16745 9174 9887) (f7 0 22528 11264 (-14093) 9174 20438 0) (f7 0 0 0 0 20438 0 0)
private def a0 : Fin 7 → ℤ := f7 1024 0 1024 4096 (-713) 16384 25600
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 (-5938) 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-5938) 0 (-2814) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 135682 124013 114392 106819 101294 97817 96388
private def b1 : Fin 7 → ℤ := f7 (-50401) (-50806) (-51210) (-51615) (-52020) (-52425) (-52830)
private def b2 : Fin 7 → ℤ := f7 48376 47971 45360 47161 40077 46351 45946
private def b3 : Fin 7 → ℤ := f7 405 0 (-405) (-810) (-1215) (-1620) (-2025)
private def b4 : Fin 7 → ℤ := f7 4860 4455 4050 3645 (-3439) 2835 2430
private def b5 : Fin 7 → ℤ := f7 2430 2025 1620 1215 810 405 0
private def b6 : Fin 7 → ℤ := f7 0 (-1215) (-1620) (-1215) (-1620) (-2025) (-2430)
private def a7 : Fin 7 → ℤ := f7 (-90) 1990 0 2081 2774 4855 2864
private def a8 : Fin 7 → ℤ := f7 (-90) 1990 0 2081 2774 4855 (-26001)
private def a9 : Fin 7 → ℤ := f7 (-25195) 31024 33677 33677 33677 33677 (-52104)
private def a10 : Fin 7 → ℤ := f7 0 2652 2652 2652 2652 2652 2652
private def a11 : Fin 7 → ℤ := f7 (-38981) (-38981) (-38981) (-38981) (-38981) (-38981) (-38981)
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 (-3458) (-1804) (-1729) (-74) 0 1655 1729
private def b8 : Fin 7 → ℤ := f7 2423 4077 4152 5806 5881 7535 (-152)
private def b9 : Fin 7 → ℤ := f7 (-2636) (-2541) (-3160) (-2541) (-2967) (-3586) (-3685)
private def b10 : Fin 7 → ℤ := f7 758 332 (-94) (-2875) (-1618) 0 (-619)
private def b11 : Fin 7 → ℤ := f7 0 (-619) (-1238) (-1735) (-1570) (-2189) (-2354)
private def b12 : Fin 7 → ℤ := f7 0 (-619) (-1045) (-1144) (-1570) (-951) (-1570)
private def b13 : Fin 7 → ℤ := f7 2189 1570 1144 1763 1144 1238 619
private def a14 : Fin 7 → ℤ := f7 7926 (-20841) 6188 0 4451 2514 2713
private def a15 : Fin 7 → ℤ := f7 3674 2069 1937 0 199 (-1737) (-1538)
private def a16 : Fin 7 → ℤ := f7 4251 1179 311 (-558) 2514 5586 4717
private def a17 : Fin 7 → ℤ := f7 (-24261) (-4251) (-5275) (-4251) (-1179) 3941 (-5275)
private def b14 : Fin 7 → ℤ := f7 (-12252) 227 2806 (-1511) 1068 (-3248) (-669)
private def b15 : Fin 7 → ℤ := f7 (-11583) (-20151) 3475 (-841) 1737 (-2579) 0
private def b16 : Fin 7 → ℤ := f7 9258 2048 (-1024) 0 (-2761) (-1737) 4046
private def b17 : Fin 7 → ℤ := f7 2409 2048 1024 (-42) (-1066) (-42) 3030
private def a18 : Fin 7 → ℤ := f7 0 (-3735) 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 (-120161) (-91799) 0 (-30409) 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 1737 (-3693) 1737 1737 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 (-1737) (-1737) (-1737) (-1737) (-3475)
private def a24 : Fin 7 → ℤ := f7 1737 0 0 0 0 (-1737) (-1737)
private def a25 : Fin 7 → ℤ := f7 (-3475) 1737 0 0 0 0 (-5212)
private def b22 : Fin 7 → ℤ := f7 115276 145878 145878 145878 83603 143788 143788
private def b23 : Fin 7 → ℤ := f7 (-32692) (-2090) (-2090) (-4180) (-4180) (-4180) (-6270)
private def b24 : Fin 7 → ℤ := f7 4180 2090 2090 2090 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 2090 2090 0 0 0 (-10450)
private def a26 : Fin 7 → ℤ := f7 19650 14530 10065 0 (-8455) (-15342) 22302
private def a27 : Fin 7 → ℤ := f7 (-5120) 0 5120 5741 7118 2652 (-2468)
private def a28 : Fin 7 → ℤ := f7 2468 (-2652) (-7118) (-5741) (-5120) 0 5120
private def b26 : Fin 7 → ℤ := f7 164989 151701 140451 139216 142490 132294 139632
private def b27 : Fin 7 → ℤ := f7 (-19071) (-13951) (-9951) (-11672) (-12041) (-17161) (-22281)
private def b28 : Fin 7 → ℤ := f7 10240 2703 0 (-369) (-3806) 1910 7030
private def a29 : Fin 7 → ℤ := f7 282355 237239 284353 279586 286351 239236 288348
private def a30 : Fin 7 → ℤ := f7 (-4046) (-1998) (-2048) 0 (-50) 1998 (-72656)
private def a31 : Fin 7 → ℤ := f7 (-10039) (-7991) (-8041) (-5993) (-6043) (-3995) (-4046)
private def a32 : Fin 7 → ℤ := f7 4046 141 6043 5993 8041 7991 10039
private def b29 : Fin 7 → ℤ := f7 (-43218) (-44231) (-44964) (-45696) (-176753) (-47161) (-48174)
private def b30 : Fin 7 → ℤ := f7 0 44682 43950 43218 42204 41472 40740
private def b31 : Fin 7 → ℤ := f7 (-44682) 0 (-732) (-1465) (-2197) (-3210) (-3943)
private def b32 : Fin 7 → ℤ := f7 3210 2197 1465 732 0 (-732) (-1465)
private def a33 : Fin 7 → ℤ := f7 (-44498) 1481 1309 1137 0 4134 2996
private def a34 : Fin 7 → ℤ := f7 1481 344 172 0 (-5523) 2996 1859
private def a35 : Fin 7 → ℤ := f7 1481 344 (-3425) 0 (-1427) 2996 (-1721)
private def b33 : Fin 7 → ℤ := f7 (-12943) (-12615) (-16749) (-16422) (-17215) (-15360) (-16153)
private def b34 : Fin 7 → ℤ := f7 0 327 (-3806) (-3479) (-4272) (-2417) (-3210)
private def b35 : Fin 7 → ℤ := f7 6690 5896 353 2090 (-2992) 3152 3479
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => a27 (xIdx s) + b27 (yIdx s)
  | 12 => a33 (xIdx s) + b33 (yIdx s)
  | 13 => m2 s + a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m3 s + a3 (xIdx s) + a11 (xIdx s) + a29 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b29 (yIdx s)
  | 15 => m4 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 21 => m10 s + a26 (xIdx s) + b26 (yIdx s)
  | 22 => m11 s
  | 24 => a31 (xIdx s) + b31 (yIdx s)
  | 25 => a34 (xIdx s) + b34 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m5 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 33 => m7 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a32 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b32 (yIdx s)
  | 37 => m9 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a35 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 45 => m12 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 45 && s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 44 && s.val != 47 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 594 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 11918 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 768 * ((0 + X s0) ^ 2 + (-10 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 1024 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 756 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -2949 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m10 s0 - 349 * ((6 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 92 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 256 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 173 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1425 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 267 * s ^ 2), (7, a16, 2, fun s => 512 * s ^ 2), (3, a17, 4, fun s => 256 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -1226 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-4), fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 0, fun _ => 0), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 434 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, 6, fun _ => 0), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 1280 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 19651 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 6, fun _ => 0), (24, a31, 0, fun _ => 0), (34, a32, 0, fun s => 512 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 282356 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a33, 0, fun _ => 0), (25, a34, 0, fun _ => 0), (38, a35, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 4478 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 256 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 101 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 96795 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 173 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 154 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1661 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 267 * s ^ 2), (7, b16, 0, fun s => 512 * s ^ 2), (3, b17, 2, fun s => 256 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, (-4), fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, (-10), fun _ => 0), (6, b23, 6, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 522 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 143790 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b26, (-2), fun s => 461 * s ^ 2), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 1280 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 130474 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun _ => 0), (4, b30, 0, fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 512 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -12942 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 18684293 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 9941731 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 45) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 44) (hq44 : q 44 = 47) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 128 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 28626024 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 594 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 11918 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : m2 (q 13) - 768 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_1, Xf_42, Yf_1, Yf_42]; linarith
  have h2d_15 : m3 (q 14) - 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 756 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -2949 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m10 (q 21) - 349 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 92 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_44, Yf_44]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (256 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (173 * Sx q 9 ^ 2) ≤ 1425 := by
    convert chainVal_zero_le_dpList xq sx1 1425 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (267 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2) ≤ -1226 := by
    convert chainVal_zero_le_dpList xq sx2 (-1226) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_44, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (434 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) - (1280 * Sx q 11 ^ 2) ≤ 19651 := by
    convert chainVal_zero_le_dpList xq sx5 19651 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_44]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 24) + a32 (xq 34)) - (512 * Sx q 5 ^ 2) ≤ 282356 := by
    convert chainVal_zero_le_dpList xq sx6 282356 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_45, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ 4478 := by
    convert chainVal_zero_le_dpList xq sx7 4478 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (256 * Sy q 6 ^ 2 + 101 * Sy q 3 ^ 2) ≤ 96795 := by
    convert chainVal_zero_le_dpList yq sy0 96795 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (173 * Sy q 9 ^ 2 + 154 * Sy q 3 ^ 2) ≤ 1661 := by
    convert chainVal_zero_le_dpList yq sy1 1661 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (267 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_44, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (522 * Sy q 7 ^ 2) ≤ 143790 := by
    convert chainVal_zero_le_dpList yq sy4 143790 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_5 : (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) - (461 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2) ≤ 130474 := by
    convert chainVal_zero_le_dpList yq sy5 130474 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_44]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) - (512 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_45, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ -12942 := by
    convert chainVal_zero_le_dpList yq sy7 (-12942) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 64 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_45, Xf_41, Xf_5, Xf_7, Yf_45, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 13)) + (m3 (q 14)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 21)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 24) + a32 (xq 34)) + (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (a27 (xq 10) + b27 (yq 10)) + 0 + (a33 (xq 12) + b33 (yq 12)) + (m2 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m3 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m4 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + (m10 (q 21) + a26 (xq 21) + b26 (yq 21)) + (m11 (q 22)) + 0 + (a31 (xq 24) + b31 (yq 24)) + (a34 (xq 25) + b34 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a28 (xq 32) + b5 (yq 32) + b12 (yq 32) + b28 (yq 32)) + (m7 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a32 (xq 34) + b20 (yq 34) + b24 (yq 34) + b32 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a35 (xq 38) + b6 (yq 38) + b13 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (594 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 768 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 756 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 349 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 256 * Sx q 6 ^ 2 + 173 * Sx q 9 ^ 2 + 267 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2 + 434 * Sx q 7 ^ 2 + 1280 * Sx q 11 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 256 * Sy q 6 ^ 2 + 101 * Sy q 3 ^ 2 + 173 * Sy q 9 ^ 2 + 154 * Sy q 3 ^ 2 + 267 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2 + 522 * Sy q 7 ^ 2 + 461 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 19456 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L7

namespace L8
private def U : Fin 49 → ℤ := f49 (f7 (-6612) (-5076) 1 (-2404) (-621) 0 (-3306)) (f7 3967 2 0 1 66976 1 0) (f7 0 1 (-4922) 67808 (-4122) 68640 61152) (f7 0 (-3258) 115776 (-4058) 0 0 65312) (f7 (-6612) 81952 (-6612) 8691 2653 (-970) 4458) (f7 116928 (-6612) (-420) 0 78624 (-6612) 118080) (f7 (-6612) 50240 71136 1485 (-6612) 129600 (-3383))
private def V : Fin 49 → ℤ := f49 (f7 0 0 35850 31914 35901 0 0) (f7 0 28109 17860 15035 17883 28195 0) (f7 35955 17860 9748 8180 9748 17806 35952) (f7 31827 14948 8180 6612 8180 15003 31875) (f7 35942 17847 9748 8180 9748 17793 36067) (f7 0 28096 17771 14919 17793 28042 0) (f7 0 0 0 31773 36093 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 1088 640 320 0 0) (f7 0 1600 1024 576 256 64 0) (f7 2368 1664 1088 640 320 128 64) (f7 2560 1856 1280 832 512 320 256) (f7 2880 2176 1600 1152 832 640 576) (f7 0 2624 2048 1600 1280 1088 0) (f7 0 0 0 2176 1856 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 119 60 0 0 0) (f7 0 119 60 0 (-60) 0 0) (f7 0 60 0 (-60) (-2374) (-60) 119) (f7 60 0 (-60) (-119) (-60) (-905) 179) (f7 0 (-60) (-2568) (-4504) 0 (-38) 357) (f7 0 0 (-60) 0 179 357 0) (f7 0 0 0 179 (-434) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 60 0 (-60) 0 0) (f7 0 60 0 (-60) (-271) (-60) 0) (f7 60 0 (-60) (-4572) (-60) 0 179) (f7 0 (-60) (-119) (-179) (-4666) 60 238) (f7 (-60) (-119) (-2628) (-4564) (-60) 119 (-563)) (f7 0 (-60) (-119) (-60) 119 298 0) (f7 0 0 0 119 (-646) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 4736 5120 5760 0 0) (f7 0 3200 3328 3712 4352 5248 0) (f7 2176 2048 2176 2560 3200 4096 5248) (f7 1280 1152 1280 1664 2304 3200 4352) (f7 640 512 640 1024 1664 2560 3712) (f7 0 128 256 640 1280 2176 0) (f7 0 0 0 512 1152 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 5850 5850 5850 0 0) (f7 0 5850 5850 5850 5850 5850 0) (f7 5850 5850 5850 5850 5850 5850 5850) (f7 5850 5850 5850 5850 5850 5850 5850) (f7 5850 5850 5850 5850 5850 5850 5850) (f7 0 5850 5850 5850 5850 5850 0) (f7 0 0 0 5850 5850 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 8961 10753 13057 0 0) (f7 0 6401 7681 9473 11777 14593 0) (f7 4865 5633 6913 8705 11009 13825 17153) (f7 4609 5377 6657 8449 10753 13569 16897) (f7 4865 5633 6913 8705 11009 13825 17153) (f7 0 6401 7681 9473 11777 14593 0) (f7 0 0 0 10753 13057 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 580 (-36) 1940 0 0) (f7 0 3492 (-4575) (-6302) (-4636) (-941) 0) (f7 3492 (-4517) 1552 (-13436) 388 194 388) (f7 46 1552 (-13466) (-16450) 194 0 194) (f7 1940 970 (-10336) 194 (-10375) 194 388) (f7 0 776 194 0 194 388 0) (f7 0 0 0 194 388 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 3492 1413 1940 0 0) (f7 0 3492 (-3931) 1552 (-3992) 776 0) (f7 3492 (-4517) 1552 970 (-10490) 194 388) (f7 1358 (-6188) 970 (-16450) (-13504) 0 (-118)) (f7 1940 970 (-10336) 194 (-10375) 194 388) (f7 0 (-662) 194 0 194 388 0) (f7 0 0 0 194 388 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-490) (-3663) 512 0 0) (f7 0 191 22 509 0 (-435) 0) (f7 (-5113) 22 512 (-666) 512 77 (-5109)) (f7 22 534 1024 (-1690) (-666) 512 0) (f7 (-5100) 35 512 (-666) 512 90 (-5225)) (f7 0 (-2437) 112 512 90 (-2383) 0) (f7 0 0 0 (-3522) (-5250) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 422 (-703) 0 0 0) (f7 0 422 (-90) (-512) (-112) 400 0) (f7 422 (-90) (-2058) 0 (-2058) (-35) (-1381)) (f7 0 (-538) 0 (-5642) (-3850) (-534) (-22)) (f7 435 (-77) (-2058) 0 (-2058) (-22) 490) (f7 0 435 0 (-509) (-22) (-191) 0) (f7 0 0 0 (-562) 490 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 416 (-160) 416 0 0) (f7 0 (-353) (-138) 0 (-160) (-659) 0) (f7 0 (-138) 438 (-125) 0 (-83) 493) (f7 (-138) 438 (-1338) 0 (-576) 0 (-83)) (f7 0 (-125) 451 (-125) 0 (-70) 0) (f7 0 (-624) (-48) 451 (-70) (-646) 0) (f7 0 0 0 (-125) (-4770) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 576 54 554 0 0) (f7 0 576 0 (-662) (-22) 554 0) (f7 (-70) 0 (-2352) 54 (-2352) 54 (-652)) (f7 13 (-70) 506 630 (-4272) (-509) 67) (f7 (-642) 13 (-70) (-4272) (-2352) 67 (-767)) (f7 0 589 90 (-70) 67 283 0) (f7 0 0 0 90 (-486) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 5885 5885 5885 0 0) (f7 0 5885 5885 5885 5885 5885 0) (f7 5885 5885 5885 5885 5885 5885 5885) (f7 5885 5885 5885 5885 5885 5885 5885) (f7 5885 5885 5885 5885 5885 5885 5885) (f7 0 5885 5885 5885 5885 5885 0) (f7 0 0 0 5885 5885 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-2831) (-1871) 266 0 0) (f7 0 (-426) 278 266 333 (-371) 0) (f7 (-426) 278 266 (-1946) (-538) 333 (-2933)) (f7 (-438) 266 (-1946) 266 (-1946) 160 (-544)) (f7 (-272) 432 (-538) (-1946) (-358) 346 0) (f7 0 (-272) 432 406 346 (-975) 0) (f7 0 0 0 (-1730) (-3074) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 106 298 272 0 0) (f7 0 358 (-625) (-406) (-647) 272 0) (f7 0 (-625) 358 298 272 (-432) 272) (f7 544 (-160) (-5921) 0 438 (-1511) 438) (f7 371 (-333) (-3745) 438 (-3745) (-558) 426) (f7 0 371 (-535) (-1428) (-278) 426 0) (f7 0 0 0 438 426 0 0)
private def a0 : Fin 7 → ℤ := f7 2704 2704 2704 2704 2704 2704 2704
private def a1 : Fin 7 → ℤ := f7 (-3779) 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 (-203) 0 0
private def a3 : Fin 7 → ℤ := f7 0 (-2438) 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 (-918) (-406) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-148)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 (-297) 0 0
private def a7 : Fin 7 → ℤ := f7 (-5) 92 (-115) (-18) 78 224 17
private def a8 : Fin 7 → ℤ := f7 151 248 41 138 32 380 173
private def a9 : Fin 7 → ℤ := f7 (-4810) (-4580) (-4567) (-4580) (-4567) (-4555) (-8448)
private def a10 : Fin 7 → ℤ := f7 0 13 0 13 0 13 13
private def a11 : Fin 7 → ℤ := f7 4274 4287 4300 4287 4300 4287 4300
private def a12 : Fin 7 → ℤ := f7 0 13 0 13 0 13 26
private def a13 : Fin 7 → ℤ := f7 (-13) 0 (-13) 0 (-13) 0 13
private def b7 : Fin 7 → ℤ := f7 100 96 48 0 (-155) 129 81
private def b8 : Fin 7 → ℤ := f7 3 0 (-48) (-96) (-100) 33 (-15)
private def b9 : Fin 7 → ℤ := f7 0 0 3 3 3 0 (-3967)
private def b10 : Fin 7 → ℤ := f7 (-3) (-3) (-3) (-3) (-205) 0 0
private def b11 : Fin 7 → ℤ := f7 0 (-3) (-3645) (-3) (-3) (-3) (-3)
private def b12 : Fin 7 → ℤ := f7 (-3) (-3) (-3) 0 (-3) (-3) (-3)
private def b13 : Fin 7 → ℤ := f7 3 0 0 0 0 0 3
private def a14 : Fin 7 → ℤ := f7 (-13) (-68) 0 (-58) (-115) (-171) (-102)
private def a15 : Fin 7 → ℤ := f7 (-1292) (-542) 171 113 56 0 68
private def a16 : Fin 7 → ℤ := f7 128 (-64) (-184) (-179) (-165) 90 344
private def a17 : Fin 7 → ℤ := f7 (-512) 64 0 64 256 520 840
private def b14 : Fin 7 → ℤ := f7 9945 9857 9983 9896 10022 9934 10060
private def b15 : Fin 7 → ℤ := f7 (-228) 996 1122 1034 1160 0 1199
private def b16 : Fin 7 → ℤ := f7 (-767) (-1036) (-1224) (-1160) (-1186) (-1122) (-810)
private def b17 : Fin 7 → ℤ := f7 0 64 0 (-278) (-22) 118 54
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 (-2214) 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-2165)
private def a22 : Fin 7 → ℤ := f7 1549 589 51 (-128) (-64) 550 1523
private def a23 : Fin 7 → ℤ := f7 (-51) (-38) 0 0 13 51 (-77)
private def a24 : Fin 7 → ℤ := f7 77 (-51) (-38) 0 0 13 51
private def a25 : Fin 7 → ℤ := f7 (-602) 38 77 77 90 128 0
private def b18 : Fin 7 → ℤ := f7 12195 9254 6797 4723 2934 1629 707
private def b19 : Fin 7 → ℤ := f7 (-32) 6 45 (-16) 22 61 0
private def b20 : Fin 7 → ℤ := f7 16 (-45) (-6) 32 (-29) 10 48
private def b21 : Fin 7 → ℤ := f7 (-54) 6 45 (-16) 22 61 (-122)
private def a26 : Fin 7 → ℤ := f7 538 (-211) 0 51 (-115) 333 653
private def a27 : Fin 7 → ℤ := f7 (-4526) (-4206) (-3886) (-3924) (-3873) (-4091) (-4411)
private def a28 : Fin 7 → ℤ := f7 525 205 (-154) 38 0 320 640
private def b22 : Fin 7 → ℤ := f7 3242 266 288 0 237 179 723
private def b23 : Fin 7 → ℤ := f7 (-131) 368 675 563 563 320 0
private def b24 : Fin 7 → ℤ := f7 320 0 (-243) (-243) (-355) (-48) 272
private def a29 : Fin 7 → ℤ := f7 (-58) (-128) 0 (-115) 13 (-2554) (-2426)
private def a30 : Fin 7 → ℤ := f7 (-3692) (-413) (-438) (-355) (-426) (-298) (-2864)
private def a31 : Fin 7 → ℤ := f7 (-1909) 157 (-1200) (-227) 298 (-435) (-307)
private def a32 : Fin 7 → ℤ := f7 (-326) (-243) (-269) (-186) (-256) (-128) (-198)
private def a33 : Fin 7 → ℤ := f7 256 138 269 243 192 301 384
private def b25 : Fin 7 → ℤ := f7 0 (-131) (-262) (-3789) (-291) (-416) (-317)
private def b26 : Fin 7 → ℤ := f7 (-3194) (-3091) (-3219) (-3120) (-3248) (-3146) (-3277)
private def b27 : Fin 7 → ℤ := f7 3120 2989 3091 876 3062 2934 0
private def b28 : Fin 7 → ℤ := f7 74 176 48 147 19 122 (-10)
private def b29 : Fin 7 → ℤ := f7 32 (-96) 6 (-122) (-22) (-150) (-48)
private def a34 : Fin 7 → ℤ := f7 (-7370) (-4091) (-4191) (-4122) (-4191) (-3975) (-4045)
private def a35 : Fin 7 → ℤ := f7 (-391) (-322) (-422) (-353) (-422) (-207) (-276)
private def a36 : Fin 7 → ℤ := f7 1918 1849 1498 1818 1887 1964 2033
private def b30 : Fin 7 → ℤ := f7 0 53 (-117) (-64) (-117) 5 (-48)
private def b31 : Fin 7 → ℤ := f7 64 117 (-53) 0 (-121) 69 16
private def b32 : Fin 7 → ℤ := f7 48 (-5) (-69) (-123) (-69) (-53) 0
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
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 44 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 36)) && (!(i.val == 9 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 14 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ -31 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 32 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 0 * ((0 + X s0) ^ 2 + (-10 + Y s0) ^ 2) ≤ 5850 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 4353 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 48 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 424 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -70 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 0 * ((6 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 5885 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 2704 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 33 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 3 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 15 * s ^ 2), (7, a16, 2, fun s => 32 * s ^ 2), (3, a17, 4, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -106 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-4), fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 0, fun s => 48 * s ^ 2), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 32 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, 6, fun _ => 0), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -3348 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -2479 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 33 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 7 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 15 * s ^ 2), (7, b16, 0, fun s => 32 * s ^ 2), (3, b17, 2, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 9952 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b18, (-10), fun s => 48 * s ^ 2), (6, b19, 6, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 15 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b22, (-2), fun s => 65 * s ^ 2), (10, b23, 0, fun _ => 0), (32, b24, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 566 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 8, fun _ => 0), (4, b26, 0, fun _ => 0), (9, b27, 0, fun _ => 0), (24, b28, 0, fun _ => 0), (34, b29, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1034660 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 772433 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 44) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_9_36 : q 9 ≠ 36) (hne_9_45 : q 9 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 9 && (q i).val == 36)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 36) = false := beq_false_of_ne (fun e => hne_9_36 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 45)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 45) = false := beq_false_of_ne (fun e => hne_9_45 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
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
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1807093 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 14 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -31 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : m4 (q 13) - 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 5850 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_1, Xf_42, Yf_1, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 4353 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 48 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 424 := by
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
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -70 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m12 (q 21) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 5885 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_44, Yf_44]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 2704 := by
    convert chainVal_zero_le_dpList xq sx0 2704 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (33 * Sx q 9 ^ 2 + 3 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_43, Xf_35, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (15 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ -106 := by
    convert chainVal_zero_le_dpList xq sx2 (-106) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_44, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (48 * Sx q 14 ^ 2 + 32 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ -3348 := by
    convert chainVal_zero_le_dpList xq sx5 (-3348) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_44]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -2479 := by
    convert chainVal_zero_le_dpList xq sx7 (-2479) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (33 * Sy q 9 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy1 7 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_35, Yf_6, Yf_47]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (15 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 9952 := by
    convert chainVal_zero_le_dpList yq sy2 9952 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_44, Yf_0]; ring
  have hcy_4 : (b18 (yq 13) + b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (48 * Sy q 14 ^ 2 + 15 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_5 : (b22 (yq 21) + b23 (yq 10) + b24 (yq 32)) - (65 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 566 := by
    convert chainVal_zero_le_dpList yq sy5 566 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_44]; ring
  have hcy_6 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 9) + b28 (yq 24) + b29 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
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
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 14 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 48 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 33 * Sx q 9 ^ 2 + 3 * Sx q 3 ^ 2 + 15 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 48 * Sx q 14 ^ 2 + 32 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 33 * Sy q 9 ^ 2 + 15 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 48 * Sy q 14 ^ 2 + 15 * Sy q 7 ^ 2 + 65 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_4, hcy_5, hcy_6, hcy_7]
end L8

namespace L9
private def U : Fin 49 → ℤ := f49 (f7 (-8708) (-7172) 0 (-4535) (-5993) 0 1) (f7 15036 1 0 (-8039) 66976 0 1) (f7 1 1 (-6148) 67808 (-6852) 68640 61152) (f7 1 (-5873) 115776 (-6090) (-8502) (-3188) 65312) (f7 (-8708) 81952 (-8708) 7381 831 (-3505) (-2290)) (f7 116928 (-8708) (-2033) (-29) 78624 (-8708) 118080) (f7 (-8708) 1 71136 (-40) (-8708) 129600 (-5492))
private def V : Fin 49 → ℤ := f49 (f7 0 0 37505 33690 37545 0 0) (f7 0 29992 19876 17079 19908 30057 0) (f7 37738 19876 11844 10276 11844 19912 37834) (f7 33767 17028 10276 8708 10276 17064 33834) (f7 37703 20014 11844 10276 11844 20050 38090) (f7 0 30134 20018 17141 20050 30165 0) (f7 0 0 37929 33828 37969 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 186 0 87 0 0) (f7 0 186 373 87 (-100) 87 0) (f7 (-501) (-394) 67 (-120) 67 273 832) (f7 (-77) (-263) (-120) (-306) (-120) 439 1019) (f7 (-263) (-188) (-1) (-120) 67 626 1558) (f7 0 (-1) 185 371 626 1185 0) (f7 0 0 744 931 260 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-448) (-262) (-186) 0 0) (f7 0 (-144) (-330) (-186) (-373) (-186) 0) (f7 (-536) (-450) (-636) (-450) (-263) 0 559) (f7 (-350) (-636) (-823) (-7231) (-450) (-1378) 983) (f7 (-536) (-450) (-636) (-450) (-263) 296 1228) (f7 0 (-263) (-450) (-1455) 296 855 0) (f7 0 0 110 296 (-961) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 6663 7047 7687 0 0) (f7 0 5127 5255 5639 6279 7175 0) (f7 4103 3975 4103 4487 5127 6023 7175) (f7 3207 3079 3207 3591 4231 5127 6279) (f7 2567 2439 2567 2951 3591 4487 5639) (f7 0 2055 2183 2567 3207 4103 0) (f7 0 0 2055 2439 3079 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 11951 9839 8111 0 0) (f7 0 13487 10991 8879 7151 5807 0) (f7 15791 12911 10415 8303 6575 5231 4271) (f7 15599 12719 10223 8111 6383 5039 4079) (f7 15791 12911 10415 8303 6575 5231 4271) (f7 0 13487 10991 8879 7151 5807 0) (f7 0 0 11951 9839 8111 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 4608 6400 8704 0 0) (f7 0 2048 3328 5120 7424 10240 0) (f7 512 1280 2560 4352 6656 9472 12800) (f7 256 1024 2304 4096 6400 9216 12544) (f7 512 1280 2560 4352 6656 9472 12800) (f7 0 2048 3328 5120 7424 10240 0) (f7 0 0 4608 6400 8704 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 1821 2429 1821 0 0) (f7 0 (-713) (-4611) 1417 (-4602) (-669) 0) (f7 1593 2429 1417 (-13946) (-10942) (-4926) 202) (f7 1361 1479 810 202 0 (-6280) 0) (f7 1884 872 265 0 (-10686) 0 202) (f7 0 124 (-3774) (-5429) 0 202 0) (f7 0 0 265 62 265 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 3581 2569 1962 0 0) (f7 0 3643 (-3195) 1557 950 747 0) (f7 3643 (-4859) (-10841) (-13806) (-10801) 140 343) (f7 140 (-6214) 1012 (-16441) (-13436) (-62) 140) (f7 2024 (-4741) (-10585) (-13550) 0 (-4667) 343) (f7 0 810 202 0 (-4393) 405 0) (f7 0 0 405 202 405 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-256) (-429) (-5477) 0 0) (f7 0 (-3108) (-768) (-317) (-799) (-1311) 0) (f7 (-5670) (-768) (-512) 0 (-512) (-803) (-291)) (f7 (-4291) (-394) (-1536) 512 0 (-512) (-4357)) (f7 (-394) (-906) (-398) (-1536) (-429) (-941) (-6021)) (f7 0 (-3250) (-910) (-429) (-941) (-1453) 0) (f7 0 0 (-5861) (-4352) (-1453) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 941 429 0 0 0) (f7 0 941 429 (-83) 398 906 0) (f7 941 429 (-1619) (-3411) (-1619) 394 (-118)) (f7 291 0 (-3411) 0 (-3411) (-118) (-88)) (f7 (-598) 291 (-1619) (-3411) 0 256 (-984)) (f7 0 799 287 (-195) 256 220 0) (f7 0 0 429 (-83) (-864) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 403 979 0 0) (f7 0 (-1380) 576 979 545 (-31) 0) (f7 (-3686) 576 1152 1555 448 541 790) (f7 408 984 1590 (-1856) 1555 790 214) (f7 (-3651) 438 1010 1555 448 403 (-4037)) (f7 0 120 434 841 403 (-173) 0) (f7 0 0 (-3877) 265 (-173) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 173 (-265) 142 0 0) (f7 0 173 (-403) (-1094) (-434) (-120) 0) (f7 173 (-403) (-2835) (-4755) (-1014) (-438) 138) (f7 (-214) (-979) (-4755) (-6675) (-4755) (-1078) (-408)) (f7 (-790) (-541) (-979) (-4755) (-2835) (-576) 0) (f7 0 31 (-545) (-979) (-576) 0 0) (f7 0 0 (-979) (-403) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 4183 3955 4183 0 0) (f7 0 4183 4088 3993 4088 3993 0) (f7 4021 4151 (-4131) 4088 (-4129) 4088 4183) (f7 4151 4246 (-6404) 4183 4088 (-209) 4091) (f7 4376 4319 4224 4091 3996 4091 3996) (f7 0 4224 4129 4186 921 4186 0) (f7 0 0 4224 4282 4186 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-194) (-289) (-301) 0 0) (f7 0 (-194) (-98) (-194) (-136) (-231) 0) (f7 (-3) (-98) (-3) (-136) (-231) (-7183) (-383)) (f7 (-98) (-8554) (-17117) (-20370) (-17185) (-254) (-288)) (f7 (-191) (-95) 0 (-95) (-13760) (-158) (-63)) (f7 0 0 (-6553) 0 (-95) (-191) 0) (f7 0 0 (-191) (-95) (-191) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-1872) 0 (-1912) 0 0) (f7 0 173 877 796 846 (-376) 0) (f7 (-2104) 877 173 (-1427) 173 842 (-2200)) (f7 97 801 (-1427) (-2835) (-1427) 714 10) (f7 (-2070) 739 (-19) (-1427) 173 704 (-2456)) (f7 0 65 735 637 704 0 0) (f7 0 0 (-2296) (-1171) 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 67 (-31) 0 0) (f7 0 0 (-1116) (-2063) (-1147) (-65) 0) (f7 (-258) (-1116) (-4316) 67 (-4316) (-1151) (-35)) (f7 (-10) (-714) (-6492) 1235 (-6492) (-2047) (-97)) (f7 (-223) (-1254) (-4316) (-6492) (-173) (-1289) (-173)) (f7 0 (-142) (-1258) (-2124) (-877) (-173) 0) (f7 0 0 (-449) (-92) (-489) 0 0)
private def a0 : Fin 7 → ℤ := f7 919 855 919 1047 1431 1879 2455
private def a1 : Fin 7 → ℤ := f7 0 (-51) 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-1739) (-1739) (-1739) (-1739) (-1942) (-1739) (-1739)
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 1739 1739 1522 1739 1739 1739 1739
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 2304 1600 1024 576 256 64 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 (-455) 0 0 0 (-1117)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 22 17 0 (-6) 0 6 (-959)
private def a8 : Fin 7 → ℤ := f7 6 11 (-6) (-11) (-17) (-11) (-17)
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 22 17 0 (-6) (-11) (-6) (-22)
private def b8 : Fin 7 → ℤ := f7 11 6 (-93) (-17) (-22) (-17) (-33)
private def b9 : Fin 7 → ℤ := f7 (-6660) (-6660) (-6660) (-6660) (-6660) (-6683) (-7042)
private def b10 : Fin 7 → ℤ := f7 0 0 0 (-22) 0 0 (-32)
private def b11 : Fin 7 → ℤ := f7 6585 6562 6531 6540 6518 6509 6487
private def b12 : Fin 7 → ℤ := f7 76 76 76 76 67 45 45
private def b13 : Fin 7 → ℤ := f7 31 0 (-22) 0 (-22) 0 0
private def a14 : Fin 7 → ℤ := f7 118 979 1462 1024 1206 0 1251
private def a15 : Fin 7 → ℤ := f7 649 (-1065) 694 256 438 0 483
private def a16 : Fin 7 → ℤ := f7 (-13917) (-14266) (-14301) (-14493) (-14557) (-14365) (-14083)
private def a17 : Fin 7 → ℤ := f7 586 142 330 256 192 0 (-192)
private def a18 : Fin 7 → ℤ := f7 12859 10735 12475 12283 12219 12145 12081
private def b14 : Fin 7 → ℤ := f7 5607 6861 6955 6848 6915 6752 6902
private def b15 : Fin 7 → ℤ := f7 216 109 203 96 163 0 150
private def b16 : Fin 7 → ℤ := f7 538 214 96 68 56 217 472
private def b17 : Fin 7 → ℤ := f7 (-1552) (-151) 37 (-27) 6 16 0
private def b18 : Fin 7 → ℤ := f7 (-102) (-166) (-133) (-123) (-63) 1 189
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 (-10) 0 0
private def a20 : Fin 7 → ℤ := f7 0 (-2276) 0 0 0 (-1929) 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-2138) 41 34 0 3 6 (-28)
private def b20 : Fin 7 → ℤ := f7 56 32 35 28 (-6) (-3) 0
private def b21 : Fin 7 → ℤ := f7 41 7 0 3 (-21) (-28) (-35)
private def b22 : Fin 7 → ℤ := f7 4 38 31 (-3) 0 3 (-99)
private def a23 : Fin 7 → ℤ := f7 526 462 455 391 199 7 0
private def a24 : Fin 7 → ℤ := f7 78 14 7 (-57) (-121) (-128) (-320)
private def a25 : Fin 7 → ℤ := f7 (-74) (-266) (-330) (-337) (-401) (-465) (-472)
private def a26 : Fin 7 → ℤ := f7 209 145 138 74 0 3 (-957)
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 (-3515) 0 0
private def b24 : Fin 7 → ℤ := f7 (-5365) (-5365) (-5365) (-5365) (-5365) (-5365) (-5365)
private def b25 : Fin 7 → ℤ := f7 5365 5365 5365 5365 5365 5365 5365
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a27 : Fin 7 → ℤ := f7 659 0 586 171 266 99 194
private def a28 : Fin 7 → ℤ := f7 198 31 126 (-289) (-194) (-362) (-266)
private def a29 : Fin 7 → ℤ := f7 (-532) (-212) (-32) (-96) 0 (-350) (-670)
private def a30 : Fin 7 → ℤ := f7 278 (-72) (-395) (-297) (-361) (-180) 140
private def b27 : Fin 7 → ℤ := f7 215 2 212 0 210 (-2) 208
private def b28 : Fin 7 → ℤ := f7 6 (-206) 4 (-208) 2 (-210) 0
private def b29 : Fin 7 → ℤ := f7 0 2499 2615 2641 2584 2464 2144
private def b30 : Fin 7 → ℤ := f7 471 150 31 (-26) 0 116 436
private def a31 : Fin 7 → ℤ := f7 (-1553) (-2411) 285 0 320 227 355
private def a32 : Fin 7 → ℤ := f7 (-448) (-320) (-413) (-285) (-379) (-251) (-344)
private def a33 : Fin 7 → ℤ := f7 (-3549) (-2630) (-1710) (-791) 128 35 163
private def a34 : Fin 7 → ℤ := f7 (-256) (-128) (-221) (-93) (-187) (-59) (-152)
private def a35 : Fin 7 → ℤ := f7 24 (-324) 22 (-35) 93 0 128
private def b31 : Fin 7 → ℤ := f7 0 (-96) (-19) (-114) (-38) (-131) (-54)
private def b32 : Fin 7 → ℤ := f7 54 131 38 114 19 96 0
private def b33 : Fin 7 → ℤ := f7 (-131) (-224) (-147) (-243) (-166) (-262) (-3299)
private def b34 : Fin 7 → ℤ := f7 (-42) 35 (-58) 19 (-77) 0 (-96)
private def b35 : Fin 7 → ℤ := f7 129 33 110 14 91 (-2) 75
private def a36 : Fin 7 → ℤ := f7 (-6215) (-6087) (-6323) (-6195) (-6323) (-6225) (-6353)
private def a37 : Fin 7 → ℤ := f7 6205 6333 6097 6225 6097 6195 6067
private def a38 : Fin 7 → ℤ := f7 128 0 (-335) (-108) (-300) (-138) (-10)
private def b36 : Fin 7 → ℤ := f7 (-46) 47 (-81) (-35) (-81) 12 (-34)
private def b37 : Fin 7 → ℤ := f7 (-12) 81 (-47) (-1) (-47) 46 0
private def b38 : Fin 7 → ℤ := f7 35 (-11) (-47) (-93) 0 (-46) 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a32 (xIdx s) + b32 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a19 (xIdx s) + a24 (xIdx s) + b19 (yIdx s) + b24 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m2 s + a33 (xIdx s) + b33 (yIdx s)
  | 10 => a29 (xIdx s) + b29 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m3 s + a20 (xIdx s) + a23 (xIdx s) + b20 (yIdx s) + b23 (yIdx s)
  | 14 => m4 s + a3 (xIdx s) + a11 (xIdx s) + a31 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b31 (yIdx s)
  | 15 => m5 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 21 => m11 s + a27 (xIdx s) + b27 (yIdx s)
  | 22 => m13 s
  | 24 => a34 (xIdx s) + b34 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m6 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a30 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b30 (yIdx s)
  | 33 => m8 s
  | 34 => a21 (xIdx s) + a25 (xIdx s) + a35 (xIdx s) + b21 (yIdx s) + b25 (yIdx s) + b35 (yIdx s)
  | 37 => m10 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a38 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b38 (yIdx s)
  | 43 => m12 s + a18 (xIdx s) + a28 (xIdx s) + b18 (yIdx s) + b28 (yIdx s)
  | 45 => m14 s
  | 48 => a22 (xIdx s) + a26 (xIdx s) + b22 (yIdx s) + b26 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 1 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28)) && (!(i.val == 43 && s.val == 44)) && (!(i.val == 43 && s.val == 46))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 46 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ -426 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 1927 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 48 * ((0 + X s0) ^ 2 + (-10 + Y s0) ^ 2) ≤ 3311 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 64 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 50 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 246 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -512 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 23 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 4000 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 16 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 855 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 1 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 12 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 13 * s ^ 2), (7, a16, 2, fun s => 32 * s ^ 2), (3, a17, (-2), fun _ => 0), (43, a18, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 16 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, (-4), fun _ => 0), (13, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a23, 0, fun _ => 0), (6, a24, (-4), fun _ => 0), (34, a25, 0, fun _ => 0), (48, a26, 0, fun s => 48 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a27, 0, fun _ => 0), (43, a28, 0, fun s => 56 * s ^ 2), (10, a29, 0, fun _ => 0), (32, a30, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a31, 0, fun _ => 0), (4, a32, 0, fun _ => 0), (9, a33, 0, fun _ => 0), (24, a34, 0, fun _ => 0), (34, a35, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 16 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 1 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 5 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 8 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 13 * s ^ 2), (7, b16, 0, fun s => 32 * s ^ 2), (3, b17, 4, fun _ => 0), (43, b18, 0, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 7026 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-4), fun _ => 0), (13, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun s => 8 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 46 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b23, (-10), fun _ => 0), (6, b24, 6, fun _ => 0), (34, b25, 0, fun _ => 0), (48, b26, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b27, 0, fun _ => 0), (43, b28, 0, fun s => 27 * s ^ 2), (10, b29, 0, fun _ => 0), (32, b30, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 2836 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b31, 8, fun _ => 0), (4, b32, 0, fun _ => 0), (9, b33, 0, fun _ => 0), (24, b34, 0, fun _ => 0), (34, b35, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 928502 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 882984 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq27 : q 27 = 1) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) (hne_43_44 : q 43 ≠ 44) (hne_43_46 : q 43 ≠ 46) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 43 && (q i).val == 1)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 1) = false := beq_false_of_ne (fun e => hne_43_1 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 43 && (q i).val == 28)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 28) = false := beq_false_of_ne (fun e => hne_43_28 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 44)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 44) = false := beq_false_of_ne (fun e => hne_43_44 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 43 && (q i).val == 46)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 46) = false := beq_false_of_ne (fun e => hne_43_46 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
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
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1811486 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 46 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -426 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 1927 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : m3 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 3311 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_1, Xf_42, Yf_1, Yf_42]; linarith
  have h2d_15 : m4 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 50 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 246 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -512 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 23 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 4000 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (16 * Sx q 6 ^ 2) ≤ 855 := by
    convert chainVal_zero_le_dpList xq sx0 855 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (1 * Sx q 9 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx1 12 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 43)) - (13 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx2 16 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq47, Xf_43, Xf_41, Xf_48, Xf_1, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 34) + a22 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a23 (xq 13) + a24 (xq 6) + a25 (xq 34) + a26 (xq 48)) - (48 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_13, Xf_1, Xf_42]; ring
  have hcx_5 : (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) - (56 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a31 (xq 14) + a32 (xq 4) + a33 (xq 9) + a34 (xq 24) + a35 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (16 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 9 ^ 2 + 5 * Sy q 3 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy1 8 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_43, Yf_35, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 43)) - (13 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 7026 := by
    convert chainVal_zero_le_dpList yq sy2 7026 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq47, Yf_43, Yf_41, Yf_48, Yf_1, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 34) + b22 (yq 48)) - (8 * Sy q 7 ^ 2) ≤ 46 := by
    convert chainVal_zero_le_dpList yq sy3 46 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_13, Yf_1, Yf_42]; ring
  have hcy_4 : (b23 (yq 13) + b24 (yq 6) + b25 (yq 34) + b26 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) - (27 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 2836 := by
    convert chainVal_zero_le_dpList yq sy5 2836 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b31 (yq 14) + b32 (yq 4) + b33 (yq 9) + b34 (yq 24) + b35 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13)) + (m4 (q 14)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 43)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 13) + a24 (xq 6) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) + (a31 (xq 14) + a32 (xq 4) + a33 (xq 9) + a34 (xq 24) + a35 (xq 34)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 43)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 13) + b24 (yq 6) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) + (b31 (yq 14) + b32 (yq 4) + b33 (yq 9) + b34 (yq 24) + b35 (yq 34)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a32 (xq 4) + b32 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a24 (xq 6) + b19 (yq 6) + b24 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a33 (xq 9) + b33 (yq 9)) + (a29 (xq 10) + b29 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a23 (xq 13) + b20 (yq 13) + b23 (yq 13)) + (m4 (q 14) + a3 (xq 14) + a11 (xq 14) + a31 (xq 14) + b3 (yq 14) + b11 (yq 14) + b31 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a27 (xq 21) + b27 (yq 21)) + (m13 (q 22)) + 0 + (a34 (xq 24) + b34 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a30 (xq 32) + b5 (yq 32) + b12 (yq 32) + b30 (yq 32)) + (m8 (q 33)) + (a21 (xq 34) + a25 (xq 34) + a35 (xq 34) + b21 (yq 34) + b25 (yq 34) + b35 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a38 (xq 38) + b6 (yq 38) + b13 (yq 38) + b38 (yq 38)) + 0 + 0 + 0 + 0 + (m12 (q 43) + a18 (xq 43) + a28 (xq 43) + b18 (yq 43) + b28 (yq 43)) + 0 + (m14 (q 45)) + 0 + 0 + (a22 (xq 48) + a26 (xq 48) + b22 (yq 48) + b26 (yq 48)) = _; abel
  have hbud : (46 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 50 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 23 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 6 ^ 2 + 1 * Sx q 9 ^ 2 + 13 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 48 * Sx q 7 ^ 2 + 56 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 6 ^ 2 + 1 * Sy q 9 ^ 2 + 5 * Sy q 3 ^ 2 + 13 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 8 * Sy q 7 ^ 2 + 27 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L9

namespace L10
private def U : Fin 49 → ℤ := f49 (f7 (-1671) (-1287) 0 1005 (-1121) 0 1) (f7 (-698) 1 1 (-864) 16744 (-1071) 1) (f7 1 1 (-689) 16952 (-1094) 17160 15288) (f7 795 (-412) 28944 (-1433) 356 (-61) 2) (f7 (-1671) 20488 (-1671) 2491 911 (-853) 650) (f7 29232 (-1671) (-127) 0 19656 (-1671) 29520) (f7 (-1671) 1 17784 451 (-1671) 32400 1)
private def V : Fin 49 → ℤ := f49 (f7 0 11988 8978 8025 8977 0 0) (f7 0 7056 4483 3794 4489 7105 0) (f7 8938 4499 2455 2063 2455 4511 9041) (f7 7971 3751 2063 1671 2063 3799 8040) (f7 8910 4472 2455 2063 2455 4484 9104) (f7 0 7051 4493 3749 4499 7057 0) (f7 0 0 9034 7954 9103 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 416 272 160 80 0 0) (f7 0 400 256 144 64 16 0) (f7 592 416 272 160 80 32 16) (f7 640 464 320 208 128 80 64) (f7 720 544 400 288 208 160 144) (f7 0 656 512 400 320 272 0) (f7 0 0 656 544 464 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-5) 0 5 0 0 0) (f7 0 11 5 0 (-5) 0 0) (f7 0 5 0 (-5) 0 5 22) (f7 5 0 (-5) (-1606) (-1113) 11 27) (f7 0 (-5) 0 (-5) (-576) 16 43) (f7 0 0 5 11 (-31) 33 0) (f7 0 0 22 27 33 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 5 11 5 0 0) (f7 0 16 11 5 0 5 0) (f7 5 11 5 (-1047) 5 11 27) (f7 11 5 0 (-5) 0 16 33) (f7 5 (-5) (-609) (-1063) 5 22 49) (f7 0 5 11 16 22 38 0) (f7 0 0 27 33 38 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 2144 2176 2272 2432 0 0) (f7 0 1792 1824 1920 2080 2304 0) (f7 1536 1504 1536 1632 1792 2016 2304) (f7 1312 1280 1312 1408 1568 1792 2080) (f7 1152 1120 1152 1248 1408 1632 1920) (f7 0 1024 1056 1152 1312 1536 0) (f7 0 0 1024 1120 1280 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 201 81 40 81 0 0) (f7 0 105 40 0 40 81 0) (f7 403 (-761) (-1848) 40 0 (-748) 0) (f7 523 (-1055) (-2498) 81 (-40) (-81) (-40)) (f7 188 (-672) (-1786) 121 (-1786) (-40) 0) (f7 0 725 (-512) 242 (-519) 81 0) (f7 0 0 355 443 286 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 4170 4049 4009 4049 0 0) (f7 0 4129 4009 3968 3928 3968 0) (f7 4371 2867 4049 0 3888 3928 3968) (f7 4492 4291 (-225) 3968 3928 3888 3928) (f7 4693 4411 663 4089 663 2833 3968) (f7 0 4167 4411 2165 2407 4049 0) (f7 0 0 4613 4411 4130 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 1323 1048 774 314 0 0) (f7 0 192 664 (-1532) 335 (-108) 0) (f7 458 664 390 225 (-2514) 115 170) (f7 297 (-1156) 225 61 (-3251) 61 115) (f7 549 274 (-2520) (-3263) (-2451) (-948) 170) (f7 0 220 55 0 6 220 0) (f7 0 0 110 55 110 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 989 486 303 554 0 0) (f7 0 (-200) (-1142) 445 (-1079) (-163) 0) (f7 149 (-1167) 335 (-3381) (-2569) (-1092) 115) (f7 (-12) (-1548) (-3374) (-4117) (-3306) 6 61) (f7 240 (-1078) (-2575) (-3318) (-104) (-1003) 115) (f7 0 165 0 (-55) (-1067) 165 0) (f7 0 0 55 0 55 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-554) (-682) (-1504) (-512) 0 0) (f7 0 (-682) (-554) (-512) (-560) (-688) 0) (f7 (-1768) (-569) (-441) (-384) (-469) (-581) (-453)) (f7 (-542) (-441) (-384) 0 (-384) (-517) (-1519)) (f7 (-1740) (-542) (-436) (-725) (-469) (-554) (-453)) (f7 0 (-468) (-564) (-442) (-570) (-1183) 0) (f7 0 0 (-436) (-1433) (-442) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 570 275 564 436 0 0) (f7 0 682 570 442 564 468 0) (f7 315 554 78 (-370) 78 542 670) (f7 581 512 (-370) 512 128 414 542) (f7 453 581 78 128 78 569 670) (f7 0 688 560 512 554 682 0) (f7 0 0 512 640 682 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-2053) (-1083) (-123) (-1083) 0 0) (f7 0 (-47) 11 21 5 (-571) 0) (f7 (-1043) (-4) 140 (-288) 0 (-16) (-1147)) (f7 (-756) 140 (-288) 288 144 16 (-5)) (f7 (-1015) 23 0 (-288) 0 11 90) (f7 0 (-516) 2 140 (-4) (-48) 0) (f7 0 0 0 (-4) (-1208) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-524) 148 4 0 0 0) (f7 0 48 4 (-140) (-2) 121 0) (f7 (-90) (-11) 0 (-1063) 0 (-23) 121) (f7 5 (-16) (-1063) 0 (-1063) (-183) 4) (f7 (-62) 16 0 (-1063) (-140) 4 (-256)) (f7 0 139 (-5) (-21) (-11) 47 0) (f7 0 0 (-187) 123 (-255) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 931 877 822 808 0 0) (f7 0 877 0 768 753 808 0) (f7 768 822 768 (-1821) 699 753 839) (f7 822 768 (-1831) (-2455) 644 699 784) (f7 779 725 768 (-1837) 699 61 729) (f7 0 768 1 (-271) 789 814 0) (f7 0 0 735 789 735 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 3504 3528 3473 3528 0 0) (f7 0 3449 3473 3528 3550 3495 0) (f7 3533 3504 3528 (-810) 0 3538 3483) (f7 3479 3533 3619 (-1440) 3550 3495 3440) (f7 3424 3479 3564 3550 29 2163 3495) (f7 0 3455 3509 3495 3440 3386 0) (f7 0 0 3455 3440 3386 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-1904) (-527) (-582) (-533) 0 0) (f7 0 (-527) (-351) (-406) (-357) (-533) 0) (f7 (-1086) (-352) (-176) 0 (-555) (-370) (-546)) (f7 (-480) (-304) 0 (-176) (-352) (-411) (-549)) (f7 (-415) (-303) (-555) (-907) (-555) (-352) (-518)) (f7 0 (-479) (-303) (-361) (-367) (-528) 0) (f7 0 0 (-1182) (-846) (-1251) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-270) (-3) (-9) (-68) 0 0) (f7 0 (-18) (-179) (-500) (-260) (-68) 0) (f7 (-28) (-269) (-18) (-1577) (-1033) (-281) (-132)) (f7 3 (-136) (-194) (-370) (-1577) (-370) (-66)) (f7 0 (-242) (-370) (-1577) (-1033) (-194) (-18)) (f7 0 (-13) (-263) (-370) (-195) (-19) 0) (f7 0 0 (-13) 35 (-19) 0 0)
private def a0 : Fin 7 → ℤ := f7 1701 1701 1701 1701 1701 1701 1701
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 (-66) 0 (-33) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-66) 0 (-33) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-192) (-192) (-192) (-96) 0 0 0
private def b1 : Fin 7 → ℤ := f7 (-980) 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 9 0 (-9) (-18) (-26) 16 144
private def a8 : Fin 7 → ℤ := f7 18 9 0 (-9) (-18) 25 153
private def a9 : Fin 7 → ℤ := f7 (-3268) (-2235) (-2233) (-2233) (-2233) (-2232) (-3197)
private def a10 : Fin 7 → ℤ := f7 0 0 0 (-15) 2 2 2
private def a11 : Fin 7 → ℤ := f7 2239 2241 2242 2242 2244 1491 2244
private def a12 : Fin 7 → ℤ := f7 (-5) (-5) (-5) (-3) (-3) (-3) (-2)
private def a13 : Fin 7 → ℤ := f7 0 0 (-41) 2 0 2 3
private def b7 : Fin 7 → ℤ := f7 34 37 (-5) (-48) (-44) (-1) (-44)
private def b8 : Fin 7 → ℤ := f7 81 85 42 0 4 46 (-10)
private def b9 : Fin 7 → ℤ := f7 1075 1075 1075 1075 1075 1027 1071
private def b10 : Fin 7 → ℤ := f7 (-1359) (-1078) (-1078) (-1078) (-1078) (-1078) (-1078)
private def b11 : Fin 7 → ℤ := f7 (-2) (-3) (-5) (-5) (-5) (-7) (-5)
private def b12 : Fin 7 → ℤ := f7 2 0 0 0 0 (-2) 0
private def b13 : Fin 7 → ℤ := f7 2 2 0 2 0 0 (-5)
private def a14 : Fin 7 → ℤ := f7 (-4) 22 67 35 4 0 74
private def a15 : Fin 7 → ℤ := f7 (-369) (-47) (-3) (-34) (-65) (-69) 5
private def a16 : Fin 7 → ℤ := f7 1492 1452 1420 1398 1427 1499 1570
private def a17 : Fin 7 → ℤ := f7 (-1918) (-1490) (-1489) (-1476) (-1462) (-1487) (-1815)
private def a18 : Fin 7 → ℤ := f7 225 209 211 195 209 211 187
private def a19 : Fin 7 → ℤ := f7 (-206) (-222) (-220) (-394) (-223) (-212) (-196)
private def b14 : Fin 7 → ℤ := f7 2138 2010 2382 2357 2313 2260 2322
private def b15 : Fin 7 → ℤ := f7 26 (-18) 16 (-9) (-52) (-105) (-44)
private def b16 : Fin 7 → ℤ := f7 42 (-65) (-91) (-107) (-91) (-69) (-28)
private def b17 : Fin 7 → ℤ := f7 (-182) (-134) (-118) (-128) (-112) (-64) (-48)
private def b18 : Fin 7 → ℤ := f7 0 16 64 54 70 86 134
private def b19 : Fin 7 → ℤ := f7 86 (-333) 92 108 156 (-190) 220
private def a20 : Fin 7 → ℤ := f7 (-880) (-880) (-880) (-880) (-880) (-880) (-977)
private def a21 : Fin 7 → ℤ := f7 1572 1318 1572 1572 1572 1474 1408
private def a22 : Fin 7 → ℤ := f7 (-692) (-764) (-692) (-692) (-692) (-692) (-692)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 12 28 6 22 0 16 (-6)
private def b21 : Fin 7 → ℤ := f7 22 38 0 (-46) 0 26 42
private def b22 : Fin 7 → ℤ := f7 (-58) (-80) (-64) (-86) (-70) (-527) (-76)
private def b23 : Fin 7 → ℤ := f7 861 839 855 833 849 827 843
private def b24 : Fin 7 → ℤ := f7 (-987) (-833) (-855) (-839) (-861) (-845) (-1087)
private def a25 : Fin 7 → ℤ := f7 38 0 (-22) (-45) (-85) (-107) (-130)
private def a26 : Fin 7 → ℤ := f7 0 (-40) (-63) (-85) (-123) (-145) (-168)
private def a27 : Fin 7 → ℤ := f7 45 30 18 19 20 20 (-28)
private def a28 : Fin 7 → ℤ := f7 71 23 8 9 10 11 (-2)
private def a29 : Fin 7 → ℤ := f7 (-37) 11 (-1) (-6) 1 2 (-142)
private def b25 : Fin 7 → ℤ := f7 34 (-4) (-28) (-53) (-28) (-18) 8
private def b26 : Fin 7 → ℤ := f7 62 (-479) 0 (-232) 0 10 35
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-13)
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b29 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a30 : Fin 7 → ℤ := f7 61 0 34 (-4) 50 (-10) 44
private def a31 : Fin 7 → ℤ := f7 41 3 57 (-3) 30 (-8) 47
private def a32 : Fin 7 → ℤ := f7 (-145) (-65) (-27) (-16) 0 (-28) (-214)
private def a33 : Fin 7 → ℤ := f7 0 (-80) (-108) (-91) (-81) (-43) 37
private def b30 : Fin 7 → ℤ := f7 107 58 43 (-6) 0 (-70) (-38)
private def b31 : Fin 7 → ℤ := f7 165 96 128 58 64 15 0
private def b32 : Fin 7 → ℤ := f7 (-53) (-22) 6 (-9) 0 (-59) (-139)
private def b33 : Fin 7 → ℤ := f7 (-58) (-138) (-203) (-188) (-203) (-176) (-144)
private def a34 : Fin 7 → ℤ := f7 205 197 37 (-123) 64 251 603
private def a35 : Fin 7 → ℤ := f7 27 59 53 85 80 112 106
private def a36 : Fin 7 → ℤ := f7 (-429) (-117) (-123) (-91) (-59) (-64) (-32)
private def a37 : Fin 7 → ℤ := f7 53 85 80 112 106 138 133
private def a38 : Fin 7 → ℤ := f7 (-133) (-212) (-106) (-122) (-80) (-85) (-53)
private def b34 : Fin 7 → ℤ := f7 64 235 539 (-313) 1532 2220 3041
private def b35 : Fin 7 → ℤ := f7 27 11 0 (-11) (-27) (-43) (-58)
private def b36 : Fin 7 → ℤ := f7 0 (-11) (-27) (-43) (-352) (-74) (-90)
private def b37 : Fin 7 → ℤ := f7 313 297 286 275 259 244 228
private def b38 : Fin 7 → ℤ := f7 (-190) (-206) (-260) (-238) (-253) (-264) (-275)
private def a39 : Fin 7 → ℤ := f7 0 21 10 30 25 68 57
private def a40 : Fin 7 → ℤ := f7 (-467) (-446) (-457) (-437) (-442) (-399) (-410)
private def a41 : Fin 7 → ℤ := f7 374 369 389 378 377 416 437
private def b39 : Fin 7 → ℤ := f7 0 10 (-33) (-23) (-34) (-38) (-48)
private def b40 : Fin 7 → ℤ := f7 0 10 (-33) (-23) (-34) (-38) (-48)
private def b41 : Fin 7 → ℤ := f7 72 61 38 28 24 14 23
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
  | 14 => a3 (xIdx s) + a11 (xIdx s) + a34 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b34 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a30 (xIdx s) + b30 (yIdx s)
  | 22 => m14 s
  | 24 => a37 (xIdx s) + b37 (yIdx s)
  | 25 => a40 (xIdx s) + b40 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m5 s + a18 (xIdx s) + a22 (xIdx s) + a26 (xIdx s) + b18 (yIdx s) + b22 (yIdx s) + b26 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a33 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b33 (yIdx s)
  | 33 => m9 s
  | 34 => a23 (xIdx s) + a28 (xIdx s) + a38 (xIdx s) + b23 (yIdx s) + b28 (yIdx s) + b38 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a41 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b41 (yIdx s)
  | 43 => m13 s + a19 (xIdx s) + a31 (xIdx s) + b19 (yIdx s) + b31 (yIdx s)
  | 45 => m15 s
  | 48 => a24 (xIdx s) + a29 (xIdx s) + b24 (yIdx s) + b29 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 1)) && (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 1 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 20 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ 992 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 10 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3974 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 13 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 188 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 13 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 4268 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -546 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1701 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 4, fun _ => 0), (26, a8, 0, fun s => 10 * s ^ 2), (2, a9, 2, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 17 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 2 * s ^ 2), (7, a16, 2, fun s => 8 * s ^ 2), (3, a17, 4, fun _ => 0), (27, a18, 0, fun _ => 0), (43, a19, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 14 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, 2, fun _ => 0), (13, a21, 0, fun _ => 0), (27, a22, 0, fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a25, 6, fun _ => 0), (27, a26, 0, fun s => 1 * s ^ 2), (6, a27, (-4), fun _ => 0), (34, a28, 0, fun _ => 0), (48, a29, 0, fun s => 12 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 35 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a30, 0, fun _ => 0), (43, a31, 0, fun s => 6 * s ^ 2), (10, a32, 0, fun _ => 0), (32, a33, 0, fun s => 20 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 5 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a34, 0, fun s => 16 * s ^ 2), (4, a35, 0, fun _ => 0), (9, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun s => 8 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a39, 0, fun _ => 0), (25, a40, 0, fun _ => 0), (38, a41, 0, fun s => 24 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 4, fun _ => 0), (26, b8, 0, fun s => 10 * s ^ 2), (2, b9, 0, fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 39 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 2 * s ^ 2), (7, b16, 0, fun s => 8 * s ^ 2), (3, b17, 8, fun _ => 0), (27, b18, 0, fun _ => 0), (43, b19, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 2270 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, 0, fun _ => 0), (13, b21, 0, fun _ => 0), (27, b22, 0, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 5 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 2 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b25, (-6), fun _ => 0), (27, b26, 0, fun s => 1 * s ^ 2), (6, b27, 6, fun _ => 0), (34, b28, 0, fun _ => 0), (48, b29, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 34 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b30, 0, fun _ => 0), (43, b31, 0, fun s => 6 * s ^ 2), (10, b32, 0, fun _ => 0), (32, b33, 0, fun s => 20 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -63 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b34, 8, fun s => 16 * s ^ 2), (4, b35, 0, fun _ => 0), (9, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun s => 8 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b39, 0, fun _ => 0), (25, b40, 0, fun _ => 0), (38, b41, 0, fun s => 24 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 229430 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 215098 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_27_1 : q 27 ≠ 1) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 27 && (q i).val == 1)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 1) = false := beq_false_of_ne (fun e => hne_27_1 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 43 && (q i).val == 1)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 1) = false := beq_false_of_ne (fun e => hne_43_1 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 28)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 28) = false := beq_false_of_ne (fun e => hne_43_28 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 444528 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 20 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (4 + X (q 8) + X (q 26)) ^ 2 + (4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47, Yf_35, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 992 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 10 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 3974 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 188 := by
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
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 13 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 4268 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -546 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 1701 := by
    convert chainVal_zero_le_dpList xq sx0 1701 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (10 * Sx q 9 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx1 17 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_35, Xf_6, Xf_47]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) - (2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList xq sx2 14 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_43, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) - (1 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2) ≤ 35 := by
    convert chainVal_zero_le_dpList xq sx4 35 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) - (6 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx5 5 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) - (16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (10 * Sy q 9 ^ 2) ≤ 39 := by
    convert chainVal_zero_le_dpList yq sy1 39 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_35, Yf_6, Yf_47]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) - (2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 2270 := by
    convert chainVal_zero_le_dpList yq sy2 2270 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_43, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (5 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy3 2 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_4 : (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) - (1 * Sy q 14 ^ 2) ≤ 34 := by
    convert chainVal_zero_le_dpList yq sy4 34 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_5 : (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) - (6 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ -63 := by
    convert chainVal_zero_le_dpList yq sy5 (-63) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 1 := by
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) + (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) + (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) + (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) + (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) + (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) + (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) + (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) + (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a35 (xq 4) + b35 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a20 (xq 6) + a27 (xq 6) + b20 (yq 6) + b27 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a36 (xq 9) + b36 (yq 9)) + (a32 (xq 10) + b32 (yq 10)) + 0 + (a39 (xq 12) + b39 (yq 12)) + (m4 (q 13) + a21 (xq 13) + a25 (xq 13) + b21 (yq 13) + b25 (yq 13)) + (a3 (xq 14) + a11 (xq 14) + a34 (xq 14) + b3 (yq 14) + b11 (yq 14) + b34 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a30 (xq 21) + b30 (yq 21)) + (m14 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a40 (xq 25) + b40 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m5 (q 27) + a18 (xq 27) + a22 (xq 27) + a26 (xq 27) + b18 (yq 27) + b22 (yq 27) + b26 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a33 (xq 32) + b5 (yq 32) + b12 (yq 32) + b33 (yq 32)) + (m9 (q 33)) + (a23 (xq 34) + a28 (xq 34) + a38 (xq 34) + b23 (yq 34) + b28 (yq 34) + b38 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a41 (xq 38) + b6 (yq 38) + b13 (yq 38) + b41 (yq 38)) + 0 + 0 + 0 + 0 + (m13 (q 43) + a19 (xq 43) + a31 (xq 43) + b19 (yq 43) + b31 (yq 43)) + 0 + (m15 (q 45)) + 0 + 0 + (a24 (xq 48) + a29 (xq 48) + b24 (yq 48) + b29 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 10 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 13 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 10 * Sx q 9 ^ 2 + 2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 1 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2 + 6 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 10 * Sy q 9 ^ 2 + 2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 5 * Sy q 7 ^ 2 + 1 * Sy q 14 ^ 2 + 6 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 176 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L10


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43n1 h43n28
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
  have hne_43_1 : q 43 ≠ 1 := fun e => h43n1 (by
    have hv : 7 * (g 43).1.val + (g 43).2.val = 1 := congrArg Fin.val e
    have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
  have hne_43_28 : q 43 ≠ 28 := fun e => h43n28 (by
    have hv : 7 * (g 43).1.val + (g 43).2.val = 28 := congrArg Fin.val e
    have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
  by_cases heq_27_1 : q 27 = 1
  · by_cases heq_43_46 : q 43 = 46
    · by_cases heq_7_4 : q 7 = 4
      · by_cases heq_9_36 : q 9 = 36
        · exact L0.bound q heq_7_4 heq_9_36 hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 heq_43_46 hq44 hq47
        ·
          by_cases heq_9_45 : q 9 = 45
          · exact L1.bound q heq_7_4 heq_9_45 hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 heq_43_46 hq44 hq47
          · exact L2.bound q heq_7_4 hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 heq_43_46 hq44 hq47 heq_9_36 heq_9_45
      ·
        by_cases heq_7_3 : q 7 = 3
        · by_cases heq_31_34 : q 31 = 34
          · exact L3.bound q heq_7_3 hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 heq_31_34 hq35 hq39 hq41 heq_43_46 hq44 hq47
          · exact L4.bound q heq_7_3 hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 heq_43_46 hq44 hq47 heq_31_34
        · exact L5.bound q hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 heq_43_46 hq44 hq47 heq_7_3 heq_7_4
    ·
      by_cases heq_43_44 : q 43 = 44
      · by_cases heq_9_36 : q 9 = 36
        · exact L6.bound q heq_9_36 hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 heq_43_44 hq44 hq47
        ·
          by_cases heq_9_45 : q 9 = 45
          · exact L7.bound q heq_9_45 hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 heq_43_44 hq44 hq47
          · exact L8.bound q hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 heq_43_44 hq44 hq47 heq_9_36 heq_9_45
      · exact L9.bound q hq11 hq17 hq19 hq20 hq23 heq_27_1 hq29 hq35 hq39 hq41 hq44 hq47 hne_43_1 hne_43_28 heq_43_44 heq_43_46
  · exact L10.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 heq_27_1 hne_43_1 hne_43_28

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2.solve
