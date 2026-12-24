import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2: closes g 43 != (0, 1), (4, 0) via 10 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2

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
private def U : Fin 49 → ℤ := f49 (f7 (-16567) (-13495) 0 0 (-11219) 61952 0) (f7 77440 1 64000 1 133952 (-11715) 85120) (f7 1 0 (-14518) 135616 (-11094) 137280 122304) (f7 0 0 231552 (-12658) (-2449) (-18284) 1) (f7 (-16567) 163904 (-16567) 1 2994 (-4422) 1) (f7 233856 (-16567) (-5287) (-914) 157248 (-16567) 236160) (f7 (-16567) 6549 142272 59904 (-16567) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 103654 74741 67108 0 0 0) (f7 0 59091 39315 33276 39140 0 0) (f7 75047 39315 22839 19703 22839 39147 0) (f7 67079 33477 19703 16567 19703 33458 66959) (f7 74570 39315 22839 19703 22839 39147 76367) (f7 0 0 39322 33281 39147 0 0) (f7 0 0 75890 66904 75288 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 18297 17017 16249 0 0 0) (f7 0 15009 9954 13945 13689 0 0) (f7 15993 14201 12921 12153 11897 12153 0) (f7 9292 12921 11641 10873 (-15765) (-1129) 11133) (f7 12264 11496 (-11997) 10105 9849 1822 10365) (f7 0 0 0 (-2689) 88 0 0) (f7 0 0 9192 9448 9708 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 25620 24340 23572 0 0 0) (f7 0 23316 22036 21268 21012 0 0) (f7 23316 21524 20244 19476 (-2938) 9144 0) (f7 21379 20244 18964 18196 (-8442) 18196 18455) (f7 19587 5503 18196 (-10268) (-2938) 9144 17687) (f7 0 0 17283 4633 7411 0 0) (f7 0 0 16515 16771 17031 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-8404) (-336) (-200) 0 0 0) (f7 0 623 (-876) (-636) (-97) 0 0) (f7 (-156) (-876) (-5675) (-876) (-156) 863 0) (f7 (-240) (-636) (-876) (-13552) (-9547) 1283 103) (f7 0 (-97) (-5026) (-97) 623 89 3501) (f7 0 0 383 (-1883) 1342 0 0) (f7 0 0 1582 35 2542 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 719 480 383 0 0 0) (f7 0 1259 (-240) 0 9 0 0) (f7 480 (-240) (-480) (-240) 480 1499 0) (f7 343 0 (-240) 0 719 1919 3417) (f7 583 719 (-4444) (-8374) 1439 672 1741) (f7 0 0 1679 1919 2638 0 0) (f7 0 0 2878 3597 4317 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 9571 6380 4102 0 0 0) (f7 0 7292 4102 1823 456 0 0) (f7 8203 5925 (-24006) 456 (-23069) (-1367) 0) (f7 5925 3646 (-28686) (-33968) (-1367) (-1823) (-1367)) (f7 4557 (-11036) 911 456 (-911) (-1367) (-911)) (f7 0 0 456 0 456 0 0) (f7 0 0 911 456 911 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 9115 5925 3646 0 0 0) (f7 0 (-8094) 3646 (-17438) 0 0 0) (f7 (-104) (-14197) (-24462) (-29744) (-1367) (-1823) 0) (f7 5469 3190 1823 (-34423) (-1823) (-14281) (-1823)) (f7 4102 1823 (-22414) 0 (-1367) (-1823) (-1367)) (f7 0 0 0 (-456) 0 0 0) (f7 0 0 456 0 456 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 3172 (-8383) 2001 0 0 0) (f7 0 2148 1124 1979 1299 0 0) (f7 0 1124 2148 0 2048 1292 0) (f7 0 2148 0 (-2048) 3072 2175 (-5784)) (f7 0 1124 2048 2998 2316 1292 (-10008)) (f7 0 0 1117 1974 1292 0 0) (f7 0 0 (-9531) 1292 (-8929) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 756 (-268) (-1292) 0 0 0) (f7 0 (-268) (-1292) (-1974) (-1117) 0 0) (f7 (-268) (-1292) (-4976) (-8560) (-2048) (-1124) 0) (f7 (-1151) (-2175) (-8560) (-12144) (-8560) (-2148) (-2057)) (f7 (-268) (-1292) (-2048) (-1124) (-4976) (-1124) (-4745)) (f7 0 0 (-1299) (-1979) (-1124) 0 0) (f7 0 0 (-4267) (-2001) (-2148) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 730 (-422) (-1574) 0 0 0) (f7 0 131 (-1021) (-422) (-846) 0 0) (f7 (-2173) (-1021) (-427) (-3169) (-865) (-853) 0) (f7 (-1112) (-427) (-1579) (-427) 287 159 (-6905)) (f7 40 (-1021) (-427) (-3169) (-865) (-853) 0) (f7 0 0 (-1027) (-427) (-853) 0 0) (f7 0 0 (-427) (-6850) (-9793) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 3157 2005 1579 0 0 0) (f7 0 2005 853 (-85) 1027 0 0) (f7 0 853 865 1579 427 1021 0) (f7 993 (-159) (-287) (-11279) 1579 427 1112) (f7 477 853 865 0 427 1021 2173) (f7 0 0 846 422 1021 0 0) (f7 0 0 1998 1574 422 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 9536 9512 9536 0 0 0) (f7 0 9560 9536 9512 9536 0 0) (f7 9704 3419 9560 9536 (-5551) 9536 0) (f7 9728 9608 (-11980) 9560 9536 9560 9536) (f7 9752 9632 9560 (-11203) 9512 9536 9512) (f7 0 0 9584 9560 9536 0 0) (f7 0 0 9560 9536 9512 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 48 24 0 0 0 0) (f7 0 24 0 (-24) (-96) 0 0) (f7 24 0 24 0 (-120) (-193) 0) (f7 0 (-24) 0 24 (-34444) (-168) (-193)) (f7 24 0 24 0 (-72) (-144) (-168)) (f7 0 0 0 24 (-48) 0 0) (f7 0 0 24 0 24 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-9555) (-8147) (-3923) 0 0 0) (f7 0 (-10963) (-9555) (-5331) 1709 0 0) (f7 (-8147) (-9555) (-8147) (-3923) 3117 12973 0) (f7 (-3923) (-5331) (-3923) 301 7341 17197 29869) (f7 3117 1709 3117 7341 14381 24237 36909) (f7 0 0 12973 17197 24237 0 0) (f7 0 0 25645 29869 36909 0 0)
private def a0 : Fin 7 → ℤ := f7 (-12380) (-12375) (-12385) (-12396) (-12391) (-12401) (-12412)
private def a1 : Fin 7 → ℤ := f7 (-3015) (-3026) (-3036) (-3031) (-3685) (-3052) (-3047)
private def a2 : Fin 7 → ℤ := f7 (-967) 670 675 0 654 644 649
private def a3 : Fin 7 → ℤ := f7 14778 14767 14757 14762 14108 12842 14747
private def a4 : Fin 7 → ℤ := f7 11 0 (-11) (-5) (-16) (-26) (-21)
private def a5 : Fin 7 → ℤ := f7 11 0 (-11) (-5) (-16) (-26) (-21)
private def b0 : Fin 7 → ℤ := f7 0 (-275) 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 (-3385) 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 (-649) 0
private def a6 : Fin 7 → ℤ := f7 117 144 117 91 117 144 117
private def a7 : Fin 7 → ℤ := f7 27 0 (-27) 0 27 0 (-2953)
private def a8 : Fin 7 → ℤ := f7 (-352) (-235) (-123) (-235) (-117) (-235) (-117)
private def a9 : Fin 7 → ℤ := f7 (-235) (-117) 0 (-117) 0 (-112) (-225)
private def a10 : Fin 7 → ℤ := f7 (-230) (-112) (-230) (-112) (-225) (-112) 5
private def a11 : Fin 7 → ℤ := f7 (-5) 112 (-5) 112 0 112 230
private def b6 : Fin 7 → ℤ := f7 37 0 (-37) (-74) (-112) (-149) (-186)
private def b7 : Fin 7 → ℤ := f7 37 0 (-37) (-74) (-112) (-149) (-2918)
private def b8 : Fin 7 → ℤ := f7 235 165 37 91 37 (-91) (-48)
private def b9 : Fin 7 → ℤ := f7 0 (-128) (-197) (-232) (-284) (-336) (-464)
private def b10 : Fin 7 → ℤ := f7 128 0 (-54) 0 (-128) (-197) (-154)
private def b11 : Fin 7 → ℤ := f7 282 154 85 128 0 (-128) 0
private def a12 : Fin 7 → ℤ := f7 450 (-13778) 0 (-184) 0 (-184) 0
private def a13 : Fin 7 → ℤ := f7 506 225 56 (-128) 56 (-128) 56
private def a14 : Fin 7 → ℤ := f7 0 0 0 (-128) 0 (-128) (-450)
private def a15 : Fin 7 → ℤ := f7 450 128 0 (-322) (-450) (-578) (-578)
private def a16 : Fin 7 → ℤ := f7 578 256 128 (-194) (-322) (-13686) (-322)
private def b12 : Fin 7 → ℤ := f7 1409 6626 6807 6712 6893 6799 6980
private def b13 : Fin 7 → ℤ := f7 (-5515) (-297) (-117) (-211) (-30) (-125) 56
private def b14 : Fin 7 → ℤ := f7 (-8315) (-8275) (-8147) (-8185) (-7979) (-8017) (-10959)
private def b15 : Fin 7 → ℤ := f7 (-336) (-130) (-168) (-43) 0 43 86
private def b16 : Fin 7 → ℤ := f7 8233 8195 8323 7150 8491 8531 8659
private def a17 : Fin 7 → ℤ := f7 416 32 21 11 0 (-11) (-1536)
private def a18 : Fin 7 → ℤ := f7 21 (-1504) (-1515) (-1525) (-1536) (-19531) (-1931)
private def a19 : Fin 7 → ℤ := f7 1557 405 21 11 0 (-11) (-21)
private def a20 : Fin 7 → ℤ := f7 (-1945) (-25) 0 (-11) (-21) (-32) (-1184)
private def b17 : Fin 7 → ℤ := f7 (-176) (-175) (-175) 42 0 (-11) 206
private def b18 : Fin 7 → ℤ := f7 (-423) (-206) (-248) (-2403) (-42) (-257) (-41)
private def b19 : Fin 7 → ℤ := f7 217 206 165 381 382 382 599
private def b20 : Fin 7 → ℤ := f7 (-866) (-217) (-216) 0 (-42) (-52) (-701)
private def a21 : Fin 7 → ℤ := f7 25299 24915 25299 22503 28371 31059 34515
private def a22 : Fin 7 → ℤ := f7 (-10016) (-10016) (-10016) (-10016) (-10016) (-10016) (-10016)
private def a23 : Fin 7 → ℤ := f7 19970 19970 19970 19970 19970 19970 19970
private def a24 : Fin 7 → ℤ := f7 (-9954) (-9954) (-9954) (-9954) (-9954) (-9954) (-9954)
private def b21 : Fin 7 → ℤ := f7 3456 1536 384 0 185 (-12477) 3456
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 234 (-585) (-507) 156 (-78) 0 78
private def a26 : Fin 7 → ℤ := f7 9722 9488 9566 9644 9410 9488 10151
private def a27 : Fin 7 → ℤ := f7 (-15732) (-10380) (-9754) (-9761) (-9754) (-10385) (-11020)
private def a28 : Fin 7 → ℤ := f7 635 0 (-1109) (-625) (-631) (-5) 635
private def b25 : Fin 7 → ℤ := f7 876 333 633 90 243 (-300) 0
private def b26 : Fin 7 → ℤ := f7 933 390 543 0 300 (-243) 57
private def b27 : Fin 7 → ℤ := f7 (-1573) (-933) (-454) (-112) (-280) (-913) (-1796)
private def b28 : Fin 7 → ℤ := f7 621 (-19) (-657) (-821) (-478) 0 640
private def a29 : Fin 7 → ℤ := f7 17603 15292 14005 13743 14504 2558 19098
private def a30 : Fin 7 → ℤ := f7 (-1246) (-996) (-747) (-498) (-747) 0 249
private def a31 : Fin 7 → ℤ := f7 (-249) 0 249 498 747 996 1246
private def a32 : Fin 7 → ℤ := f7 (-13992) (-13743) (-13493) (-13244) (-12995) (-12746) (-12497)
private def b29 : Fin 7 → ℤ := f7 512 770 2906 (-43) 10419 16649 22881
private def b30 : Fin 7 → ℤ := f7 (-6402) 0 101 699 275 19 (-404)
private def b31 : Fin 7 → ℤ := f7 0 443 544 1142 719 463 39
private def b32 : Fin 7 → ℤ := f7 (-482) (-906) (-1162) (-1585) (-1841) (-1585) (-1142)
private def a33 : Fin 7 → ℤ := f7 (-163) 0 (-249) 0 (-249) (-412) (-6835)
private def a34 : Fin 7 → ℤ := f7 (-477) (-228) (-477) (-640) (-477) (-726) (-477)
private def a35 : Fin 7 → ℤ := f7 477 726 0 640 477 (-1304) 477
private def b33 : Fin 7 → ℤ := f7 0 600 5 606 180 17 120
private def b34 : Fin 7 → ℤ := f7 (-1206) (-606) (-1201) (-1194) (-1091) (-1341) (-1086)
private def b35 : Fin 7 → ℤ := f7 481 735 486 588 426 0 600
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a6 (xIdx s) + b1 (yIdx s) + b6 (yIdx s)
  | 10 => a27 (xIdx s) + b27 (yIdx s)
  | 12 => a33 (xIdx s) + b33 (yIdx s)
  | 14 => a2 (xIdx s) + a9 (xIdx s) + a29 (xIdx s) + b2 (yIdx s) + b9 (yIdx s) + b29 (yIdx s)
  | 15 => m0 s + m4 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 21 => m10 s + a25 (xIdx s) + b25 (yIdx s)
  | 22 => m12 s
  | 24 => a31 (xIdx s) + b31 (yIdx s)
  | 25 => a34 (xIdx s) + b34 (yIdx s)
  | 26 => m3 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 27 => a15 (xIdx s) + a18 (xIdx s) + a21 (xIdx s) + b15 (yIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 31 => m1 s + m5 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => a4 (xIdx s) + a10 (xIdx s) + a28 (xIdx s) + b4 (yIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 33 => m7 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a32 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b32 (yIdx s)
  | 37 => m9 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a35 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b35 (yIdx s)
  | 43 => m11 s + a16 (xIdx s) + a26 (xIdx s) + b16 (yIdx s) + b26 (yIdx s)
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 4 && s.val != 36 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 40 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((-10 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 26624 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 59 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 220 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 113 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -1273 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 6 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 9536 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 352 * ((4 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ -10963 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, 2, fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 2 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 4 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, 6, fun _ => 0), (26, a7, 0, fun s => 36 * s ^ 2), (2, a8, (-4), fun _ => 0), (14, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 29 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 14 * s ^ 2), (3, a14, (-2), fun _ => 0), (27, a15, 0, fun _ => 0), (43, a16, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, 0, fun _ => 0), (27, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 96 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, a21, 4, fun s => 96 * s ^ 2), (6, a22, (-4), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 24915 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a25, 0, fun _ => 0), (43, a26, 0, fun s => 32 * s ^ 2), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 29 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun s => 128 * s ^ 2), (4, a30, 4, fun _ => 0), (24, a31, 0, fun _ => 0), (34, a32, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a33, 0, fun _ => 0), (25, a34, 0, fun _ => 0), (38, a35, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, 8, fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, 6, fun _ => 0), (26, b7, 0, fun s => 22 * s ^ 2), (2, b8, 2, fun _ => 0), (14, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 14 * s ^ 2), (3, b14, 8, fun _ => 0), (27, b15, 0, fun _ => 0), (43, b16, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 6893 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 6, fun _ => 0), (27, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 54 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, b21, 0, fun s => 96 * s ^ 2), (6, b22, 6, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 0, fun _ => 0), (43, b26, 0, fun s => 85 * s ^ 2), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 2 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun s => 128 * s ^ 2), (4, b30, (-4), fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2089286 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1516773 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq7 : q 7 = 4) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq45 : q 45 = 40) (hq47 : q 47 = 0) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3606059 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 26624 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_4, Xf_48, Xf_7, Xf_0, Yf_4, Yf_48, Yf_7, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 59 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 220 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 113 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -1273 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m10 (q 21) + m11 (q 43)) - 6 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 9536 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : m12 (q 22) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -10963 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_40, Yf_40]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (2 * Sx q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx0 4 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) - (36 * Sx q 9 ^ 2 + 29 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3) + a15 (xq 27) + a16 (xq 43)) - (14 * Sx q 16 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx2 2 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq35, hq39, hq47, Xf_4, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq41, Xf_20, Xf_13, Xf_42]; ring
  have hcx_4 : (a21 (xq 27) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (96 * Sx q 14 ^ 2) ≤ 24915 := by
    convert chainVal_zero_le_dpList xq sx4 24915 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq13, hq41, Xf_20, Xf_42]; ring
  have hcx_5 : (a25 (xq 21) + a26 (xq 43) + a27 (xq 10) + a28 (xq 32)) - (32 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 29 := by
    convert chainVal_zero_le_dpList xq sx5 29 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 24) + a32 (xq 34)) - (128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) - (22 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy1 3 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3) + b15 (yq 27) + b16 (yq 43)) - (14 * Sy q 16 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 6893 := by
    convert chainVal_zero_le_dpList yq sy2 6893 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq35, hq39, hq47, Yf_4, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) - (54 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq41, Yf_20, Yf_13, Yf_42]; ring
  have hcy_4 : (b21 (yq 27) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (96 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq13, hq41, Yf_20, Yf_42]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 43) + b27 (yq 10) + b28 (yq 32)) - (85 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy5 2 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) - (128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy7 1 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 21) + m11 (q 43)) + (m12 (q 22)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3) + a15 (xq 27) + a16 (xq 43)) + (a17 (xq 6) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 27) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 21) + a26 (xq 43) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 24) + a32 (xq 34)) + (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3) + b15 (yq 27) + b16 (yq 43)) + (b17 (yq 6) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 27) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 43) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a8 (xq 2) + b0 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + 0 + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a6 (xq 8) + b1 (yq 8) + b6 (yq 8)) + 0 + (a27 (xq 10) + b27 (yq 10)) + 0 + (a33 (xq 12) + b33 (yq 12)) + 0 + (a2 (xq 14) + a9 (xq 14) + a29 (xq 14) + b2 (yq 14) + b9 (yq 14) + b29 (yq 14)) + (m0 (q 15) + m4 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + (m10 (q 21) + a25 (xq 21) + b25 (yq 21)) + (m12 (q 22)) + 0 + (a31 (xq 24) + b31 (yq 24)) + (a34 (xq 25) + b34 (yq 25)) + (m3 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + (a15 (xq 27) + a18 (xq 27) + a21 (xq 27) + b15 (yq 27) + b18 (yq 27) + b21 (yq 27)) + 0 + 0 + 0 + (m1 (q 31) + m5 (q 31) + a13 (xq 31) + b13 (yq 31)) + (a4 (xq 32) + a10 (xq 32) + a28 (xq 32) + b4 (yq 32) + b10 (yq 32) + b28 (yq 32)) + (m7 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a32 (xq 34) + b19 (yq 34) + b23 (yq 34) + b32 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a35 (xq 38) + b5 (yq 38) + b11 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + (m11 (q 43) + a16 (xq 43) + a26 (xq 43) + b16 (yq 43) + b26 (yq 43)) + 0 + 0 + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 59 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 113 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 6 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 3 ^ 2 + 36 * Sx q 9 ^ 2 + 29 * Sx q 3 ^ 2 + 14 * Sx q 16 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 7 ^ 2 + 96 * Sx q 14 ^ 2 + 32 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 22 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 14 * Sy q 16 ^ 2 + 32 * Sy q 4 ^ 2 + 54 * Sy q 7 ^ 2 + 96 * Sy q 14 ^ 2 + 85 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1792 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-4305) (-3537) 0 0 0 15488 1) (f7 19360 1 16000 0 33488 (-3153) 21280) (f7 1 1 (-3453) 33904 (-3147) 34320 30576) (f7 1 0 57888 0 (-981) 0 1) (f7 (-4305) 40976 (-4305) 1 2 (-1547) (-1635)) (f7 58464 (-4305) (-1213) 1 39312 (-4305) 59040) (f7 (-4305) 1160 35568 16848 (-4305) 64800 (-2576))
private def V : Fin 49 → ℤ := f49 (f7 0 26177 18963 16945 0 0 0) (f7 0 14907 9947 8788 9924 0 0) (f7 18857 9957 5873 5089 5873 9924 0) (f7 16862 8486 5089 4305 5089 8500 16775) (f7 18773 9957 5873 5089 5873 9924 19077) (f7 0 0 9957 8465 9933 14877 0) (f7 0 0 18937 0 18813 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 1724 1404 1212 0 0 0) (f7 0 1148 828 (-920) 572 0 0) (f7 1148 700 380 (-7464) 124 (-2560) 0) (f7 (-1584) 380 60 (-132) (-196) (-3296) 10) (f7 (-886) 188 (-5631) (-324) (-5620) (-2560) (-132)) (f7 0 0 (-2594) (-3272) (-2560) (-720) 0) (f7 0 0 (-135) 0 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-5337) (-4430) (-1233) 0 0 0) (f7 0 (-4931) (-6399) (-1809) (-1873) 0 0) (f7 (-1297) (-1745) (-2065) (-2257) (-6448) (-2257) 0) (f7 (-1617) (-6766) (-2385) (-10959) (-9338) (-5741) (-2556)) (f7 (-1933) (-2257) (-8197) (-2769) (-7738) (-4902) (-2698)) (f7 0 0 (-2641) (-5839) (-4902) (-2839) 0) (f7 0 0 (-2701) 0 (-2445) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 148 96 44 0 0 0) (f7 0 304 (-52) 0 148 0 0) (f7 104 (-52) (-104) (-52) 104 (-107) 0) (f7 156 0 (-2255) (-3235) (-2078) 416 780) (f7 208 156 (-1077) (-2057) 312 572 936) (f7 0 0 364 (-269) 572 311 0) (f7 0 0 624 0 226 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 (-2108) 96 44 0 0 0) (f7 0 304 (-52) 0 148 0 0) (f7 (-85) (-52) (-104) (-52) (-1108) 356 0) (f7 156 0 (-52) (-3235) (-2078) 416 772) (f7 208 156 (-1077) 156 312 572 936) (f7 0 0 260 312 468 728 0) (f7 0 0 520 0 728 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 1664 2304 3200 0 0 0) (f7 0 1024 1664 2560 3712 0 0) (f7 256 640 1280 2176 3328 4736 0) (f7 128 512 1152 2048 3200 4608 6272) (f7 256 640 1280 2176 3328 4736 6400) (f7 0 0 1664 2560 3712 5120 0) (f7 0 0 2304 0 4352 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 2576 1792 1232 0 0 0) (f7 0 1754 46 672 336 0 0) (f7 (-1224) 1232 896 336 (-5744) (-112) 0) (f7 1232 (-3908) (-7179) 224 (-112) (-224) (-233)) (f7 896 336 0 (-6805) 0 (-112) (-121)) (f7 0 0 (-112) (-224) (-112) 103 0) (f7 0 0 0 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 9278 8597 8037 0 0 0) (f7 0 8494 7934 2222 7141 0 0) (f7 8718 7934 2411 1105 6805 5562 0) (f7 8158 7598 7038 6702 6590 6581 6693) (f7 7822 3890 6926 0 6478 6590 6805) (f7 0 0 6814 6702 6590 6581 0) (f7 0 0 6926 0 6805 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 146 (-2550) 454 0 0 0) (f7 0 (-110) (-14) (-150) 10 0 0) (f7 (-2444) (-23) 172 0 172 10 0) (f7 (-1745) 151 (-340) (-852) 0 219 (-1658)) (f7 233 (-23) 233 (-340) 256 10 (-2664)) (f7 0 0 (-23) 172 0 (-256) 0) (f7 0 0 (-2524) 0 (-2400) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 512 0 0 0 0 0) (f7 0 80 0 (-521) 23 0 0) (f7 0 (-10) (-966) (-1862) (-233) 23 0) (f7 37 (-219) 0 0 0 (-151) 23) (f7 246 (-10) (-966) 0 (-966) 23 279) (f7 0 0 (-10) (-198) 14 110 0) (f7 0 0 (-198) 0 (-466) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-2216) 0 0 0 0) (f7 0 (-880) 0 (-201) 23 0 0) (f7 154 (-10) 278 (-582) (-6) 23 0) (f7 (-1475) 154 (-582) (-1158) 566 241 (-1388)) (f7 (-2026) (-10) 278 566 278 23 204) (f7 0 0 (-10) 122 14 (-850) 0) (f7 0 0 (-2190) 0 (-274) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 562 274 166 0 0 0) (f7 0 258 (-14) (-598) 10 0 0) (f7 (-204) (-23) (-278) (-2132) (-1172) 10 0) (f7 47 (-278) (-2132) (-3092) (-2132) (-154) 134) (f7 (-119) (-23) (-278) (-2132) (-1172) 10 (-154)) (f7 0 0 (-23) (-276) 0 288 0) (f7 0 0 265 0 288 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-132) (-148) (-149) 0 0 0) (f7 0 (-115) (-132) (-148) (-149) 0 0) (f7 (-16) (-66) (-115) (-5408) (-128) (-144) 0) (f7 0 (-2330) (-66) (-124) (-5366) (-161) (-144)) (f7 7 (-42) (-59) (-108) (-128) (-144) (-161)) (f7 0 0 (-75) (-124) (-141) (-157) 0) (f7 0 0 (-59) 0 (-124) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 92 75 26 0 0 0) (f7 0 108 92 42 26 0 0) (f7 111 95 (-6894) (-8563) 9 (-40) 0) (f7 95 111 92 (-9998) (-8469) (-4266) (-49)) (f7 111 95 79 49 33 (-16) (-33)) (f7 0 0 95 99 49 0 0) (f7 0 0 116 0 99 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-1780) (-2836) (-3188) 0 0 0) (f7 0 (-1428) (-2484) (-2836) (-2484) 0 0) (f7 1388 (-372) (-1428) (-1780) (-1428) (-372) 0) (f7 3148 1388 332 (-20) 332 1388 3148) (f7 5612 3852 2796 2444 2796 3852 5612) (f7 0 0 5964 5612 5964 7020 0) (f7 0 0 9836 0 9836 0 0)
private def a0 : Fin 7 → ℤ := f7 86 65 0 22 0 (-22) (-165)
private def a1 : Fin 7 → ℤ := f7 (-1025) (-1047) (-1069) (-1090) (-1277) (-1133) (-1155)
private def a2 : Fin 7 → ℤ := f7 230 208 186 0 143 0 (-22)
private def a3 : Fin 7 → ℤ := f7 (-143) (-165) (-186) (-208) (-394) (-251) (-273)
private def a4 : Fin 7 → ℤ := f7 86 65 43 22 0 (-22) (-43)
private def a5 : Fin 7 → ℤ := f7 0 (-22) (-43) (-65) (-86) (-108) (-130)
private def b0 : Fin 7 → ℤ := f7 (-3281) (-3281) (-3281) (-3281) (-3281) (-3281) (-3281)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 (-153) 0 0
private def b2 : Fin 7 → ℤ := f7 153 (-264) (-264) (-264) (-264) (-264) (-264)
private def b3 : Fin 7 → ℤ := f7 (-838) (-838) (-838) (-838) (-991) (-1255) (-838)
private def b4 : Fin 7 → ℤ := f7 685 685 685 685 685 685 685
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 21 21
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 21 21
private def a8 : Fin 7 → ℤ := f7 0 (-10) 0 (-10) 0 (-10) (-21)
private def a9 : Fin 7 → ℤ := f7 10 0 10 0 10 0 (-10)
private def a10 : Fin 7 → ℤ := f7 (-10) (-21) (-10) (-21) (-10) (-21) (-31)
private def a11 : Fin 7 → ℤ := f7 21 10 0 10 0 10 0
private def b6 : Fin 7 → ℤ := f7 56 44 32 20 8 132 120
private def b7 : Fin 7 → ℤ := f7 12 0 (-12) (-24) (-36) 88 76
private def b8 : Fin 7 → ℤ := f7 (-1928) (-32) 0 32 0 (-32) (-1841)
private def b9 : Fin 7 → ℤ := f7 0 (-32) (-64) (-32) (-64) (-64) (-64)
private def b10 : Fin 7 → ℤ := f7 (-32) (-64) (-96) (-64) (-32) 0 32
private def b11 : Fin 7 → ℤ := f7 (-32) (-64) (-96) (-64) (-32) 0 32
private def a12 : Fin 7 → ℤ := f7 4419 768 4387 4339 4387 4339 4387
private def a13 : Fin 7 → ℤ := f7 32 80 (-1617) (-48) 0 (-48) 0
private def a14 : Fin 7 → ℤ := f7 (-2077) (-2109) (-2141) (-2223) (-2141) (-2173) (-2269)
private def a15 : Fin 7 → ℤ := f7 96 0 (-32) (-128) (-160) (-192) (-224)
private def a16 : Fin 7 → ℤ := f7 2333 2237 2205 2109 2077 2045 2077
private def b12 : Fin 7 → ℤ := f7 31 (-17) 11 (-28) 0 (-38) (-11)
private def b13 : Fin 7 → ℤ := f7 (-1462) 10 38 (-1) 27 (-12) 16
private def b14 : Fin 7 → ℤ := f7 (-131) (-55) (-23) (-46) 0 (-22) (-11)
private def b15 : Fin 7 → ℤ := f7 (-65) 11 (-12) 0 12 23 18
private def b16 : Fin 7 → ℤ := f7 1 (-22) 10 2 34 66 141
private def a17 : Fin 7 → ℤ := f7 0 (-99) (-65) (-7) 0 0 0
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 (-194) 0 (-1584)
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 3237 3237 3237 3237 3237 3237 3237
private def b18 : Fin 7 → ℤ := f7 (-284) 0 0 0 0 0 (-1056)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 5567 5318 5393 5659 6095 6746 7588
private def a22 : Fin 7 → ℤ := f7 (-5384) (-5405) (-5427) (-5471) (-5492) (-5514) (-5666)
private def a23 : Fin 7 → ℤ := f7 304 173 130 108 87 43 22
private def a24 : Fin 7 → ℤ := f7 (-121) (-77) (-34) (-44) (-65) (-87) (-304)
private def b21 : Fin 7 → ℤ := f7 1250 806 506 0 515 (-1358) 1340
private def b22 : Fin 7 → ℤ := f7 (-457) (-422) (-400) (-365) (-377) (-389) (-367)
private def b23 : Fin 7 → ℤ := f7 (-54) (-84) (-78) (-57) (-22) 0 35
private def b24 : Fin 7 → ℤ := f7 (-100) (-35) (-14) 22 10 (-2) (-67)
private def a25 : Fin 7 → ℤ := f7 (-85) (-152) 5 (-29) 67 0 157
private def a26 : Fin 7 → ℤ := f7 (-91) (-157) 0 (-197) 29 (-5) 152
private def a27 : Fin 7 → ℤ := f7 0 160 320 357 320 189 152
private def a28 : Fin 7 → ℤ := f7 (-219) (-255) (-415) (-423) (-387) (-227) (-67)
private def b25 : Fin 7 → ℤ := f7 2434 2384 2550 2441 2434 2384 2550
private def b26 : Fin 7 → ℤ := f7 2787 2677 2670 2621 2787 2677 2670
private def b27 : Fin 7 → ℤ := f7 (-4403) (-3147) (-2987) (-2953) (-2964) (-3124) (-3284)
private def b28 : Fin 7 → ℤ := f7 331 171 11 0 34 194 354
private def a29 : Fin 7 → ℤ := f7 (-128) (-64) 0 64 128 192 256
private def a30 : Fin 7 → ℤ := f7 (-128) (-64) 0 64 128 192 256
private def a31 : Fin 7 → ℤ := f7 (-3211) (-3147) (-3083) (-3019) (-2955) (-2891) (-2827)
private def a32 : Fin 7 → ℤ := f7 2827 2891 2955 3019 3083 3147 3211
private def b29 : Fin 7 → ℤ := f7 3097 3033 2969 3005 2941 2978 2965
private def b30 : Fin 7 → ℤ := f7 (-4686) (-3069) (-3083) (-3097) (-3060) (-3124) (-3188)
private def b31 : Fin 7 → ℤ := f7 (-1603) 14 0 (-14) 23 (-41) (-105)
private def b32 : Fin 7 → ℤ := f7 68 4 (-60) (-23) (-37) (-50) (-14)
private def a33 : Fin 7 → ℤ := f7 (-56) 6 0 (-85) 0 72 66
private def a34 : Fin 7 → ℤ := f7 (-194) (-109) (-194) (-200) (-138) (-66) (-128)
private def a35 : Fin 7 → ℤ := f7 66 128 43 37 31 194 109
private def b33 : Fin 7 → ℤ := f7 72 192 0 56 23 178 159
private def b34 : Fin 7 → ℤ := f7 16 136 (-56) 0 (-19) 122 103
private def b35 : Fin 7 → ℤ := f7 35 16 (-101) (-120) 0 2 58
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a6 (xIdx s) + b1 (yIdx s) + b6 (yIdx s)
  | 10 => a27 (xIdx s) + b27 (yIdx s)
  | 12 => a33 (xIdx s) + b33 (yIdx s)
  | 14 => m4 s + a2 (xIdx s) + a9 (xIdx s) + a29 (xIdx s) + b2 (yIdx s) + b9 (yIdx s) + b29 (yIdx s)
  | 15 => m0 s + m5 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 21 => m11 s + a25 (xIdx s) + b25 (yIdx s)
  | 22 => m13 s
  | 24 => a31 (xIdx s) + b31 (yIdx s)
  | 25 => a34 (xIdx s) + b34 (yIdx s)
  | 26 => m3 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 27 => a15 (xIdx s) + a18 (xIdx s) + a21 (xIdx s) + b15 (yIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 31 => m1 s + m6 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => a4 (xIdx s) + a10 (xIdx s) + a28 (xIdx s) + b4 (yIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 33 => m8 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a32 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b32 (yIdx s)
  | 37 => m10 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a35 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b35 (yIdx s)
  | 43 => m12 s + a16 (xIdx s) + a26 (xIdx s) + b16 (yIdx s) + b26 (yIdx s)
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 4 && s.val != 36 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 45 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((-10 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -2897 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 13 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 200 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 32 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 28 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 6581 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 4 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -45 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 88 * ((6 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -3188 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, 2, fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 5 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -1130 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, 6, fun _ => 0), (26, a7, 0, fun s => 2 * s ^ 2), (2, a8, (-4), fun _ => 0), (14, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 10 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 4 * s ^ 2), (3, a14, (-2), fun _ => 0), (27, a15, 0, fun _ => 0), (43, a16, 0, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 4371 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, 0, fun _ => 0), (27, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, a21, 4, fun s => 24 * s ^ 2), (6, a22, (-4), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun s => 10 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 14 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a25, 0, fun _ => 0), (43, a26, 0, fun s => 16 * s ^ 2), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 40 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 3 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 4, fun _ => 0), (24, a31, 0, fun _ => 0), (34, a32, 0, fun s => 16 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a33, 0, fun _ => 0), (25, a34, 0, fun _ => 0), (38, a35, 0, fun s => 48 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, 8, fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -3281 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, 6, fun _ => 0), (26, b7, 0, fun s => 11 * s ^ 2), (2, b8, 2, fun _ => 0), (14, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 4 * s ^ 2), (3, b14, 8, fun _ => 0), (27, b15, 0, fun _ => 0), (43, b16, 0, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 6, fun _ => 0), (27, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3237 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, b21, 0, fun s => 24 * s ^ 2), (6, b22, 6, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 5 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 3 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 0, fun _ => 0), (43, b26, 0, fun s => 12 * s ^ 2), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 40 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 2396 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun _ => 0), (4, b30, (-4), fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 16 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 48 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 194 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 527105 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 381878 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq7 : q 7 = 4) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq45 : q 45 = 45) (hq47 : q 47 = 0) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 908983 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ -2897 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_4, Xf_48, Xf_7, Xf_0, Yf_4, Yf_48, Yf_7, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 13 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 200 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_15 : m4 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 28 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 6581 := by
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
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 4 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -45 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : m13 (q 22) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -3188 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_45, Yf_45]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (5 * Sx q 3 ^ 2) ≤ -1130 := by
    convert chainVal_zero_le_dpList xq sx0 (-1130) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) - (2 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList xq sx1 10 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3) + a15 (xq 27) + a16 (xq 43)) - (4 * Sx q 16 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 4371 := by
    convert chainVal_zero_le_dpList xq sx2 4371 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq35, hq39, hq47, Xf_4, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a21 (xq 27) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (24 * Sx q 14 ^ 2 + 10 * Sx q 7 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList xq sx4 14 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq13, hq20, hq41, Xf_20, Xf_13, Xf_42]; ring
  have hcx_5 : (a25 (xq 21) + a26 (xq 43) + a27 (xq 10) + a28 (xq 32)) - (16 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx5 3 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 24) + a32 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ -3281 := by
    convert chainVal_zero_le_dpList yq sy0 (-3281) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) - (11 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3) + b15 (yq 27) + b16 (yq 43)) - (4 * Sy q 16 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq35, hq39, hq47, Yf_4, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 3237 := by
    convert chainVal_zero_le_dpList yq sy3 3237 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 27) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (24 * Sy q 14 ^ 2 + 5 * Sy q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy4 3 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq13, hq20, hq41, Yf_20, Yf_13, Yf_42]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 43) + b27 (yq 10) + b28 (yq 32)) - (12 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ 2396 := by
    convert chainVal_zero_le_dpList yq sy5 2396 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 194 := by
    convert chainVal_zero_le_dpList yq sy7 194 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 14)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3) + a15 (xq 27) + a16 (xq 43)) + (a17 (xq 6) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 27) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 21) + a26 (xq 43) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 24) + a32 (xq 34)) + (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3) + b15 (yq 27) + b16 (yq 43)) + (b17 (yq 6) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 27) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 43) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a8 (xq 2) + b0 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + 0 + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a6 (xq 8) + b1 (yq 8) + b6 (yq 8)) + 0 + (a27 (xq 10) + b27 (yq 10)) + 0 + (a33 (xq 12) + b33 (yq 12)) + 0 + (m4 (q 14) + a2 (xq 14) + a9 (xq 14) + a29 (xq 14) + b2 (yq 14) + b9 (yq 14) + b29 (yq 14)) + (m0 (q 15) + m5 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a25 (xq 21) + b25 (yq 21)) + (m13 (q 22)) + 0 + (a31 (xq 24) + b31 (yq 24)) + (a34 (xq 25) + b34 (yq 25)) + (m3 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + (a15 (xq 27) + a18 (xq 27) + a21 (xq 27) + b15 (yq 27) + b18 (yq 27) + b21 (yq 27)) + 0 + 0 + 0 + (m1 (q 31) + m6 (q 31) + a13 (xq 31) + b13 (yq 31)) + (a4 (xq 32) + a10 (xq 32) + a28 (xq 32) + b4 (yq 32) + b10 (yq 32) + b28 (yq 32)) + (m8 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a32 (xq 34) + b19 (yq 34) + b23 (yq 34) + b32 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a35 (xq 38) + b5 (yq 38) + b11 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + (m12 (q 43) + a16 (xq 43) + a26 (xq 43) + b16 (yq 43) + b26 (yq 43)) + 0 + 0 + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 13 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 28 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 4 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 5 * Sx q 3 ^ 2 + 2 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2 + 4 * Sx q 16 ^ 2 + 8 * Sx q 4 ^ 2 + 24 * Sx q 14 ^ 2 + 10 * Sx q 7 ^ 2 + 16 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 11 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 4 * Sy q 16 ^ 2 + 8 * Sy q 4 ^ 2 + 24 * Sy q 14 ^ 2 + 5 * Sy q 7 ^ 2 + 12 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 448 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-18742) (-15670) 1 1 (-15362) 61952 1) (f7 77440 1 64000 (-19330) 133952 (-15544) 85120) (f7 1 1 (-15567) 135616 (-13263) 137280 122304) (f7 6854 (-11676) 231552 (-14031) (-6095) 0 0) (f7 (-18742) 163904 (-18742) 1 8384 (-7785) (-6891)) (f7 233856 (-18742) (-7529) 1 157248 (-18742) 236160) (f7 (-18742) 1 142272 (-1999) (-18742) 259200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 106855 77837 69520 0 0 0) (f7 0 61903 41487 36134 41436 0 0) (f7 77443 41487 25014 21878 25014 41385 0) (f7 69187 35663 21878 18742 21878 35638 69161) (f7 76879 41487 25014 21878 25014 41385 78313) (f7 0 0 41436 35561 41385 61161 0) (f7 0 0 77072 68409 76828 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 8255 6975 6207 0 0 0) (f7 0 5951 4671 3903 (-2010) 0 0) (f7 5951 4159 2879 2111 (-19354) (-7398) 0) (f7 4671 2879 1599 831 (-26394) (-11827) 512) (f7 2879 2111 831 63 (-193) (-8934) 0) (f7 0 0 (-10317) (-193) (-10317) (-1766) 0) (f7 0 0 (-193) (-323) 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 23766 22486 21718 0 0 0) (f7 0 21462 20182 19414 4529 0 0) (f7 21462 19670 18390 (-9449) (-3843) 8113 0) (f7 20182 4017 17110 (-16233) (-10627) 3940 16279) (f7 18390 6577 16342 (-10985) (-5379) 6577 15511) (f7 0 0 5450 2532 5450 14001 0) (f7 0 0 15318 15574 15511 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 113 226 113 0 0 0) (f7 0 678 (-113) 0 339 0 0) (f7 226 (-113) (-226) (-113) (-4903) 791 0) (f7 339 0 (-113) 0 (-8949) 904 1695) (f7 452 339 226 (-8976) (-4903) 143 (-275)) (f7 0 0 791 (-1324) 1243 1808 0) (f7 0 0 1356 1695 2034 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 (-8831) 226 113 0 0 0) (f7 0 678 (-113) (-1943) 339 0 0) (f7 226 (-113) (-4846) (-113) 226 791 0) (f7 339 0 (-113) 0 (-8573) 904 1695) (f7 452 339 226 339 678 143 (-275)) (f7 0 0 791 904 1243 1808 0) (f7 0 0 1356 1469 435 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 6656 9216 12800 0 0 0) (f7 0 4096 6656 10240 14848 0 0) (f7 1024 2560 5120 8704 13312 18944 0) (f7 512 2048 4608 8192 12800 18432 25088) (f7 1024 2560 5120 8704 13312 18944 25600) (f7 0 0 6656 10240 14848 20480 0) (f7 0 0 9216 12800 17408 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-6682) 0 0 0 0) (f7 0 (-11558) (-22182) 0 0 0 0) (f7 (-2739) (-14630) (-27942) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-9187) (-7267) 0 0 0 0) (f7 0 (-8972) 0 0 0 0 0) (f7 0 (-11558) (-22182) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-21670) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-23895) 1024 (-7297) 0 0 0) (f7 0 (-1024) 0 896 51 0 0) (f7 (-10035) 0 1024 1920 1075 102 0) (f7 0 640 1664 3123 0 998 102) (f7 1024 0 922 0 1126 102 (-10906)) (f7 0 0 51 1075 102 (-4122) 0) (f7 0 0 1075 (-6186) (-922) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 1946 922 (-51) 0 0 0) (f7 0 922 (-102) (-1075) (-51) 0 0) (f7 922 (-102) (-3789) (-2099) (-3789) 0 0) (f7 (-922) (-998) (-7373) (-10957) (-7373) (-640) 0) (f7 (-1894) (-102) (-1075) (-7373) (-1075) 0 (-3328)) (f7 0 0 (-51) (-896) 0 1024 0) (f7 0 0 (-2087) (-144) (-1024) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-1024) (-2176) (-2262) 0 0 0) (f7 0 (-5120) (-1024) (-1110) (-973) 0 0) (f7 0 (-1024) 128 (-3174) (-870) (-922) 0) (f7 (-6963) (-640) (-3174) 2432 (-3174) 26 (-1126)) (f7 (-9216) (-1024) 128 1280 230 (-922) 26) (f7 0 0 (-973) 179 (-922) (-4378) 0) (f7 0 0 (-9409) (-6186) (-9165) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 3226 2074 973 0 0 0) (f7 0 2074 922 (-179) 973 0 0) (f7 (-26) 922 (-3533) (-1280) (-128) 1024 0) (f7 1126 (-26) (-7373) (-11213) (-7373) 640 1152) (f7 2074 922 (-3533) (-7373) (-128) 1024 0) (f7 0 0 973 1110 1024 2176 0) (f7 0 0 2125 2262 2176 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-50) 0 0 0 0) (f7 0 50 0 50 100 0 0) (f7 350 200 150 (-20521) 50 100 0) (f7 399 350 (-21252) 150 100 (-50) (-100)) (f7 449 300 (-15853) 100 50 (-100) (-150)) (f7 0 0 200 150 100 (-50) 0) (f7 0 0 250 200 250 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-50) 0 0 0 0) (f7 0 50 0 50 0 0 0) (f7 350 200 150 100 (-50) (-200) 0) (f7 200 150 100 (-40990) (-34441) (-150) (-200)) (f7 150 100 150 100 (-50) (-100) (-150)) (f7 0 0 100 150 100 (-50) 0) (f7 0 0 150 200 250 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-1408) 0 0 0 0) (f7 0 (-2611) 0 (-650) 0 0 0) (f7 (-179) (-51) 1408 (-4250) (-1434) 51 0) (f7 (-3942) (-179) 0 0 3507 (-154) (-1562)) (f7 (-5683) (-51) 1997 (-4250) (-1434) 51 (-794)) (f7 0 0 589 (-77) 51 (-1357) 0) (f7 0 0 (-77) (-1485) (-1357) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 1408 0 128 0 0 0) (f7 0 0 (-1408) (-4182) (-1946) 0 0) (f7 (-563) (-2048) (-8038) (-12390) (-3354) (-1946) 0) (f7 205 (-3712) (-4864) (-16742) (-12390) (-1178) 230) (f7 0 (-2048) (-8038) (-12390) (-2765) (-1357) (-1178)) (f7 0 0 (-1997) (-707) (-1357) 51 0) (f7 0 0 51 (-1357) 51 0 0)
private def a0 : Fin 7 → ℤ := f7 (-14543) (-14543) (-14543) (-14543) (-14543) (-14543) (-21298)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-425)
private def a2 : Fin 7 → ℤ := f7 11517 11517 11517 11517 11517 11517 11517
private def a3 : Fin 7 → ℤ := f7 (-11517) (-11517) (-11599) (-11517) (-11517) (-11517) (-11517)
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-7562)
private def b1 : Fin 7 → ℤ := f7 (-5768) (-5768) (-5768) (-5768) (-5768) (-5768) (-5768)
private def b2 : Fin 7 → ℤ := f7 0 0 0 (-3565) 0 0 0
private def b3 : Fin 7 → ℤ := f7 5768 5768 5768 5768 5393 5768 5768
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 73 (-5) (-27) 50 (-27) (-50) 27
private def a7 : Fin 7 → ℤ := f7 78 0 (-23) 55 (-23) (-46) 32
private def a8 : Fin 7 → ℤ := f7 (-384) (-256) (-128) (-256) (-128) (-205) (-379)
private def a9 : Fin 7 → ℤ := f7 256 (-128) 512 0 512 384 307
private def a10 : Fin 7 → ℤ := f7 (-819) (-742) (-819) (-691) (-819) (-691) (-563)
private def a11 : Fin 7 → ℤ := f7 0 128 51 179 51 179 307
private def b6 : Fin 7 → ℤ := f7 128 23 (-82) (-3) (-108) (-212) (-1202)
private def b7 : Fin 7 → ℤ := f7 105 0 (-105) (-26) (-131) (-236) (-1226)
private def b8 : Fin 7 → ℤ := f7 51 (-51) 26 (-77) 26 (-102) (-144)
private def b9 : Fin 7 → ℤ := f7 0 (-4429) (-256) (-358) (-282) (-397) (-17942)
private def b10 : Fin 7 → ℤ := f7 (-61) (-128) (-230) (-128) (-342) (-154) (-282)
private def b11 : Fin 7 → ℤ := f7 68 154 26 128 0 102 0
private def a12 : Fin 7 → ℤ := f7 870 (-7462) (-1536) (-640) 0 896 1536
private def a13 : Fin 7 → ℤ := f7 (-154) 486 (-2560) (-1920) (-1024) (-384) 512
private def a14 : Fin 7 → ℤ := f7 (-1434) (-1562) (-1536) (-1664) (-1536) (-1510) (-1894)
private def a15 : Fin 7 → ℤ := f7 (-13701) (-14085) (-14469) (-18283) (-15493) (-17413) (-21227)
private def a16 : Fin 7 → ℤ := f7 14955 10216 14187 13803 13675 13701 13829
private def b12 : Fin 7 → ℤ := f7 13041 13847 14385 13898 14436 13949 14487
private def b13 : Fin 7 → ℤ := f7 (-1446) (-640) (-102) (-589) (-51) (-538) 0
private def b14 : Fin 7 → ℤ := f7 (-10985) (-8911) (-8886) (-8860) (-8835) (-8809) (-8783)
private def b15 : Fin 7 → ℤ := f7 (-410) (-26) 0 26 51 77 102
private def b16 : Fin 7 → ℤ := f7 8886 8911 8937 8963 8988 9116 9500
private def a17 : Fin 7 → ℤ := f7 (-12419) (-12470) (-12419) (-12419) (-12419) (-12419) (-12419)
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 205 205 205 205 0 205 205
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 34382 33564 33804 34956 36876 39564 43020
private def a22 : Fin 7 → ℤ := f7 (-4839) 0 0 0 0 0 (-3728)
private def a23 : Fin 7 → ℤ := f7 578 145 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 (-4839) 0 0 0 0 0 (-434)
private def b21 : Fin 7 → ℤ := f7 4778 2909 1757 0 1808 3011 4982
private def b22 : Fin 7 → ℤ := f7 0 51 102 154 154 154 (-4326)
private def b23 : Fin 7 → ℤ := f7 12111 12111 12111 12163 12214 12265 12316
private def b24 : Fin 7 → ℤ := f7 (-12521) (-12367) (-12316) (-12265) (-12265) (-12265) (-12419)
private def a25 : Fin 7 → ℤ := f7 235 0 302 788 765 1066 1376
private def a26 : Fin 7 → ℤ := f7 (-1163) (-1186) (-885) (-575) (-598) (-331) 190
private def a27 : Fin 7 → ℤ := f7 0 640 1280 1408 1280 1213 (-3155)
private def a28 : Fin 7 → ℤ := f7 (-1280) (-1637) (-1705) (-1833) (-1705) (-1065) (-425)
private def b25 : Fin 7 → ℤ := f7 173 (-93) 245 0 (-187) (-935) (-95)
private def b26 : Fin 7 → ℤ := f7 735 489 302 57 395 129 467
private def b27 : Fin 7 → ℤ := f7 0 5043 5683 5341 5734 5146 4598
private def b28 : Fin 7 → ℤ := f7 (-5238) (-5827) (-6374) (-5981) (-6442) (-5683) (-5043)
private def a29 : Fin 7 → ℤ := f7 (-819) (-563) (-256) 0 307 (-14208) 819
private def a30 : Fin 7 → ℤ := f7 768 1075 1331 1638 1894 2202 2458
private def a31 : Fin 7 → ℤ := f7 (-563) (-256) 0 307 563 870 1126
private def a32 : Fin 7 → ℤ := f7 (-2253) (-1997) (-1690) (-1434) (-1126) (-870) (-563)
private def b29 : Fin 7 → ℤ := f7 0 (-205) (-410) (-3475) (-8525) (-6746) (-6608)
private def b30 : Fin 7 → ℤ := f7 (-6502) 86 0 (-86) 51 (-154) (-3219)
private def b31 : Fin 7 → ℤ := f7 (-6502) 86 0 (-86) 51 (-154) (-6477)
private def b32 : Fin 7 → ℤ := f7 307 (-247) (-102) 35 (-221) (-256) 0
private def a33 : Fin 7 → ℤ := f7 1334 1257 1411 1634 1498 1957 1821
private def a34 : Fin 7 → ℤ := f7 (-223) 0 (-452) (-170) 241 700 564
private def a35 : Fin 7 → ℤ := f7 (-2198) (-2333) (-2110) (-1957) (-2034) (-1634) (-1411)
private def b33 : Fin 7 → ℤ := f7 9 8 0 (-86) 51 50 43
private def b34 : Fin 7 → ℤ := f7 (-138) 0 (-86) (-94) (-95) 43 (-44)
private def b35 : Fin 7 → ℤ := f7 (-85) 52 (-34) (-42) (-43) 95 9
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a6 (xIdx s) + b1 (yIdx s) + b6 (yIdx s)
  | 10 => a27 (xIdx s) + b27 (yIdx s)
  | 12 => a33 (xIdx s) + b33 (yIdx s)
  | 14 => m4 s + a2 (xIdx s) + a9 (xIdx s) + a29 (xIdx s) + b2 (yIdx s) + b9 (yIdx s) + b29 (yIdx s)
  | 15 => m0 s + m5 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 21 => m11 s + a25 (xIdx s) + b25 (yIdx s)
  | 22 => m13 s
  | 24 => a31 (xIdx s) + b31 (yIdx s)
  | 25 => a34 (xIdx s) + b34 (yIdx s)
  | 26 => m3 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 27 => a15 (xIdx s) + a18 (xIdx s) + a21 (xIdx s) + b15 (yIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 31 => m1 s + m6 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => a4 (xIdx s) + a10 (xIdx s) + a28 (xIdx s) + b4 (yIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 33 => m8 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a32 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b32 (yIdx s)
  | 37 => m10 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a35 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b35 (yIdx s)
  | 43 => m12 s + a16 (xIdx s) + a26 (xIdx s) + b16 (yIdx s) + b26 (yIdx s)
  | 45 => m14 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 4 && s.val != 36 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28)) && (!(i.val == 45 && s.val == 40)) && (!(i.val == 45 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((-10 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 15062 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 28 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 472 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 128 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 12 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 216 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -1357 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, 2, fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -14543 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, 6, fun _ => 0), (26, a7, 0, fun s => 12 * s ^ 2), (2, a8, (-4), fun _ => 0), (14, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 9 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 128 * s ^ 2), (3, a14, (-2), fun _ => 0), (27, a15, 0, fun _ => 0), (43, a16, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -1536 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, 0, fun _ => 0), (27, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -12419 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, a21, 4, fun s => 96 * s ^ 2), (6, a22, (-4), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun s => 36 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 34000 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a25, 0, fun _ => 0), (43, a26, 0, fun s => 30 * s ^ 2), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 26 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, 0, fun _ => 0), (4, a30, 4, fun _ => 0), (24, a31, 0, fun _ => 0), (34, a32, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a33, 0, fun _ => 0), (25, a34, 0, fun _ => 0), (38, a35, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, 8, fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, 6, fun _ => 0), (26, b7, 0, fun s => 5 * s ^ 2), (2, b8, 2, fun _ => 0), (14, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 27 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 128 * s ^ 2), (3, b14, 8, fun _ => 0), (27, b15, 0, fun _ => 0), (43, b16, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 13925 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 6, fun _ => 0), (27, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 205 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, b21, 0, fun s => 96 * s ^ 2), (6, b22, 6, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 12 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1377 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 0, fun _ => 0), (43, b26, 0, fun s => 75 * s ^ 2), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 8 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun _ => 0), (4, b30, (-4), fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 9 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1975167 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1651362 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq7 : q 7 = 4) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) (hne_45_40 : q 45 ≠ 40) (hne_45_45 : q 45 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 45 && (q i).val == 40)) = true := by
      by_cases hi : i = 45
      · subst hi; have : ((q 45).val == 40) = false := beq_false_of_ne (fun e => hne_45_40 (Fin.ext e)); simp [this]
      · have : (i.val == 45) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 45 && (q i).val == 45)) = true := by
      by_cases hi : i = 45
      · subst hi; have : ((q 45).val == 45) = false := beq_false_of_ne (fun e => hne_45_45 (Fin.ext e)); simp [this]
      · have : (i.val == 45) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3626529 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 15062 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_4, Xf_48, Xf_7, Xf_0, Yf_4, Yf_48, Yf_7, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 28 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 472 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_15 : m4 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 12 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 216 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -1357 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (0) ≤ -14543 := by
    convert chainVal_zero_le_dpList xq sx0 (-14543) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) - (12 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ 9 := by
    convert chainVal_zero_le_dpList xq sx1 9 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3) + a15 (xq 27) + a16 (xq 43)) - (128 * Sx q 16 ^ 2 + 32 * Sx q 4 ^ 2) ≤ -1536 := by
    convert chainVal_zero_le_dpList xq sx2 (-1536) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq35, hq39, hq47, Xf_4, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ -12419 := by
    convert chainVal_zero_le_dpList xq sx3 (-12419) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a21 (xq 27) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (96 * Sx q 14 ^ 2 + 36 * Sx q 7 ^ 2) ≤ 34000 := by
    convert chainVal_zero_le_dpList xq sx4 34000 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq13, hq20, hq41, Xf_20, Xf_13, Xf_42]; ring
  have hcx_5 : (a25 (xq 21) + a26 (xq 43) + a27 (xq 10) + a28 (xq 32)) - (30 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 26 := by
    convert chainVal_zero_le_dpList xq sx5 26 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 24) + a32 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) - (5 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 27 := by
    convert chainVal_zero_le_dpList yq sy1 27 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3) + b15 (yq 27) + b16 (yq 43)) - (128 * Sy q 16 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 13925 := by
    convert chainVal_zero_le_dpList yq sy2 13925 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq35, hq39, hq47, Yf_4, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 205 := by
    convert chainVal_zero_le_dpList yq sy3 205 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 27) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (96 * Sy q 14 ^ 2 + 12 * Sy q 7 ^ 2) ≤ 1377 := by
    convert chainVal_zero_le_dpList yq sy4 1377 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq13, hq20, hq41, Yf_20, Yf_13, Yf_42]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 43) + b27 (yq 10) + b28 (yq 32)) - (75 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy5 8 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 9 := by
    convert chainVal_zero_le_dpList yq sy7 9 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 14)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3) + a15 (xq 27) + a16 (xq 43)) + (a17 (xq 6) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 27) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 21) + a26 (xq 43) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 24) + a32 (xq 34)) + (a33 (xq 12) + a34 (xq 25) + a35 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3) + b15 (yq 27) + b16 (yq 43)) + (b17 (yq 6) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 27) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 43) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a8 (xq 2) + b0 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + 0 + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a6 (xq 8) + b1 (yq 8) + b6 (yq 8)) + 0 + (a27 (xq 10) + b27 (yq 10)) + 0 + (a33 (xq 12) + b33 (yq 12)) + 0 + (m4 (q 14) + a2 (xq 14) + a9 (xq 14) + a29 (xq 14) + b2 (yq 14) + b9 (yq 14) + b29 (yq 14)) + (m0 (q 15) + m5 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a25 (xq 21) + b25 (yq 21)) + (m13 (q 22)) + 0 + (a31 (xq 24) + b31 (yq 24)) + (a34 (xq 25) + b34 (yq 25)) + (m3 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + (a15 (xq 27) + a18 (xq 27) + a21 (xq 27) + b15 (yq 27) + b18 (yq 27) + b21 (yq 27)) + 0 + 0 + 0 + (m1 (q 31) + m6 (q 31) + a13 (xq 31) + b13 (yq 31)) + (a4 (xq 32) + a10 (xq 32) + a28 (xq 32) + b4 (yq 32) + b10 (yq 32) + b28 (yq 32)) + (m8 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a32 (xq 34) + b19 (yq 34) + b23 (yq 34) + b32 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a35 (xq 38) + b5 (yq 38) + b11 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + (m12 (q 43) + a16 (xq 43) + a26 (xq 43) + b16 (yq 43) + b26 (yq 43)) + 0 + (m14 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 28 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 12 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 12 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 128 * Sx q 16 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 14 ^ 2 + 36 * Sx q 7 ^ 2 + 30 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 5 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 128 * Sy q 16 ^ 2 + 32 * Sy q 4 ^ 2 + 96 * Sy q 14 ^ 2 + 12 * Sy q 7 ^ 2 + 75 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1792 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-12288) (-9216) 0 0 (-7497) 61952 (-5778)) (f7 0 1 64000 (-6260) 133952 (-7479) 85120) (f7 0 0 (-9910) 135616 (-7698) 137280 122304) (f7 14916 (-6875) 231552 20115 695 1949 1) (f7 (-12288) 163904 (-12288) 21144 8550 (-274) 12088) (f7 233856 (-12288) 74 10746 157248 (-12288) 236160) (f7 (-12288) 61305 142272 5632 (-12288) 259200 (-5558))
private def V : Fin 49 → ℤ := f49 (f7 0 95923 69870 62766 70107 0 0) (f7 0 54857 34862 29275 34971 0 0) (f7 69998 34807 18560 15424 18560 34898 0) (f7 62065 28983 15424 12288 15424 29184 62272) (f7 69577 34807 18560 15424 18560 34898 70656) (f7 0 0 34734 28910 34843 54693 0) (f7 0 0 69705 61760 70382 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-5166) (-165) (-331) (-165) 0 0) (f7 0 496 (-661) (-496) (-433) 0 0) (f7 (-165) (-661) (-827) (-661) (-5363) 661 0) (f7 0 (-2192) (-661) (-13819) (-9448) (-845) 1984) (f7 165 0 (-165) 0 496 1118 2480) (f7 0 0 661 827 1323 2149 0) (f7 0 0 1488 1653 2149 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-165) 0 (-165) 0 0 0) (f7 0 661 (-496) (-331) 165 0 0) (f7 0 (-496) (-5443) (-496) 0 827 0) (f7 165 (-331) (-496) (-331) (-9282) 992 2149) (f7 331 165 0 165 661 194 2645) (f7 0 0 827 992 (-199) 2315 0) (f7 0 0 1653 1453 2645 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 6656 9216 12800 17408 0 0) (f7 0 4096 6656 10240 14848 0 0) (f7 1024 2560 5120 8704 13312 18944 0) (f7 512 2048 4608 8192 12800 18432 25088) (f7 1024 2560 5120 8704 13312 18944 25600) (f7 0 0 6656 10240 14848 20480 0) (f7 0 0 9216 12800 17408 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 3053 6894 4905 3712 0 0) (f7 0 6894 (-10107) (-13047) 1723 0 0) (f7 6363 4375 2917 1723 530 133 0) (f7 4375 (-13559) 1193 530 133 (-12754) 133) (f7 3182 1193 0 (-398) (-265) 133 530) (f7 0 0 (-398) (-795) (-398) 530 0) (f7 0 0 0 (-398) 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 8617 6363 1321 3182 0 0) (f7 0 5833 3845 (-13577) 1193 0 0) (f7 2706 (-10656) 1856 663 (-21998) (-398) 0) (f7 1382 (-14089) 663 (-530) (-928) (-795) (-398)) (f7 2651 663 (-23150) (-928) (-22473) (-928) 0) (f7 0 0 (-9842) (-12544) (-9275) (-530) 0) (f7 0 0 (-530) (-928) (-530) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 1024 0 0 (-8357) 0 0) (f7 0 (-3474) 969 1371 859 0 0) (f7 0 1024 1993 (-329) 1719 933 0) (f7 1006 2030 969 (-2377) (-329) 1719 (-5705)) (f7 (-7826) 1024 1719 969 1719 933 (-8905)) (f7 0 0 1097 2011 987 (-3310) 0) (f7 0 0 73 1097 (-8631) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-8289) (-2395) (-2011) (-73) 0 0) (f7 0 37 (-987) (-2011) (-1097) 0 0) (f7 (-2523) (-933) (-4846) (-8430) (-4846) (-1024) 0) (f7 (-695) (-1719) (-695) 55 (-8430) (-2030) (-1006)) (f7 91 (-933) (-4846) (-8430) (-1993) (-1024) 0) (f7 0 0 (-859) (-1371) (-969) 0 0) (f7 0 0 (-2231) (-347) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 37 (-1115) (-951) (-1225) 0 0) (f7 0 (-1061) 37 201 (-73) 0 0) (f7 (-7899) 91 18 (-646) 506 0 0) (f7 (-5406) 475 (-646) 506 (-646) 506 (-646)) (f7 (-7479) 91 18 (-646) 506 0 (-8558)) (f7 0 0 165 1207 55 (-1097) 0) (f7 0 0 421 55 (-8283) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 2249 1097 (-55) (-421) 0 0) (f7 0 1097 (-55) (-1207) (-165) 0 0) (f7 1152 0 (-4681) (-8521) (-18) (-91) 0) (f7 646 (-506) 646 1798 (-8521) (-475) 677) (f7 110 0 (-4681) 646 (-4681) (-91) (-969)) (f7 0 0 73 (-201) (-37) 1061 0) (f7 0 0 1225 951 1115 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 110 129 28 (-6) 0 0) (f7 0 (-947) 28 34 0 0 0) (f7 (-59) (-6961) (-16747) (-21523) (-16645) (-6846) 0) (f7 (-25) 8 (-67) (-101) (-21688) (-303) (-337)) (f7 76 (-7113) (-101) (-21676) (-236) (-337) (-371)) (f7 0 0 (-110) (-101) (-202) (-303) 0) (f7 0 0 (-144) (-110) (-169) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-34) (-92) (-126) (-92) 0 0) (f7 0 0 (-101) (-18357) (-143) 0 0) (f7 135 34 (-29056) (-101) (-28514) (-278) 0) (f7 34 (-16809) (-101) (-40112) (-211) (-16713) (-278)) (f7 (-67) (-169) (-202) (-236) (-230) (-211) (-177)) (f7 0 0 (-236) (-298) (-331) (-312) 0) (f7 0 0 (-230) (-331) (-365) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 1774 (-3474) 0 0 0 0) (f7 0 421 1774 1408 1664 0 0) (f7 421 1829 219 (-2597) 4334 1737 0) (f7 (-1621) 1701 2926 3401 (-2597) 1713 305) (f7 (-3182) 1829 3237 1993 585 1993 585) (f7 0 0 1902 2414 1993 585 0) (f7 0 0 (-3310) 1006 (-3986) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-4211) (-622) (-1006) (-494) 0 0) (f7 0 (-585) (-3054) (-2414) (-1902) 0 0) (f7 (-585) (-1993) (-585) (-1993) (-9216) (-1829) 0) (f7 (-305) (-4663) (-13568) (-1518) (-13568) (-1701) (-293)) (f7 (-329) (-2926) (-9216) (-2926) (-9216) (-1829) (-421)) (f7 0 0 (-2926) (-4590) (-1774) (-421) 0) (f7 0 0 (-256) 0 (-366) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-15906) (-15988) (-15759) (-15842) (-15759) (-15695) (-15778)
private def a1 : Fin 7 → ℤ := f7 1182 1099 1163 1246 1163 1227 1163
private def a2 : Fin 7 → ℤ := f7 (-64) (-146) 82 0 64 (-15159) 64
private def a3 : Fin 7 → ℤ := f7 (-64) (-146) (-216) 0 (-82) (-18) (-82)
private def a4 : Fin 7 → ℤ := f7 (-210) (-293) (-229) (-146) (-229) (-165) (-82)
private def a5 : Fin 7 → ℤ := f7 18 (-64) 0 82 0 64 146
private def b0 : Fin 7 → ℤ := f7 (-29) (-29) (-157) (-157) (-157) (-285) (-285)
private def b1 : Fin 7 → ℤ := f7 413 285 244 285 0 (-933) 157
private def b2 : Fin 7 → ℤ := f7 0 (-3223) (-128) (-128) (-256) (-256) (-256)
private def b3 : Fin 7 → ℤ := f7 (-384) (-512) (-512) (-512) (-640) (-640) (-704)
private def b4 : Fin 7 → ℤ := f7 256 128 128 128 0 0 0
private def b5 : Fin 7 → ℤ := f7 134 256 256 256 128 128 128
private def a6 : Fin 7 → ℤ := f7 34 0 (-34) 0 (-491) (-69) (-560)
private def a7 : Fin 7 → ℤ := f7 34 0 (-34) 0 (-491) (-69) (-560)
private def a8 : Fin 7 → ℤ := f7 0 7726 7771 7726 7771 7726 7680
private def a9 : Fin 7 → ℤ := f7 (-7726) (-7771) (-7726) (-8478) (-7817) (-7863) (-7909)
private def a10 : Fin 7 → ℤ := f7 0 (-46) (-91) (-137) (-91) (-137) (-91)
private def a11 : Fin 7 → ℤ := f7 91 46 0 46 0 46 0
private def b6 : Fin 7 → ℤ := f7 213 94 (-24) 0 (-118) (-236) (-354)
private def b7 : Fin 7 → ℤ := f7 142 24 (-94) (-71) (-346) (-307) (-425)
private def b8 : Fin 7 → ℤ := f7 (-47) (-47) (-47) (-47) (-47) (-47) (-47)
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 20658 20215 20713 20690 21189 19017 21664
private def a13 : Fin 7 → ℤ := f7 (-1321) 667 1166 1143 1641 0 2117
private def a14 : Fin 7 → ℤ := f7 7351 6839 6546 7296 7387 7771 8357
private def a15 : Fin 7 → ℤ := f7 (-3749) (-3931) (-4187) (-4571) (-4187) (-3803) (-4187)
private def a16 : Fin 7 → ℤ := f7 0 (-695) (-1390) (-2085) (-2779) (-3474) (-4169)
private def a17 : Fin 7 → ℤ := f7 (-2341) (-2725) (-2907) (-4369) (-3291) (-3163) (-2779)
private def b12 : Fin 7 → ℤ := f7 1760 1006 1431 677 754 0 425
private def b13 : Fin 7 → ℤ := f7 (-2213) (-59) 366 (-389) (-311) (-1065) (-640)
private def b14 : Fin 7 → ℤ := f7 896 256 219 (-421) (-457) (-512) 128
private def b15 : Fin 7 → ℤ := f7 (-1621) 421 110 (-18) 0 329 18
private def b16 : Fin 7 → ℤ := f7 28416 28635 28325 28197 28325 19187 28233
private def b17 : Fin 7 → ℤ := f7 (-29184) (-29056) (-28837) (-29147) (-29275) (-29147) (-28928)
private def a18 : Fin 7 → ℤ := f7 544 (-73) 110 110 110 55 (-1083)
private def a19 : Fin 7 → ℤ := f7 1518 379 0 (-55) (-110) (-110) (-110)
private def a20 : Fin 7 → ℤ := f7 0 (-1138) (-1518) (-1573) (-1627) (-1627) (-1627)
private def a21 : Fin 7 → ℤ := f7 434 55 0 0 0 (-55) (-1193)
private def b18 : Fin 7 → ℤ := f7 (-146) (-18) 110 110 0 (-110) (-110)
private def b19 : Fin 7 → ℤ := f7 2500 2628 0 (-2432) (-238) 2409 2537
private def b20 : Fin 7 → ℤ := f7 110 0 (-110) (-110) (-110) 18 146
private def b21 : Fin 7 → ℤ := f7 (-1024) (-128) 0 0 (-110) (-219) (-603)
private def a22 : Fin 7 → ℤ := f7 384 (-6957) 384 1536 3456 6144 9600
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 572 1536 384 0 384 1536 3456
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 0 (-437) 90 (-242) 243 (-152) 438
private def a27 : Fin 7 → ℤ := f7 221 (-217) 373 (-22) 463 131 658
private def a28 : Fin 7 → ℤ := f7 0 640 1006 1134 1006 987 (-3366)
private def a29 : Fin 7 → ℤ := f7 (-1006) (-1646) (-2085) (-1792) (-1664) (-1298) (-658)
private def b26 : Fin 7 → ℤ := f7 309 (-292) 206 (-395) 103 (-498) 0
private def b27 : Fin 7 → ℤ := f7 761 161 658 58 555 (-45) 453
private def b28 : Fin 7 → ℤ := f7 (-5674) (-1072) (-761) (-853) (-871) (-1163) (-2027)
private def b29 : Fin 7 → ℤ := f7 1042 402 110 91 0 311 951
private def a30 : Fin 7 → ℤ := f7 26331 26587 26862 27118 27392 27648 27922
private def a31 : Fin 7 → ℤ := f7 (-530) (-256) 0 274 530 805 1061
private def a32 : Fin 7 → ℤ := f7 (-27666) (-27392) (-27136) (-26862) (-26606) (-26331) (-26075)
private def a33 : Fin 7 → ℤ := f7 (-805) (-549) (-274) (-18) 256 512 786
private def b30 : Fin 7 → ℤ := f7 0 (-585) (-768) (-1024) (-878) (-1134) (-1317)
private def b31 : Fin 7 → ℤ := f7 (-91) 0 91 238 (-18) (-201) (-786)
private def b32 : Fin 7 → ℤ := f7 (-567) (-475) (-384) (-238) (-494) (-677) (-933)
private def b33 : Fin 7 → ℤ := f7 878 (-233) 439 256 0 (-18) 238
private def a34 : Fin 7 → ℤ := f7 (-250) (-146) (-201) 0 (-55) 219 165
private def a35 : Fin 7 → ℤ := f7 (-201) 0 (-55) 49 91 366 311
private def a36 : Fin 7 → ℤ := f7 (-91) (-146) 55 0 104 219 421
private def b34 : Fin 7 → ℤ := f7 (-5626) 256 0 110 0 55 (-55)
private def b35 : Fin 7 → ℤ := f7 146 256 0 110 0 55 (-55)
private def b36 : Fin 7 → ℤ := f7 (-5681) (-5790) (-6010) (-5937) (-5882) (-5992) (-5882)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a31 (xIdx s) + b31 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a6 (xIdx s) + b1 (yIdx s) + b6 (yIdx s)
  | 10 => a28 (xIdx s) + b28 (yIdx s)
  | 12 => a34 (xIdx s) + b34 (yIdx s)
  | 14 => m2 s + a2 (xIdx s) + a9 (xIdx s) + a30 (xIdx s) + b2 (yIdx s) + b9 (yIdx s) + b30 (yIdx s)
  | 15 => m3 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m5 s
  | 18 => m7 s
  | 21 => m9 s + a26 (xIdx s) + b26 (yIdx s)
  | 22 => m11 s
  | 24 => a32 (xIdx s) + b32 (yIdx s)
  | 25 => a35 (xIdx s) + b35 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 27 => a16 (xIdx s) + a19 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 31 => m4 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => a4 (xIdx s) + a10 (xIdx s) + a29 (xIdx s) + b4 (yIdx s) + b10 (yIdx s) + b29 (yIdx s)
  | 33 => m6 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a33 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b33 (yIdx s)
  | 37 => m8 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a36 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b36 (yIdx s)
  | 43 => m10 s + a17 (xIdx s) + a27 (xIdx s) + b17 (yIdx s) + b27 (yIdx s)
  | 45 => m12 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 36 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 4)) && (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 41 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ -139 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 128 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 99 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -753 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 8 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -222 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, 2, fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 20 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -14575 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, 6, fun _ => 0), (26, a7, 0, fun s => 2 * s ^ 2), (2, a8, (-4), fun _ => 0), (14, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 11 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 19 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 28 * s ^ 2), (7, a14, 2, fun s => 64 * s ^ 2), (3, a15, 2, fun _ => 0), (27, a16, 0, fun _ => 0), (43, a17, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 23212 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 0, fun _ => 0), (27, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 94 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 14 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, a22, 4, fun s => 96 * s ^ 2), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, 0, fun _ => 0), (43, a27, 0, fun s => 50 * s ^ 2), (10, a28, 0, fun _ => 0), (32, a29, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 12 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a30, 0, fun _ => 0), (4, a31, 4, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 220 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, 8, fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, 6, fun _ => 0), (26, b7, 0, fun s => 5 * s ^ 2), (2, b8, 2, fun _ => 0), (14, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 128 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 28 * s ^ 2), (7, b14, 0, fun s => 64 * s ^ 2), (3, b15, 6, fun _ => 0), (27, b16, 0, fun _ => 0), (43, b17, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 21 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 6, fun _ => 0), (27, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 32 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 2629 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, b22, 0, fun s => 96 * s ^ 2), (6, b23, 6, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b26, 0, fun _ => 0), (43, b27, 0, fun s => 65 * s ^ 2), (10, b28, 0, fun _ => 0), (32, b29, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 14 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b30, 8, fun _ => 0), (4, b31, (-4), fun _ => 0), (24, b32, 0, fun _ => 0), (34, b33, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b34, 0, fun _ => 0), (25, b35, 0, fun _ => 0), (38, b36, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -5625 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2169071 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1488027 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_7_4 : q 7 ≠ 4) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 4)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 4) = false := beq_false_of_ne (fun e => hne_7_4 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 43 && (q i).val == 1)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 1) = false := beq_false_of_ne (fun e => hne_43_1 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 28)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 28) = false := beq_false_of_ne (fun e => hne_43_28 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3657098 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 41 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -139 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_15 : m2 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m3 (q 15) + m4 (q 31)) - 99 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -753 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m5 (q 16) + m6 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m7 (q 18) + m8 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m9 (q 21) + m10 (q 43)) - 8 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -222 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (20 * Sx q 3 ^ 2) ≤ -14575 := by
    convert chainVal_zero_le_dpList xq sx0 (-14575) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) - (2 * Sx q 9 ^ 2 + 11 * Sx q 3 ^ 2) ≤ 19 := by
    convert chainVal_zero_le_dpList xq sx1 19 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3) + a16 (xq 27) + a17 (xq 43)) - (28 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 23212 := by
    convert chainVal_zero_le_dpList xq sx2 23212 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) - (94 * Sx q 7 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList xq sx3 14 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq41, Xf_20, Xf_13, Xf_42]; ring
  have hcx_4 : (a22 (xq 27) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (96 * Sx q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq13, hq41, Xf_20, Xf_42]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 43) + a28 (xq 10) + a29 (xq 32)) - (50 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx5 12 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a30 (xq 14) + a31 (xq 4) + a32 (xq 24) + a33 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 220 := by
    convert chainVal_zero_le_dpList xq sx7 220 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (32 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) - (5 * Sy q 9 ^ 2) ≤ 128 := by
    convert chainVal_zero_le_dpList yq sy1 128 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_47]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3) + b16 (yq 27) + b17 (yq 43)) - (28 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 21 := by
    convert chainVal_zero_le_dpList yq sy2 21 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) - (32 * Sy q 7 ^ 2) ≤ 2629 := by
    convert chainVal_zero_le_dpList yq sy3 2629 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq41, Yf_20, Yf_13, Yf_42]; ring
  have hcy_4 : (b22 (yq 27) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (96 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq13, hq41, Yf_20, Yf_42]; ring
  have hcy_5 : (b26 (yq 21) + b27 (yq 43) + b28 (yq 10) + b29 (yq 32)) - (65 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList yq sy5 14 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b30 (yq 14) + b31 (yq 4) + b32 (yq 24) + b33 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -5625 := by
    convert chainVal_zero_le_dpList yq sy7 (-5625) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 14)) + (m3 (q 15) + m4 (q 31)) + (m5 (q 16) + m6 (q 33)) + (m7 (q 18) + m8 (q 37)) + (m9 (q 21) + m10 (q 43)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3) + a16 (xq 27) + a17 (xq 43)) + (a18 (xq 6) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 27) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 43) + a28 (xq 10) + a29 (xq 32)) + (a30 (xq 14) + a31 (xq 4) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3) + b16 (yq 27) + b17 (yq 43)) + (b18 (yq 6) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 27) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 21) + b27 (yq 43) + b28 (yq 10) + b29 (yq 32)) + (b30 (yq 14) + b31 (yq 4) + b32 (yq 24) + b33 (yq 34)) + (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a8 (xq 2) + b0 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a31 (xq 4) + b31 (yq 4)) + 0 + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a6 (xq 8) + b1 (yq 8) + b6 (yq 8)) + 0 + (a28 (xq 10) + b28 (yq 10)) + 0 + (a34 (xq 12) + b34 (yq 12)) + 0 + (m2 (q 14) + a2 (xq 14) + a9 (xq 14) + a30 (xq 14) + b2 (yq 14) + b9 (yq 14) + b30 (yq 14)) + (m3 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m5 (q 16)) + 0 + (m7 (q 18)) + 0 + 0 + (m9 (q 21) + a26 (xq 21) + b26 (yq 21)) + (m11 (q 22)) + 0 + (a32 (xq 24) + b32 (yq 24)) + (a35 (xq 25) + b35 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + (a16 (xq 27) + a19 (xq 27) + a22 (xq 27) + b16 (yq 27) + b19 (yq 27) + b22 (yq 27)) + 0 + 0 + 0 + (m4 (q 31) + a13 (xq 31) + b13 (yq 31)) + (a4 (xq 32) + a10 (xq 32) + a29 (xq 32) + b4 (yq 32) + b10 (yq 32) + b29 (yq 32)) + (m6 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a33 (xq 34) + b20 (yq 34) + b24 (yq 34) + b33 (yq 34)) + 0 + 0 + (m8 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a36 (xq 38) + b5 (yq 38) + b11 (yq 38) + b36 (yq 38)) + 0 + 0 + 0 + 0 + (m10 (q 43) + a17 (xq 43) + a27 (xq 43) + b17 (yq 43) + b27 (yq 43)) + 0 + (m12 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (41 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 99 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 8 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 20 * Sx q 3 ^ 2 + 2 * Sx q 9 ^ 2 + 11 * Sx q 3 ^ 2 + 28 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 94 * Sx q 7 ^ 2 + 96 * Sx q 14 ^ 2 + 50 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 3 ^ 2 + 5 * Sy q 9 ^ 2 + 28 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 32 * Sy q 7 ^ 2 + 96 * Sy q 14 ^ 2 + 65 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1792 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-29812) (-23668) 0 (-13271) (-19035) 123904 0) (f7 8083 1 128000 (-14663) 267904 (-20196) 153216) (f7 1 45355 (-21434) 271232 (-18474) 274560 244608) (f7 1 (-26560) 463104 (-20073) (-51) (-25236) 2) (f7 (-29812) 327808 (-29812) 32645 7811 (-9204) 1) (f7 467712 (-29812) (-7044) 1 314496 (-29812) 472320) (f7 (-29812) 54241 284544 12924 (-29812) 518400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 197640 145946 130698 146045 0 0) (f7 0 115648 75179 63560 75006 0 0) (f7 146052 75179 42356 36084 42356 74500 145434) (f7 130589 63278 36084 29812 36084 63380 0) (f7 145600 75179 42356 36084 42356 74500 145946) (f7 0 0 74673 62964 74500 114970 0) (f7 0 0 145108 129661 145207 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-463) (-1020) (-236) 0 0 0) (f7 0 717 (-1181) (-945) (-236) 0 0) (f7 (-472) (-1181) (-1417) (-1181) (-472) 708 116) (f7 (-463) (-945) (-1181) (-945) (-236) 945 0) (f7 (-227) (-236) (-10135) (-236) 472 1653 3306) (f7 0 0 481 717 1426 2607 0) (f7 0 0 1662 1898 2607 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 708 472 708 945 0 0) (f7 0 1662 (-236) 0 708 0 0) (f7 472 (-236) (-472) (-18118) (-9154) 1653 3079) (f7 481 0 (-236) (-26358) (-17394) 1889 0) (f7 717 708 (-9190) 708 1417 1546 4251) (f7 0 0 1653 1889 2598 2596 0) (f7 0 0 2834 3070 3779 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 155 39 0 39 0 0) (f7 0 193 77 39 77 0 0) (f7 503 310 193 155 193 310 503) (f7 697 503 387 348 387 503 0) (f7 967 774 658 619 658 774 967) (f7 0 0 1006 967 1006 1122 0) (f7 0 0 1432 1393 1432 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 43859 48979 56147 65363 0 0) (f7 0 38739 43859 51027 60243 0 0) (f7 32595 35667 40787 47955 57171 68435 81747) (f7 31571 34643 39763 46931 56147 67411 0) (f7 32595 35667 40787 47955 57171 68435 81747) (f7 0 0 43859 51027 60243 71507 0) (f7 0 0 48979 56147 65363 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 4998 14708 10382 795 0 0) (f7 0 14708 (-15798) 6056 3461 0 0) (f7 14708 (-21660) 6056 (-56706) 865 0 865) (f7 9166 6056 (-51584) (-63555) 0 (-22297) 0) (f7 7787 3461 (-44223) 0 (-44124) 0 865) (f7 0 0 (-15421) (-865) 0 865 0) (f7 0 0 865 0 865 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 4998 14708 (-2200) 7787 0 0) (f7 0 (-370) (-15798) (-22422) (-15526) 0 0) (f7 (-50) 10382 (-44735) (-56706) 865 0 865) (f7 2292 6056 (-51584) (-63555) 0 (-865) 0) (f7 913 3461 (-44223) (-56194) (-865) 0 865) (f7 0 0 0 (-865) 0 865 0) (f7 0 0 865 (-1931) 865 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-1904) (-20831) (-1904) (-20931) 0 0) (f7 0 (-3952) (-1904) 0 (-1731) 0 0) (f7 (-20937) (-1904) (-186) (-4282) 317 (-1226) (-20319)) (f7 (-15843) 144 2192 (-8378) 2362 314 0) (f7 (-20486) (-1904) 144 2192 822 (-1226) (-20831)) (f7 0 0 (-1398) 595 (-1226) (-3274) 0) (f7 0 0 (-3446) (-14915) (-20092) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 5322 (-2342) 1453 3446 0 0) (f7 0 3274 1226 (-595) 1398 0 0) (f7 3274 1226 (-822) (-13440) (-144) 1904 3952) (f7 (-425) (-314) (-13440) (-20608) (-13440) (-144) 0) (f7 (-1996) 1226 (-6272) 1731 (-144) 1904 (-2342)) (f7 0 0 1731 0 1904 3952 0) (f7 0 0 3779 1904 3952 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-2304) (-18671) (-3869) (-4435) 0 0) (f7 0 (-4608) (-2304) (-1565) (-2131) 0 0) (f7 (-4608) (-2304) 0 2304 0 (-1626) (-18159)) (f7 (-14195) (-1283) (-6730) 4608 2304 281 0) (f7 (-4608) (-2304) (-2122) 2810 506 (-1626) (-513)) (f7 0 0 (-1798) (-970) (-1626) (-3930) 0) (f7 0 0 (-4102) (-13267) (-17932) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 6234 618 3274 4102 0 0) (f7 0 3012 1626 (-506) 1798 0 0) (f7 513 1626 (-506) (-2810) (-506) 2304 4608) (f7 2023 (-281) (-15088) (-22768) (-15088) 1283 0) (f7 964 1626 0 (-2304) (-7408) 2304 4608) (f7 0 0 2131 0 2304 4608 0) (f7 0 0 4435 3869 4608 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 42076 42056 42013 41993 0 0) (f7 0 42096 28611 42033 42013 0 0) (f7 42096 42115 42096 42052 8827 41997 41977) (f7 42115 42096 42076 (-10110) 0 41938 0) (f7 42135 42115 42096 42036 41977 41918 41898) (f7 0 0 42076 42056 41997 41938 0) (f7 0 0 42080 42076 42017 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-99) (-158) (-178) (-181) 0 0) (f7 0 (-79) (-138) (-158) (-178) 0 0) (f7 0 (-59) (-57715) (-178) (-197) (-217) (-237)) (f7 (-59) (-35199) (-69357) (-158) (-178) (-197) 0) (f7 (-79) (-99) (-134) (-65987) (-197) (-28167) (-197)) (f7 0 0 (-115) (-158) (-178) (-197) 0) (f7 0 0 (-95) (-138) (-158) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-346) 7801 8259 0 0) (f7 0 8086 10902 10617 11075 0 0) (f7 (-451) 10902 8086 2380 8086 11580 8764) (f7 10902 13718 2380 0 2380 11545 0) (f7 0 10902 8086 2380 8086 11580 (-346)) (f7 0 0 12025 11212 11580 8764 0) (f7 0 0 9209 8838 8764 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-5948) (-9110) (-8838) (-9209) 0 0) (f7 0 (-8764) (-13222) (-11212) (-12025) 0 0) (f7 (-9215) (-11580) (-25328) (-8396) (-25328) (-10902) (-8086)) (f7 (-8729) (-16298) (-34032) (-2454) (-34032) (-16400) 0) (f7 (-8764) (-11580) (-25328) (-34032) (-8086) (-10902) (-8086)) (f7 0 0 (-11075) (-15984) (-10902) (-8086) 0) (f7 0 0 (-8259) (-7801) (-8086) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-15510) 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 (-2702) (-2702) (-2846) (-2702) (-3629) (-3657) (-2702)
private def a2 : Fin 7 → ℤ := f7 1659 (-1870) 1659 0 1659 1659 1659
private def a3 : Fin 7 → ℤ := f7 1043 1043 1043 1043 115 1043 1043
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-20532) (-20532) (-20532) (-20532) (-20532) (-20532) (-20532)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 (-772) 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 20532 20532 20532 20532 19760 20532 20532
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 112 0 (-112) 192 80 256 (-986)
private def a7 : Fin 7 → ℤ := f7 128 16 (-96) 208 96 272 288
private def a8 : Fin 7 → ℤ := f7 (-832) (-800) (-576) (-608) (-576) (-448) (-576)
private def a9 : Fin 7 → ℤ := f7 (-176) 0 128 0 128 160 128
private def a10 : Fin 7 → ℤ := f7 (-256) (-384) (-256) (-224) (-256) (-128) 0
private def a11 : Fin 7 → ℤ := f7 128 0 128 160 128 256 384
private def b6 : Fin 7 → ℤ := f7 256 0 (-256) 0 (-256) (-512) (-512)
private def b7 : Fin 7 → ℤ := f7 256 0 (-256) 0 (-256) (-512) (-512)
private def b8 : Fin 7 → ℤ := f7 (-256) (-666) (-512) (-512) (-512) (-768) (-768)
private def b9 : Fin 7 → ℤ := f7 0 (-7818) (-256) (-256) (-512) (-512) (-768)
private def b10 : Fin 7 → ℤ := f7 512 256 256 256 0 0 0
private def b11 : Fin 7 → ℤ := f7 512 256 0 256 0 0 0
private def a12 : Fin 7 → ℤ := f7 (-6049) (-11488) (-5409) (-10848) (-5921) (-11360) (-5281)
private def a13 : Fin 7 → ℤ := f7 5312 (-128) 5952 512 5440 0 6080
private def a14 : Fin 7 → ℤ := f7 768 0 256 (-733) (-256) 438 1606
private def a15 : Fin 7 → ℤ := f7 462 173 256 0 256 678 422
private def a16 : Fin 7 → ℤ := f7 256 0 (-256) (-206) (-462) (-718) 217
private def a17 : Fin 7 → ℤ := f7 (-473) (-729) (-678) (-934) (-1190) (-934) (-512)
private def b12 : Fin 7 → ℤ := f7 (-7221) (-664) (-446) (-764) (-546) (-1349) (-645)
private def b13 : Fin 7 → ℤ := f7 1002 685 903 586 804 0 704
private def b14 : Fin 7 → ℤ := f7 1453 173 83 74 (-16) 413 1107
private def b15 : Fin 7 → ℤ := f7 (-506) (-83) 0 (-707) 173 595 (-2989)
private def b16 : Fin 7 → ℤ := f7 (-339) 83 0 83 339 678 678
private def b17 : Fin 7 → ℤ := f7 (-762) (-506) (-83) (-4011) (-83) 173 595
private def a18 : Fin 7 → ℤ := f7 0 510 0 510 0 510 0
private def a19 : Fin 7 → ℤ := f7 510 0 510 0 510 0 510
private def a20 : Fin 7 → ℤ := f7 16686 16176 16686 16176 16686 16176 16686
private def a21 : Fin 7 → ℤ := f7 (-19238) (-16686) (-17196) (-16686) (-17196) (-16686) (-17196)
private def b18 : Fin 7 → ℤ := f7 1009 1009 1009 1009 1009 1009 1009
private def b19 : Fin 7 → ℤ := f7 41986 41986 35719 41986 41986 41986 41986
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 17760 0 17245 16987 17245 16987 17245
private def a23 : Fin 7 → ℤ := f7 (-17503) (-18266) (-17503) (-17760) (-17503) (-17760) (-25707)
private def a24 : Fin 7 → ℤ := f7 258 0 (-258) (-515) (-258) (-515) (-258)
private def a25 : Fin 7 → ℤ := f7 258 0 258 0 258 0 (-258)
private def b22 : Fin 7 → ℤ := f7 6250 2856 729 (-10232) 1094 3343 7101
private def b23 : Fin 7 → ℤ := f7 (-698) (-445) (-192) (-131) (-19) 234 294
private def b24 : Fin 7 → ℤ := f7 (-486) (-426) (-173) (-61) 0 253 506
private def b25 : Fin 7 → ℤ := f7 (-1770) 0 253 314 426 678 (-80)
private def a26 : Fin 7 → ℤ := f7 0 (-908) 663 (-1262) 230 (-677) 815
private def a27 : Fin 7 → ℤ := f7 1414 507 1999 74 1566 658 2229
private def a28 : Fin 7 → ℤ := f7 (-4105) (-2825) (-1589) (-1081) (-1589) (-2229) (-3874)
private def a29 : Fin 7 → ℤ := f7 1280 0 (-640) (-1149) (-640) 595 1875
private def b26 : Fin 7 → ℤ := f7 (-17726) (-18404) (-17762) (-18441) (-17798) (-18477) (-17835)
private def b27 : Fin 7 → ℤ := f7 109 (-570) 73 (-606) 36 (-642) 0
private def b28 : Fin 7 → ℤ := f7 (-12317) (-1966) (-731) (-503) (-558) (-1287) (-2604)
private def b29 : Fin 7 → ℤ := f7 1853 573 (-157) (-211) 0 656 2531
private def a30 : Fin 7 → ℤ := f7 (-677) (-451) (-226) 0 226 451 677
private def a31 : Fin 7 → ℤ := f7 (-1128) (-902) (-677) (-451) (-226) 0 226
private def a32 : Fin 7 → ℤ := f7 (-226) 0 226 451 677 902 1128
private def a33 : Fin 7 → ℤ := f7 (-226) 0 226 200 677 902 1128
private def b30 : Fin 7 → ℤ := f7 272 136 0 (-136) (-272) (-408) (-544)
private def b31 : Fin 7 → ℤ := f7 (-136) (-272) (-408) (-102) (-238) (-374) (-510)
private def b32 : Fin 7 → ℤ := f7 (-13047) (-136) (-706) 34 (-102) (-238) (-374)
private def b33 : Fin 7 → ℤ := f7 341 (-1350) 69 (-853) (-203) 102 (-34)
private def a34 : Fin 7 → ℤ := f7 (-656) 0 (-400) (-160) (-400) 781 381
private def a35 : Fin 7 → ℤ := f7 (-5180) (-4524) (-4924) (-5356) (-4924) (-3744) (-4144)
private def a36 : Fin 7 → ℤ := f7 4144 3904 4144 3744 4400 4684 4924
private def b34 : Fin 7 → ℤ := f7 442 598 0 157 173 496 (-16038)
private def b35 : Fin 7 → ℤ := f7 387 544 (-842) 102 118 442 458
private def b36 : Fin 7 → ℤ := f7 (-221) 0 (-458) (-442) (-557) (-102) 54
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a31 (xIdx s) + b31 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a6 (xIdx s) + b1 (yIdx s) + b6 (yIdx s)
  | 10 => a28 (xIdx s) + b28 (yIdx s)
  | 12 => a34 (xIdx s) + b34 (yIdx s)
  | 14 => m3 s + a2 (xIdx s) + a9 (xIdx s) + a30 (xIdx s) + b2 (yIdx s) + b9 (yIdx s) + b30 (yIdx s)
  | 15 => m4 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 21 => m10 s + a26 (xIdx s) + b26 (yIdx s)
  | 22 => m12 s
  | 24 => a32 (xIdx s) + b32 (yIdx s)
  | 25 => a35 (xIdx s) + b35 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 27 => m2 s + a16 (xIdx s) + a19 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 31 => m5 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => a4 (xIdx s) + a10 (xIdx s) + a29 (xIdx s) + b4 (yIdx s) + b10 (yIdx s) + b29 (yIdx s)
  | 33 => m7 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a33 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b33 (yIdx s)
  | 37 => m9 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a36 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b36 (yIdx s)
  | 43 => m11 s + a17 (xIdx s) + a27 (xIdx s) + b17 (yIdx s) + b27 (yIdx s)
  | 45 => m13 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 36 && s.val != 35 && s.val != 27 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 59 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 248 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 9 * ((6 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 100 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 256 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 30547 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 216 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 21 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 4 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 41917 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, 2, fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, 6, fun _ => 0), (26, a7, 0, fun s => 4 * s ^ 2), (2, a8, (-4), fun _ => 0), (14, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 39 * s ^ 2), (7, a14, 2, fun s => 128 * s ^ 2), (3, a15, 2, fun _ => 0), (27, a16, 0, fun _ => 0), (43, a17, 0, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 4 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 2, fun _ => 0), (27, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 127 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 512 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, a22, 6, fun _ => 0), (6, a23, (-4), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 64 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 2 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, 0, fun _ => 0), (43, a27, 0, fun s => 184 * s ^ 2), (10, a28, 0, fun _ => 0), (32, a29, 0, fun s => 320 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 4 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a30, 0, fun _ => 0), (4, a31, 4, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 128 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 384 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, 8, fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, 6, fun _ => 0), (26, b7, 0, fun _ => 0), (2, b8, 2, fun _ => 0), (14, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 64 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 39 * s ^ 2), (7, b14, 0, fun s => 128 * s ^ 2), (3, b15, 6, fun _ => 0), (27, b16, 0, fun _ => 0), (43, b17, 0, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 25 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 6, fun _ => 0), (27, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 42995 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(27, b22, 0, fun s => 182 * s ^ 2), (6, b23, 6, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 63 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 13 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b26, 0, fun _ => 0), (43, b27, 0, fun s => 159 * s ^ 2), (10, b28, 0, fun _ => 0), (32, b29, 0, fun s => 320 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -18433 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b30, 8, fun _ => 0), (4, b31, (-4), fun _ => 0), (24, b32, 0, fun _ => 0), (34, b33, 0, fun s => 128 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b34, 0, fun _ => 0), (25, b35, 0, fun _ => 0), (38, b36, 0, fun s => 384 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 599 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 4045281 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 3180014 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7225295 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 59 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 248 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : m2 (q 27) - 9 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 100 := by
    have hb := b2_14_ok (q 27) (hokS 27 (by decide))
    rw [Sx_14, Sy_14, hq13, hq41, Xf_27, Xf_42, Yf_27, Yf_42]; linarith
  have h2d_15 : m3 (q 14) - 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 30547 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 216 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 21 := by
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
  have h2d_22 : (m10 (q 21) + m11 (q 43)) - 4 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 41917 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) - (4 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3) + a16 (xq 27) + a17 (xq 43)) - (39 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx2 4 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) - (127 * Sx q 7 ^ 2) ≤ 512 := by
    convert chainVal_zero_le_dpList xq sx3 512 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq41, Xf_27, Xf_13, Xf_42]; ring
  have hcx_4 : (a22 (xq 27) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (64 * Sx q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx4 2 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq41, Xf_27, Xf_13, Xf_42]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 43) + a28 (xq 10) + a29 (xq 32)) - (184 * Sx q 22 ^ 2 + 320 * Sx q 11 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx5 4 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a30 (xq 14) + a31 (xq 4) + a32 (xq 24) + a33 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) - (64 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3) + b16 (yq 27) + b17 (yq 43)) - (39 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 25 := by
    convert chainVal_zero_le_dpList yq sy2 25 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 42995 := by
    convert chainVal_zero_le_dpList yq sy3 42995 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 27) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (182 * Sy q 14 ^ 2 + 63 * Sy q 7 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList yq sy4 13 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq13, hq20, hq41, Yf_27, Yf_13, Yf_42]; ring
  have hcy_5 : (b26 (yq 21) + b27 (yq 43) + b28 (yq 10) + b29 (yq 32)) - (159 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2) ≤ -18433 := by
    convert chainVal_zero_le_dpList yq sy5 (-18433) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b30 (yq 14) + b31 (yq 4) + b32 (yq 24) + b33 (yq 34)) - (128 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 599 := by
    convert chainVal_zero_le_dpList yq sy7 599 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 27)) + (m3 (q 14)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 21) + m11 (q 43)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3) + a16 (xq 27) + a17 (xq 43)) + (a18 (xq 6) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 27) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 43) + a28 (xq 10) + a29 (xq 32)) + (a30 (xq 14) + a31 (xq 4) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3) + b16 (yq 27) + b17 (yq 43)) + (b18 (yq 6) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 27) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 21) + b27 (yq 43) + b28 (yq 10) + b29 (yq 32)) + (b30 (yq 14) + b31 (yq 4) + b32 (yq 24) + b33 (yq 34)) + (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a8 (xq 2) + b0 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a31 (xq 4) + b31 (yq 4)) + 0 + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a6 (xq 8) + b1 (yq 8) + b6 (yq 8)) + 0 + (a28 (xq 10) + b28 (yq 10)) + 0 + (a34 (xq 12) + b34 (yq 12)) + 0 + (m3 (q 14) + a2 (xq 14) + a9 (xq 14) + a30 (xq 14) + b2 (yq 14) + b9 (yq 14) + b30 (yq 14)) + (m4 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + (m10 (q 21) + a26 (xq 21) + b26 (yq 21)) + (m12 (q 22)) + 0 + (a32 (xq 24) + b32 (yq 24)) + (a35 (xq 25) + b35 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + (m2 (q 27) + a16 (xq 27) + a19 (xq 27) + a22 (xq 27) + b16 (yq 27) + b19 (yq 27) + b22 (yq 27)) + 0 + 0 + 0 + (m5 (q 31) + a13 (xq 31) + b13 (yq 31)) + (a4 (xq 32) + a10 (xq 32) + a29 (xq 32) + b4 (yq 32) + b10 (yq 32) + b29 (yq 32)) + (m7 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a33 (xq 34) + b20 (yq 34) + b24 (yq 34) + b33 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a36 (xq 38) + b5 (yq 38) + b11 (yq 38) + b36 (yq 38)) + 0 + 0 + 0 + 0 + (m11 (q 43) + a17 (xq 43) + a27 (xq 43) + b17 (yq 43) + b27 (yq 43)) + 0 + (m13 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (59 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 9 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 216 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 4 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 39 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 127 * Sx q 7 ^ 2 + 64 * Sx q 7 ^ 2 + 184 * Sx q 22 ^ 2 + 320 * Sx q 11 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 64 * Sy q 3 ^ 2 + 39 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 182 * Sy q 14 ^ 2 + 63 * Sy q 7 ^ 2 + 159 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 3584 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-27755) (-24683) (-33469) (-24896) (-22213) 61952 1) (f7 1 1 64000 0 133952 (-23066) 1) (f7 0 1 (-24236) 135616 (-22010) 137280 122304) (f7 (-879) (-22122) 231552 (-23027) (-11722) 1 1) (f7 (-27755) 163904 (-27755) (-24977) (-29526) (-16761) 1) (f7 233856 (-27755) (-16428) (-13205) 157248 (-27755) 236160) (f7 (-27755) 0 142272 (-10107) (-27755) 259200 (-21132))
private def V : Fin 49 → ℤ := f49 (f7 0 111204 85204 77552 85335 0 0) (f7 0 70125 50156 44523 50156 0 0) (f7 85101 50156 34027 30891 34027 50266 86208) (f7 77729 44395 30891 27755 30891 44742 77884) (f7 85285 50252 34027 30891 34027 50362 87324) (f7 0 0 50362 44614 50362 70330 0) (f7 0 0 85700 77500 85745 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-13910) (-13761) (-13612) (-13463) 0 0) (f7 0 (-13165) (-14209) (-14060) (-13612) 0 0) (f7 (-13761) (-14209) (-14358) (-14209) (-18563) (-13015) (-12626)) (f7 (-13910) (-15968) (-14209) (-14060) (-13612) (-12866) (-11822)) (f7 (-13761) (-13612) (-18908) (-23175) (-13165) (-12419) (-13558)) (f7 0 0 (-13314) (-15359) (-12717) (-11971) 0) (f7 0 0 (-12568) (-12419) (-11971) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 597 447 597 746 0 0) (f7 0 1044 0 149 529 0 0) (f7 447 0 (-149) 0 (-4658) 1193 1939) (f7 298 149 (-9268) (-13535) 597 (-1978) 2387) (f7 447 597 447 (-8966) 1044 1790 (-1272)) (f7 0 0 1193 1342 1790 2536 0) (f7 0 0 1939 2088 1775 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 6028 4876 4492 4876 0 0) (f7 0 5644 4492 4108 4492 0 0) (f7 4661 (-882) (-11904) 4492 4876 4492 1804) (f7 3554 7180 (-17247) 5644 4492 4108 2188) (f7 11020 9100 (-11837) (-16737) (-12184) 0 2572) (f7 0 0 9100 (-4848) 6028 5644 0) (f7 0 0 4725 4889 7948 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 3840 305 768 384 0 0) (f7 0 (-5075) (-14641) 384 0 0 0) (f7 440 (-15060) (-28465) (-35073) (-28255) 0 384) (f7 7680 4992 (-34038) (-40645) 0 (-384) 0) (f7 1371 (-14040) (-27349) 1536 (-27139) 0 384) (f7 0 0 (-12940) (-16935) (-12730) 1152 0) (f7 0 0 6528 1748 3456 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 6656 9216 12800 17408 0 0) (f7 0 4096 6656 10240 14848 0 0) (f7 1024 2560 5120 8704 13312 18944 25600) (f7 512 2048 4608 8192 12800 18432 25088) (f7 1024 2560 5120 8704 13312 18944 25600) (f7 0 0 6656 10240 14848 20480 0) (f7 0 0 9216 12800 17408 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 683 484 (-2741) (-1860) 0 0) (f7 0 484 (-8004) (-10990) 114 0 0) (f7 (-619) 341 (-22120) (-27603) (-22075) 0 28) (f7 398 256 (-27337) 28 (-27292) (-28) 0) (f7 313 (-8773) (-21004) 0 (-28) 0 28) (f7 0 0 (-8549) 28 (-8504) 28 0) (f7 0 0 85 57 85 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 27975 27775 27633 27548 0 0) (f7 0 27832 27633 16359 27406 0 0) (f7 27832 27690 27548 (-311) 27320 27292 27320) (f7 27690 14907 27463 27377 0 27263 27292) (f7 27605 27463 6288 805 27320 27292 27320) (f7 0 0 18720 27320 27349 27377 0) (f7 0 0 27377 26959 27377 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-19576) (-1024) (-206) (-9259) 0 0) (f7 0 (-4417) 0 818 0 0 0) (f7 (-1024) 0 818 1842 818 (-110) (-10132)) (f7 (-447) 577 1601 818 (-206) 753 487) (f7 (-1120) (-96) 818 1842 818 (-206) (-11248)) (f7 0 0 (-206) 818 (-206) (-397) 0) (f7 0 0 (-9624) (-6608) (-1230) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 1421 1230 206 1230 0 0) (f7 0 397 206 (-818) 206 0 0) (f7 (-1139) 206 (-818) (-7409) (-3825) 96 1120) (f7 (-487) (-753) 206 (-10993) (-7409) (-577) 447) (f7 (-1323) 110 (-818) (-1842) (-818) 0 1024) (f7 0 0 0 (-818) 0 191 0) (f7 0 0 (-1738) 206 1024 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-946) (-560) (-1712) (-8925) 0 0) (f7 0 (-4595) (-946) (-560) (-946) 0 0) (f7 (-8691) (-946) (-1137) (-3441) 0 (-1056) (-2208)) (f7 (-1328) (-625) (-3441) (-5745) 1152 (-331) (-6914)) (f7 (-2194) (-1042) (-1137) 1152 (-1137) (-1152) (-1087)) (f7 0 0 (-1152) (-508) (-1152) (-2304) 0) (f7 0 0 (-853) (-1660) (-9335) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 3456 2304 1660 853 0 0) (f7 0 2111 1152 0 1152 0 0) (f7 1087 1152 (-3647) (-7487) (-3647) 1042 2194) (f7 1483 0 (-7487) (-11327) 0 625 1328) (f7 2208 1056 0 0 1137 946 2098) (f7 0 0 946 0 946 2098 0) (f7 0 0 2098 1712 560 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-7035) 0 0 0 0) (f7 0 0 0 (-21482) 0 0 0) (f7 (-1032) 0 0 0 0 0 0) (f7 0 0 (-16556) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 (-14698) 0 0 0 (-14098) 0) (f7 0 0 0 (-40395) 0 0 0) (f7 0 0 0 0 (-27751) 0 0) (f7 0 0 0 (-16697) 0 (-3161) 0) (f7 0 0 0 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-11705) 0 0 0 0 0) (f7 0 319 1727 1408 1727 0 0) (f7 319 1727 0 (-2816) 0 1705 297) (f7 (-2038) 1536 5424 (-5632) 3046 1638 230) (f7 223 1631 4016 5424 2929 1521 (-5681)) (f7 0 0 1521 1317 1521 (-592) 0) (f7 0 0 113 (-1809) (-4102) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 1295 (-113) 91 (-113) 0 0) (f7 0 (-113) (-2608) (-4463) (-2608) 0 0) (f7 (-113) (-1521) (-8943) (-13295) (-4016) (-2608) (-223)) (f7 (-230) (-1638) (-13295) (-17647) (-13295) (-4682) (-128)) (f7 (-297) (-1705) (-8943) (-13295) (-4016) (-2608) (-319)) (f7 0 0 (-2814) (-4554) (-2814) (-319) 0) (f7 0 0 (-712) 0 (-319) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-192) (-128) (-64) (-128) (-64) 0 (-354)
private def a1 : Fin 7 → ℤ := f7 (-64) (-128) (-367) 0 (-541) (-709) (-1063)
private def a2 : Fin 7 → ℤ := f7 (-128) (-5782) 0 (-64) 0 (-354) (-8121)
private def a3 : Fin 7 → ℤ := f7 64 0 64 128 (-413) 128 192
private def a4 : Fin 7 → ℤ := f7 (-64) (-128) (-64) 0 (-64) 0 64
private def a5 : Fin 7 → ℤ := f7 (-94) (-128) (-64) 0 (-64) 0 64
private def b0 : Fin 7 → ℤ := f7 6794 14209 14081 14081 14081 13862 13953
private def b1 : Fin 7 → ℤ := f7 128 0 (-299) 0 (-828) (-688) (-192)
private def b2 : Fin 7 → ℤ := f7 0 (-128) (-128) (-192) (-256) (-320) (-384)
private def b3 : Fin 7 → ℤ := f7 (-14209) (-14337) (-14636) (-14337) (-15165) (-14465) (-14529)
private def b4 : Fin 7 → ℤ := f7 256 128 128 128 0 0 0
private def b5 : Fin 7 → ℤ := f7 256 128 0 128 0 0 0
private def a6 : Fin 7 → ℤ := f7 60 0 (-60) (-11) (-71) (-131) (-82)
private def a7 : Fin 7 → ℤ := f7 60 0 (-60) (-11) (-71) (-131) (-1507)
private def a8 : Fin 7 → ℤ := f7 (-79) (-64) 0 (-64) 0 (-105) (-6894)
private def a9 : Fin 7 → ℤ := f7 (-113) (-177) (-113) (-1167) (-252) (-316) (-391)
private def a10 : Fin 7 → ℤ := f7 203 128 64 0 64 0 64
private def a11 : Fin 7 → ℤ := f7 139 64 0 64 0 64 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1923)
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 (-4206) (-4206) (-4206) (-4206) (-4206) (-4206) (-11518)
private def b9 : Fin 7 → ℤ := f7 4206 4206 4206 4206 4206 4206 4206
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 3833 (-1289) 1116 189 0 (-950) 1478
private def a13 : Fin 7 → ℤ := f7 7079 1877 4339 3412 3223 2296 4701
private def a14 : Fin 7 → ℤ := f7 (-7441) (-8113) (-8557) (-8929) (-8741) (-8143) (-7613)
private def a15 : Fin 7 → ℤ := f7 5464 5347 5280 4833 5258 5142 2964
private def a16 : Fin 7 → ℤ := f7 (-15635) (-15805) (-15933) (-16457) (-16982) (-17506) (-17676)
private def a17 : Fin 7 → ℤ := f7 15933 15763 15635 15251 14884 15251 15430
private def b12 : Fin 7 → ℤ := f7 7202 4921 5537 4876 5492 4831 5447
private def b13 : Fin 7 → ℤ := f7 1665 (-616) 0 (-661) (-45) (-706) (-90)
private def b14 : Fin 7 → ℤ := f7 896 0 (-324) (-191) (-369) (-236) 742
private def b15 : Fin 7 → ℤ := f7 (-911) 501 433 305 433 392 238
private def b16 : Fin 7 → ℤ := f7 506 634 253 (-128) 0 (-3782) (-479)
private def b17 : Fin 7 → ℤ := f7 (-701) (-829) (-897) (-2297) (-811) (-939) (-1007)
private def a18 : Fin 7 → ℤ := f7 (-25669) (-25702) (-25779) (-25841) (-25875) (-25908) (-25984)
private def a19 : Fin 7 → ℤ := f7 206 (-891) 67 33 0 (-76) (-139)
private def a20 : Fin 7 → ℤ := f7 30472 30396 30333 29518 30266 30190 30128
private def a21 : Fin 7 → ℤ := f7 (-4421) (-4454) (-4488) (-4564) (-4627) (-4660) (-4694)
private def a22 : Fin 7 → ℤ := f7 (-251) 63 (-13) (-76) (-110) (-143) (-219)
private def b18 : Fin 7 → ℤ := f7 4852 4852 4852 4852 4852 4852 4852
private def b19 : Fin 7 → ℤ := f7 (-4852) (-6891) (-5157) (-5599) (-4852) (-7802) (-4852)
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 (-3834) 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1096)
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 143 110 (-9) (-43) 33 0 76
private def b24 : Fin 7 → ℤ := f7 33 110 (-119) (-43) (-76) 0 (-33)
private def b25 : Fin 7 → ℤ := f7 (-186) (-110) (-186) (-262) (-186) (-219) (-295)
private def b26 : Fin 7 → ℤ := f7 (-33) (-43) (-76) (-110) (-33) (-110) (-186)
private def b27 : Fin 7 → ℤ := f7 (-271) 110 33 (-43) 33 0 (-381)
private def a28 : Fin 7 → ℤ := f7 474 (-3) 109 0 112 3 114
private def a29 : Fin 7 → ℤ := f7 109 0 112 3 (-253) (-362) 117
private def a30 : Fin 7 → ℤ := f7 (-22379) (-21739) (-21355) (-21290) (-21451) (-21830) (-22470)
private def a31 : Fin 7 → ℤ := f7 21879 21239 20860 20699 20676 21148 21788
private def b28 : Fin 7 → ℤ := f7 790 54 321 (-126) 190 (-279) (-13)
private def b29 : Fin 7 → ℤ := f7 334 (-136) 131 (-317) 0 (-735) (-468)
private def b30 : Fin 7 → ℤ := f7 (-961) (-321) 63 0 63 (-431) (-1252)
private def b31 : Fin 7 → ℤ := f7 750 (-13) (-384) (-321) (-384) 0 640
private def a32 : Fin 7 → ℤ := f7 68 46 23 0 (-23) (-46) (-68)
private def a33 : Fin 7 → ℤ := f7 (-5898) (-68) (-91) (-114) (-137) (-160) (-182)
private def a34 : Fin 7 → ℤ := f7 114 91 68 46 23 0 (-23)
private def a35 : Fin 7 → ℤ := f7 91 68 46 23 0 (-23) (-46)
private def b32 : Fin 7 → ℤ := f7 0 (-193) (-174) (-367) (-347) (-540) (-521)
private def b33 : Fin 7 → ℤ := f7 (-328) (-308) (-501) (-481) (-675) (-655) (-848)
private def b34 : Fin 7 → ℤ := f7 328 347 154 174 (-20) 0 (-193)
private def b35 : Fin 7 → ℤ := f7 655 675 481 501 308 328 (-5)
private def a36 : Fin 7 → ℤ := f7 40 304 0 192 0 265 145
private def a37 : Fin 7 → ℤ := f7 (-192) 0 (-304) (-112) (-232) 33 (-159)
private def a38 : Fin 7 → ℤ := f7 40 (-152) (-73) (-265) 0 (-119) 73
private def b36 : Fin 7 → ℤ := f7 160 239 (-81) (-1) 0 1 1
private def b37 : Fin 7 → ℤ := f7 (-2674) (-2594) (-2914) (-2834) (-2833) (-2833) (-2832)
private def b38 : Fin 7 → ℤ := f7 3072 3073 2796 2833 2833 2834 2914
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a33 (xIdx s) + b33 (yIdx s)
  | 6 => a18 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b25 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a6 (xIdx s) + b1 (yIdx s) + b6 (yIdx s)
  | 10 => a30 (xIdx s) + b30 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a19 (xIdx s) + a23 (xIdx s) + b19 (yIdx s) + b23 (yIdx s)
  | 14 => m4 s + a2 (xIdx s) + a9 (xIdx s) + a32 (xIdx s) + b2 (yIdx s) + b9 (yIdx s) + b32 (yIdx s)
  | 15 => m5 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 21 => m11 s + a28 (xIdx s) + b28 (yIdx s)
  | 22 => m13 s
  | 24 => a34 (xIdx s) + b34 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 27 => m3 s + a16 (xIdx s) + a20 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | 31 => m6 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => a4 (xIdx s) + a10 (xIdx s) + a31 (xIdx s) + b4 (yIdx s) + b10 (yIdx s) + b31 (yIdx s)
  | 33 => m8 s
  | 34 => a21 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b21 (yIdx s) + b26 (yIdx s) + b35 (yIdx s)
  | 37 => m10 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a38 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b38 (yIdx s)
  | 43 => m12 s + a17 (xIdx s) + a29 (xIdx s) + b17 (yIdx s) + b29 (yIdx s)
  | 45 => m14 s
  | 48 => a22 (xIdx s) + a27 (xIdx s) + b22 (yIdx s) + b27 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 36 && s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 13 && s.val == 20)) && (!(i.val == 13 && s.val == 27)) && (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 37 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ -13293 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 96 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 4492 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 128 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 7 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 27360 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, 2, fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, 6, fun _ => 0), (26, a7, 0, fun s => 3 * s ^ 2), (2, a8, (-4), fun _ => 0), (14, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 27 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 120 * s ^ 2), (7, a14, 2, fun s => 64 * s ^ 2), (3, a15, 2, fun _ => 0), (27, a16, 0, fun _ => 0), (43, a17, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1510 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 2, fun _ => 0), (13, a19, 0, fun _ => 0), (27, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 15 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a23, 6, fun _ => 0), (27, a24, 0, fun _ => 0), (6, a25, (-4), fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a28, 0, fun _ => 0), (43, a29, 0, fun s => 40 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 14 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, 0, fun _ => 0), (4, a33, 4, fun _ => 0), (24, a34, 0, fun _ => 0), (34, a35, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 73 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, 8, fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, 6, fun _ => 0), (26, b7, 0, fun _ => 0), (2, b8, 2, fun _ => 0), (14, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 120 * s ^ 2), (7, b14, 0, fun s => 64 * s ^ 2), (3, b15, 6, fun _ => 0), (27, b16, 0, fun _ => 0), (43, b17, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 4923 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 0, fun _ => 0), (13, b19, 0, fun _ => 0), (27, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b23, (-6), fun _ => 0), (27, b24, 0, fun _ => 0), (6, b25, 6, fun _ => 0), (34, b26, 0, fun _ => 0), (48, b27, 0, fun s => 19 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b28, 0, fun _ => 0), (43, b29, 0, fun s => 93 * s ^ 2), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 5 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 8, fun _ => 0), (4, b33, (-4), fun _ => 0), (24, b34, 0, fun _ => 0), (34, b35, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 240 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1520560 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2115999 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_13_20 : q 13 ≠ 20) (hne_13_27 : q 13 ≠ 27) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 13 && (q i).val == 20)) = true := by
      by_cases hi : i = 13
      · subst hi; have : ((q 13).val == 20) = false := beq_false_of_ne (fun e => hne_13_20 (Fin.ext e)); simp [this]
      · have : (i.val == 13) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 13 && (q i).val == 27)) = true := by
      by_cases hi : i = 13
      · subst hi; have : ((q 13).val == 27) = false := beq_false_of_ne (fun e => hne_13_27 (Fin.ext e)); simp [this]
      · have : (i.val == 13) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 1)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 1) = false := beq_false_of_ne (fun e => hne_43_1 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 43 && (q i).val == 28)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 28) = false := beq_false_of_ne (fun e => hne_43_28 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3636559 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 37 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -13293 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 4492 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m4 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 27360 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 0 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (16 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) - (3 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 27 := by
    convert chainVal_zero_le_dpList xq sx1 27 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3) + a16 (xq 27) + a17 (xq 43)) - (120 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 1510 := by
    convert chainVal_zero_le_dpList xq sx2 1510 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) - (15 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_4 : (a23 (xq 13) + a24 (xq 27) + a25 (xq 6) + a26 (xq 34) + a27 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a28 (xq 21) + a29 (xq 43) + a30 (xq 10) + a31 (xq 32)) - (40 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList xq sx5 14 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 24) + a35 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 73 := by
    convert chainVal_zero_le_dpList xq sx7 73 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (32 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3) + b16 (yq 27) + b17 (yq 43)) - (120 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 4923 := by
    convert chainVal_zero_le_dpList yq sy2 4923 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 27) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b23 (yq 13) + b24 (yq 27) + b25 (yq 6) + b26 (yq 34) + b27 (yq 48)) - (19 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_5 : (b28 (yq 21) + b29 (yq 43) + b30 (yq 10) + b31 (yq 32)) - (93 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy5 5 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 24) + b35 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 240 := by
    convert chainVal_zero_le_dpList yq sy7 240 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 14)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3) + a16 (xq 27) + a17 (xq 43)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 13) + a24 (xq 27) + a25 (xq 6) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 21) + a29 (xq 43) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 24) + a35 (xq 34)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3) + b16 (yq 27) + b17 (yq 43)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 27) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 13) + b24 (yq 27) + b25 (yq 6) + b26 (yq 34) + b27 (yq 48)) + (b28 (yq 21) + b29 (yq 43) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 24) + b35 (yq 34)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a8 (xq 2) + b0 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + 0 + (a18 (xq 6) + a25 (xq 6) + b18 (yq 6) + b25 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a6 (xq 8) + b1 (yq 8) + b6 (yq 8)) + 0 + (a30 (xq 10) + b30 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a19 (xq 13) + a23 (xq 13) + b19 (yq 13) + b23 (yq 13)) + (m4 (q 14) + a2 (xq 14) + a9 (xq 14) + a32 (xq 14) + b2 (yq 14) + b9 (yq 14) + b32 (yq 14)) + (m5 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a28 (xq 21) + b28 (yq 21)) + (m13 (q 22)) + 0 + (a34 (xq 24) + b34 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + (m3 (q 27) + a16 (xq 27) + a20 (xq 27) + a24 (xq 27) + b16 (yq 27) + b20 (yq 27) + b24 (yq 27)) + 0 + 0 + 0 + (m6 (q 31) + a13 (xq 31) + b13 (yq 31)) + (a4 (xq 32) + a10 (xq 32) + a31 (xq 32) + b4 (yq 32) + b10 (yq 32) + b31 (yq 32)) + (m8 (q 33)) + (a21 (xq 34) + a26 (xq 34) + a35 (xq 34) + b21 (yq 34) + b26 (yq 34) + b35 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a38 (xq 38) + b5 (yq 38) + b11 (yq 38) + b38 (yq 38)) + 0 + 0 + 0 + 0 + (m12 (q 43) + a17 (xq 43) + a29 (xq 43) + b17 (yq 43) + b29 (yq 43)) + 0 + (m14 (q 45)) + 0 + 0 + (a22 (xq 48) + a27 (xq 48) + b22 (yq 48) + b27 (yq 48)) = _; abel
  have hbud : (37 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 3 ^ 2 + 3 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2 + 120 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 15 * Sx q 7 ^ 2 + 40 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 3 ^ 2 + 120 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 19 * Sy q 7 ^ 2 + 93 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1792 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-45094) (-38950) 1 (-32336) (-34632) 154880 0) (f7 0 1 128000 (-33143) 267904 (-35878) 0) (f7 1 1 (-38088) 271232 (-33742) 274560 244608) (f7 1 (-30583) 463104 (-34062) (-16913) (-33727) 1) (f7 (-45094) 327808 (-45094) (-33463) 0 (-22903) (-933)) (f7 467712 (-45094) (-22129) (-11841) 314496 (-45094) 472320) (f7 (-45094) 0 284544 (-12488) (-45094) 518400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 212208 160457 145393 160701 0 0) (f7 0 129481 89929 78665 90016 129725 0) (f7 159968 89929 57638 51366 57638 90103 0) (f7 145222 78118 51366 45094 51366 79211 148238) (f7 159945 89929 57638 51366 57638 90103 165262) (f7 0 0 90016 78618 90103 129655 0) (f7 0 0 161079 144759 161323 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 335 12 347 682 0 0) (f7 0 2012 (-994) (-659) 347 2024 0) (f7 0 (-994) (-11262) (-994) (-9833) (-913) 0) (f7 335 (-659) (-994) (-659) (-17744) 2024 4371) (f7 671 347 12 347 1353 (-37) 5377) (f7 0 0 1677 2012 442 2276 0) (f7 0 0 3353 3689 4694 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-335) (-1210) (-335) 0 0 0) (f7 0 1330 (-1677) (-1341) (-335) 1341 0) (f7 (-682) (-1677) (-2012) (-1677) (-671) 1006 0) (f7 (-347) (-1341) (-1677) (-27771) (-19600) 1341 3689) (f7 (-12) (-335) (-671) (-335) (-11619) (-1524) 4694) (f7 0 0 1006 1341 2347 4024 0) (f7 0 0 2683 3018 (-2306) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 3840 1536 768 0 0 0) (f7 0 4608 (-9895) (-14463) (-2304) 0 0) (f7 9216 3840 (-24145) (-33705) (-25437) (-2304) 0) (f7 (-1242) (-15775) (-43078) (-52637) (-44369) (-3072) (-5376)) (f7 12288 (-9793) (-31558) (-41117) (-32849) (-14332) (-4608)) (f7 0 0 6912 (-14486) (-11431) 0 0) (f7 0 0 6144 6912 4608 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 5376 3072 768 0 0 0) (f7 0 4608 768 (-1536) (-2304) 0 0) (f7 9216 3840 (-52048) (-71005) (-54876) (-2304) 0) (f7 7468 (-34967) (-62271) (-81228) (-2304) (-35386) (-3840)) (f7 12288 (-28986) 3072 768 (-1536) (-2304) (-3072)) (f7 0 0 (-15091) 3072 768 0 0) (f7 0 0 10752 6912 4608 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 8339 14333 9854 7167 0 0) (f7 0 1547 9854 (-21632) 2688 1792 0) (f7 4673 (-17460) 7167 (-52893) 0 (-896) 0) (f7 13438 (-24205) 4479 (-65177) (-896) (-1792) (-896)) (f7 4585 6271 3583 (-53004) 0 (-17257) 0) (f7 0 0 (-16913) 1792 (-16756) 0 0) (f7 0 0 3583 2688 3583 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 73877 67606 54430 57299 0 0) (f7 0 69398 35544 28876 55960 55064 0) (f7 71189 66710 12040 55960 53272 52377 0) (f7 66710 62231 59543 55064 0 51481 52377) (f7 64022 59543 56856 55960 53272 52377 53272) (f7 0 0 55960 55064 55960 55064 0) (f7 0 0 56856 55960 56856 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 (-2048) (-13993) (-2135) 0 0) (f7 0 (-2048) 0 896 (-87) 1873 0) (f7 (-2048) 0 1187 0 1873 (-175) 0) (f7 0 2048 3503 5551 3503 1455 (-16838)) (f7 0 0 1961 (-2909) 1455 (-175) (-2223)) (f7 0 0 (-87) 1873 (-175) (-2223) 0) (f7 0 0 1873 (-175) (-2223) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 4271 2223 175 (-1873) 0 0) (f7 0 2223 175 (-1873) 87 2048 0) (f7 2223 175 (-1455) (-15023) (-1961) 0 0) (f7 (-1359) (-1455) (-15023) (-22191) (-3503) (-2048) (-4375)) (f7 (-2641) 175 (-7855) (-3503) (-1455) 0 2048) (f7 0 0 87 (-896) 0 2048 0) (f7 0 0 2135 1152 2048 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-37025) (-17914) (-13731) (-4177) 0 0) (f7 0 (-4090) (-1786) (-634) (-1873) (-8943) 0) (f7 (-17425) (-1786) 518 (-6743) (-2135) (-1961) 0) (f7 (-13559) 518 (-6743) (-11351) (-6743) (-1949) (-4253)) (f7 (-17402) (-1786) (-2135) (-6743) 343 (-1961) (-22720)) (f7 0 0 (-1873) 0 (-1961) (-8873) 0) (f7 0 0 (-18537) (-13097) (-4265) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 6569 4265 2304 4177 0 0) (f7 0 4265 1961 0 1873 4090 0) (f7 1681 1961 (-343) 1961 (-7604) 1786 0) (f7 4253 1949 (-15284) 0 (-15284) (-518) (-541)) (f7 4265 1961 0 (-15284) (-518) 1786 4090) (f7 0 0 1873 (-681) 1786 4090 0) (f7 0 0 4177 2938 4090 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 2955 2833 2955 3321 0 0) (f7 0 3077 2955 3077 3174 3297 0) (f7 3785 3444 3321 3174 3052 3174 0) (f7 3907 (-15557) 3419 3297 3174 3052 2930) (f7 4029 (-9511) (-29093) 3419 3297 2930 2808) (f7 0 0 3907 3785 (-10031) 3052 0) (f7 0 0 3785 3907 3785 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 27866 27744 27622 27744 0 0) (f7 0 27988 27866 27744 (-450) 27744 0) (f7 28721 28355 (-28867) 27866 27744 27622 0) (f7 28599 28477 28355 28233 28110 27744 27622) (f7 28477 28355 28477 28330 28208 27866 27744) (f7 0 0 0 28452 28330 27988 0) (f7 0 0 28208 28330 28696 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-26873) (-925) (-7674) (-1169) 0 0) (f7 0 (-3665) 175 (-465) 1647 (-3910) 0) (f7 2991 175 2991 (-8879) (-1169) 512 0) (f7 175 81 0 (-14511) (-8879) 765 (-2051)) (f7 (-10321) 175 0 2397 2816 0 (-2281)) (f7 0 0 175 (-419) 0 (-2816) 0) (f7 0 0 (-2641) (-3235) (-2816) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 5632 2816 3235 2641 0 0) (f7 0 2816 (-2560) 419 (-175) 2641 0) (f7 2281 0 (-2816) (-2397) (-15197) (-175) 0) (f7 2051 (-5725) (-23901) (-32605) (-175) (-6819) (-175)) (f7 2304 (-2560) 1169 (-23901) (-15197) (-175) (-2991)) (f7 0 0 (-1647) (-6225) (-175) 2641 0) (f7 0 0 1169 3281 925 0 0)
private def a0 : Fin 7 → ℤ := f7 (-37878) (-37890) (-37855) (-37843) (-37832) (-37820) (-37808)
private def a1 : Fin 7 → ℤ := f7 (-17999) (-17987) (-17996) (-17964) (-18757) (-17941) (-17929)
private def a2 : Fin 7 → ℤ := f7 (-23) (-2416) 0 (-2278) 23 35 47
private def a3 : Fin 7 → ℤ := f7 18045 18057 18049 18080 18092 18104 18115
private def a4 : Fin 7 → ℤ := f7 (-93) (-81) (-70) (-58) (-47) (-35) (-23)
private def a5 : Fin 7 → ℤ := f7 (-47) (-35) (-23) (-12) 0 12 23
private def b0 : Fin 7 → ℤ := f7 1219 1094 965 593 711 0 456
private def b1 : Fin 7 → ℤ := f7 258 129 0 (-125) (-1429) (-380) (-509)
private def b2 : Fin 7 → ℤ := f7 0 (-129) (-258) (-383) (-512) (-637) (-766)
private def b3 : Fin 7 → ℤ := f7 (-1226) (-1355) (-1484) (-1609) (-1738) (-1864) (-1992)
private def b4 : Fin 7 → ℤ := f7 512 383 254 129 0 (-125) (-254)
private def b5 : Fin 7 → ℤ := f7 895 766 637 512 383 258 129
private def a6 : Fin 7 → ℤ := f7 172 114 57 0 (-57) (-114) 585
private def a7 : Fin 7 → ℤ := f7 0 (-57) (-114) (-172) (-229) (-286) 413
private def a8 : Fin 7 → ℤ := f7 (-12) (-23) (-12) (-23) (-35) (-47) (-14359)
private def a9 : Fin 7 → ℤ := f7 0 (-12) 0 (-12) (-23) (-35) (-47)
private def a10 : Fin 7 → ℤ := f7 35 23 12 0 12 0 (-12)
private def a11 : Fin 7 → ℤ := f7 58 47 35 23 12 0 12
private def b6 : Fin 7 → ℤ := f7 21 (-84) (-21) 84 (-21) 168 148
private def b7 : Fin 7 → ℤ := f7 43 (-63) 0 106 0 189 169
private def b8 : Fin 7 → ℤ := f7 2 127 0 127 254 127 253
private def b9 : Fin 7 → ℤ := f7 (-509) (-9222) (-510) (-637) (-510) (-383) (-510)
private def b10 : Fin 7 → ℤ := f7 (-125) (-253) (-125) 2 (-125) 0 (-127)
private def b11 : Fin 7 → ℤ := f7 254 127 0 125 253 380 253
private def a12 : Fin 7 → ℤ := f7 20872 17591 20471 20467 20582 19453 20693
private def a13 : Fin 7 → ℤ := f7 692 175 290 286 401 (-2519) 513
private def a14 : Fin 7 → ℤ := f7 (-5821) (-6589) (-6602) (-6615) (-6579) (-5991) (-5867)
private def a15 : Fin 7 → ℤ := f7 5600 5075 4819 4214 4819 4988 4220
private def a16 : Fin 7 → ℤ := f7 (-9377) (-10145) (-10669) (-13503) (-11181) (-11013) (-10757)
private def a17 : Fin 7 → ℤ := f7 11013 10245 9720 9464 8748 9377 9633
private def b12 : Fin 7 → ℤ := f7 489 (-139) 244 (-384) 0 (-628) (-244)
private def b13 : Fin 7 → ℤ := f7 861 (-12032) 617 (-11) 373 (-255) 128
private def b14 : Fin 7 → ℤ := f7 1514 1012 244 500 0 768 511
private def b15 : Fin 7 → ℤ := f7 (-588) (-332) (-588) (-419) (-675) (-419) (-675)
private def b16 : Fin 7 → ℤ := f7 87 343 (-5639) (-256) 0 256 0
private def b17 : Fin 7 → ℤ := f7 (-169) (-425) (-256) (-512) (-256) (-512) (-343)
private def a18 : Fin 7 → ℤ := f7 (-60702) (-60702) (-60702) (-60702) (-60702) (-60702) (-67835)
private def a19 : Fin 7 → ℤ := f7 8860 6467 2704 8860 8860 6816 5445
private def a20 : Fin 7 → ℤ := f7 51842 41432 51842 51842 51842 42649 49807
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 (-9363) (-499) (-749) (-999) (-836) (-673) (-924)
private def b19 : Fin 7 → ℤ := f7 (-880) (-4364) (-1380) (-2573) (-89) 0 237
private def b20 : Fin 7 → ℤ := f7 (-8716) 87 (-163) (-413) (-2975) (-500) (-337)
private def b21 : Fin 7 → ℤ := f7 675 425 175 337 500 250 0
private def b22 : Fin 7 → ℤ := f7 (-576) 175 (-76) (-326) (-163) 0 (-1251)
private def a23 : Fin 7 → ℤ := f7 768 0 (-768) 1257 489 (-279) (-1047)
private def a24 : Fin 7 → ℤ := f7 768 0 (-768) (-1536) (-1554) (-279) (-1047)
private def a25 : Fin 7 → ℤ := f7 29600 29763 29513 29675 29513 29675 28907
private def a26 : Fin 7 → ℤ := f7 768 0 163 0 163 (-87) 76
private def a27 : Fin 7 → ℤ := f7 (-32381) (-31613) (-31863) (-31700) (-31863) (-31700) (-34004)
private def a28 : Fin 7 → ℤ := f7 5416 3933 4211 4802 3969 4247 4550
private def a29 : Fin 7 → ℤ := f7 195 (-638) (-339) (-36) (-1252) (-953) 0
private def a30 : Fin 7 → ℤ := f7 (-11049) (-1280) 0 419 0 (-1233) (-2513)
private def a31 : Fin 7 → ℤ := f7 (-2903) (-4183) (-5416) (-5835) (-5416) (-4136) (-2856)
private def b23 : Fin 7 → ℤ := f7 2297 733 1534 0 801 (-762) 39
private def b24 : Fin 7 → ℤ := f7 3059 1495 2297 762 1564 0 801
private def b25 : Fin 7 → ℤ := f7 1292 175 1455 1327 1367 0 (-1280)
private def b26 : Fin 7 → ℤ := f7 0 (-1466) (-2647) (-2607) (-2735) (-1455) (-2572)
private def a32 : Fin 7 → ℤ := f7 9193 4084 1024 12 1047 4131 9263
private def a33 : Fin 7 → ℤ := f7 0 12 23 35 47 58 70
private def a34 : Fin 7 → ℤ := f7 (-105) (-93) (-81) (-70) (-58) (-47) (-35)
private def a35 : Fin 7 → ℤ := f7 12 (-87) 35 47 58 70 81
private def b27 : Fin 7 → ℤ := f7 19997 22597 27619 34315 43432 14023 67485
private def b28 : Fin 7 → ℤ := f7 99 0 (-425) (-524) (-995) (-1094) (-1565)
private def b29 : Fin 7 → ℤ := f7 (-367) (-465) (-890) (-989) (-1460) (-1559) (-2031)
private def b30 : Fin 7 → ℤ := f7 2653 2554 2083 1984 1513 1094 (-1047)
private def a36 : Fin 7 → ℤ := f7 596 1391 0 771 541 1437 1207
private def a37 : Fin 7 → ℤ := f7 (-2231) (-1460) (-2851) (-2080) (-2287) (-1391) (-1620)
private def a38 : Fin 7 → ℤ := f7 849 620 230 0 253 689 1460
private def b31 : Fin 7 → ℤ := f7 (-12) 509 0 (-657) 0 265 12
private def b32 : Fin 7 → ℤ := f7 (-148) 509 (-148) (-657) (-137) 265 (-137)
private def b33 : Fin 7 → ℤ := f7 244 646 (-12) (-265) 0 657 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a33 (xIdx s) + b28 (yIdx s)
  | 6 => a18 (xIdx s) + a25 (xIdx s) + b18 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a6 (xIdx s) + b1 (yIdx s) + b6 (yIdx s)
  | 10 => a30 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b31 (yIdx s)
  | 13 => m2 s + a19 (xIdx s) + a23 (xIdx s) + b19 (yIdx s)
  | 14 => a2 (xIdx s) + a9 (xIdx s) + a32 (xIdx s) + b2 (yIdx s) + b9 (yIdx s) + b27 (yIdx s)
  | 15 => m4 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 21 => m10 s + a28 (xIdx s) + b23 (yIdx s)
  | 22 => m12 s
  | 24 => a34 (xIdx s) + b29 (yIdx s)
  | 25 => a37 (xIdx s) + b32 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 27 => m3 s + a16 (xIdx s) + a20 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b20 (yIdx s)
  | 31 => m5 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => a4 (xIdx s) + a10 (xIdx s) + a31 (xIdx s) + b4 (yIdx s) + b10 (yIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a21 (xIdx s) + a26 (xIdx s) + a35 (xIdx s) + b21 (yIdx s) + b30 (yIdx s)
  | 37 => m9 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a38 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b33 (yIdx s)
  | 43 => m11 s + a17 (xIdx s) + a29 (xIdx s) + b17 (yIdx s) + b24 (yIdx s)
  | 45 => m13 s
  | 48 => a22 (xIdx s) + a27 (xIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 20 && s.val != 36 && s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 83 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 67 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 192 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -3072 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 223 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 55160 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 30 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 31546 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, 4, fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 2 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -37803 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, 6, fun _ => 0), (26, a7, 0, fun s => 17 * s ^ 2), (2, a8, (-2), fun _ => 0), (14, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 12 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 32 * s ^ 2), (7, a14, 2, fun s => 128 * s ^ 2), (3, a15, 2, fun _ => 0), (27, a16, 0, fun _ => 0), (43, a17, 0, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 19454 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 2, fun _ => 0), (13, a19, 0, fun _ => 0), (27, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a23, 6, fun _ => 0), (27, a24, 0, fun _ => 0), (6, a25, (-4), fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun s => 192 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a28, 0, fun _ => 0), (43, a29, 0, fun s => 81 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 320 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 27 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, 0, fun s => 256 * s ^ 2), (4, a33, 4, fun _ => 0), (24, a34, 0, fun _ => 0), (34, a35, 0, fun s => 128 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 384 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, 10, fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 2 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, 6, fun _ => 0), (26, b7, 0, fun s => 5 * s ^ 2), (2, b8, 4, fun _ => 0), (14, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 31 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 12 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 32 * s ^ 2), (7, b14, 0, fun s => 128 * s ^ 2), (3, b15, 6, fun _ => 0), (27, b16, 0, fun _ => 0), (43, b17, 0, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 0, fun _ => 0), (13, b19, 0, fun _ => 0), (27, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun s => 62 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 119 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 320 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1829 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 8, fun s => 256 * s ^ 2), (4, b28, (-4), fun _ => 0), (24, b29, 0, fun _ => 0), (34, b30, 0, fun s => 128 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 18973 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b31, 0, fun _ => 0), (25, b32, 0, fun _ => 0), (38, b33, 0, fun s => 384 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 510 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 3408105 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 3829266 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 20) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7237371 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 83 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 67 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -3072 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 223 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 55160 := by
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
  have h2d_22 : (m10 (q 21) + m11 (q 43)) - 30 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 31546 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (2 * Sx q 3 ^ 2) ≤ -37803 := by
    convert chainVal_zero_le_dpList xq sx0 (-37803) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_20, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) - (17 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx1 12 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_20, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3) + a16 (xq 27) + a17 (xq 43)) - (32 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ 19454 := by
    convert chainVal_zero_le_dpList xq sx2 19454 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a23 (xq 13) + a24 (xq 27) + a25 (xq 6) + a26 (xq 34) + a27 (xq 48)) - (192 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a28 (xq 21) + a29 (xq 43) + a30 (xq 10) + a31 (xq 32)) - (81 * Sx q 22 ^ 2 + 320 * Sx q 11 ^ 2) ≤ 27 := by
    convert chainVal_zero_le_dpList xq sx5 27 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 24) + a35 (xq 34)) - (256 * Sx q 15 ^ 2 + 128 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (32 * Sy q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy0 2 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_20, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) - (5 * Sy q 9 ^ 2 + 31 * Sy q 3 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy1 12 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_20, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3) + b16 (yq 27) + b17 (yq 43)) - (32 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 27) + b21 (yq 34) + b22 (yq 48)) - (62 * Sy q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy3 3 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (119 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2) ≤ 1829 := by
    convert chainVal_zero_le_dpList yq sy5 1829 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 4) + b29 (yq 24) + b30 (yq 34)) - (256 * Sy q 15 ^ 2 + 128 * Sy q 5 ^ 2) ≤ 18973 := by
    convert chainVal_zero_le_dpList yq sy6 18973 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b31 (yq 12) + b32 (yq 25) + b33 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 510 := by
    convert chainVal_zero_le_dpList yq sy7 510 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_20, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_20, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 21) + m11 (q 43)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 14) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3) + a16 (xq 27) + a17 (xq 43)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 27) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 13) + a24 (xq 27) + a25 (xq 6) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 21) + a29 (xq 43) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 24) + a35 (xq 34)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 14) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3) + b16 (yq 27) + b17 (yq 43)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 27) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 4) + b29 (yq 24) + b30 (yq 34)) + (b31 (yq 12) + b32 (yq 25) + b33 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a8 (xq 2) + b0 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a33 (xq 4) + b28 (yq 4)) + 0 + (a18 (xq 6) + a25 (xq 6) + b18 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a6 (xq 8) + b1 (yq 8) + b6 (yq 8)) + 0 + (a30 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b31 (yq 12)) + (m2 (q 13) + a19 (xq 13) + a23 (xq 13) + b19 (yq 13)) + (a2 (xq 14) + a9 (xq 14) + a32 (xq 14) + b2 (yq 14) + b9 (yq 14) + b27 (yq 14)) + (m4 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + (m10 (q 21) + a28 (xq 21) + b23 (yq 21)) + (m12 (q 22)) + 0 + (a34 (xq 24) + b29 (yq 24)) + (a37 (xq 25) + b32 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + (m3 (q 27) + a16 (xq 27) + a20 (xq 27) + a24 (xq 27) + b16 (yq 27) + b20 (yq 27)) + 0 + 0 + 0 + (m5 (q 31) + a13 (xq 31) + b13 (yq 31)) + (a4 (xq 32) + a10 (xq 32) + a31 (xq 32) + b4 (yq 32) + b10 (yq 32) + b26 (yq 32)) + (m7 (q 33)) + (a21 (xq 34) + a26 (xq 34) + a35 (xq 34) + b21 (yq 34) + b30 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a38 (xq 38) + b5 (yq 38) + b11 (yq 38) + b33 (yq 38)) + 0 + 0 + 0 + 0 + (m11 (q 43) + a17 (xq 43) + a29 (xq 43) + b17 (yq 43) + b24 (yq 43)) + 0 + (m13 (q 45)) + 0 + 0 + (a22 (xq 48) + a27 (xq 48) + b22 (yq 48)) = _; abel
  have hbud : (83 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 192 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 223 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 30 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 3 ^ 2 + 17 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2 + 32 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 192 * Sx q 7 ^ 2 + 81 * Sx q 22 ^ 2 + 320 * Sx q 11 ^ 2 + 256 * Sx q 15 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 32 * Sy q 3 ^ 2 + 5 * Sy q 9 ^ 2 + 31 * Sy q 3 ^ 2 + 32 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 62 * Sy q 7 ^ 2 + 119 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2 + 256 * Sy q 15 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 3584 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_5, hcy_6, hcy_7]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-36723) (-30579) 1 (-21077) (-52162) 0 0) (f7 4441 1 128000 0 267904 (-27839) 0) (f7 0 1 (-29269) 271232 (-29511) 274560 244608) (f7 17504 (-24571) 463104 0 (-9651) 1 33179) (f7 (-36723) 327808 (-36723) 29412 (-21237) (-14769) 0) (f7 467712 (-36723) (-14211) 1 314496 (-36723) 472320) (f7 (-36723) 47531 284544 (-1561) (-36723) 518400 (-23391))
private def V : Fin 49 → ℤ := f49 (f7 0 204769 152009 137132 152705 0 0) (f7 0 120977 81411 70379 81607 121593 0) (f7 151201 81411 49267 42995 49267 81803 153825) (f7 135713 69627 42995 36723 42995 70719 137593) (f7 150793 81275 49267 42995 49267 81667 154617) (f7 0 0 81471 70019 81667 121233 0) (f7 0 0 151637 135729 152333 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 367 367 367 367 0 0) (f7 0 367 367 367 367 367 0) (f7 367 367 367 367 367 367 367) (f7 367 367 367 367 367 367 367) (f7 367 367 367 367 367 367 367) (f7 0 0 367 367 367 367 0) (f7 0 0 367 367 367 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 1243 829 414 829 0 0) (f7 0 2486 (-414) 0 1127 2486 0) (f7 667 (-414) (-829) (-18454) 829 2900 4972) (f7 1081 0 (-414) 0 1243 3314 6215) (f7 1495 1243 829 1243 2486 713 7458) (f7 0 0 2900 3314 4557 6629 0) (f7 0 0 4557 6215 7458 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-20956) (-9523) (-9775) (-9361) 0 0) (f7 0 (-7866) (-10766) (-10351) (-9108) (-7704) 0) (f7 (-9523) (-10766) (-11180) (-10766) (-9523) (-7451) (-5218)) (f7 (-9108) (-10351) (-10766) (-10351) (-9108) (-7037) (-4137)) (f7 (-8694) (-9108) (-9523) (-28136) (-19944) (-9476) (-2894)) (f7 0 0 (-11066) (-7866) (-6623) (-7584) 0) (f7 0 0 (-6208) (-5794) (-7934) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 2136 0 (-712) 0 0 0) (f7 0 1424 (-712) (-1424) (-712) 0 0) (f7 5696 (-10250) (-33002) (-712) (-32306) (-712) 0) (f7 7832 4272 (-43674) 0 (-42978) (-1424) (-712)) (f7 11392 7832 4272 (-41527) 0 (-712) 0) (f7 0 0 7832 4272 2136 1424 0) (f7 0 0 1164 7832 1164 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 2848 712 0 712 0 0) (f7 0 (-458) (-15788) (-26368) (-15288) 712 0) (f7 6408 2848 712 0 (-712) 0 712) (f7 8544 4984 2848 712 0 (-712) 0) (f7 12104 (-28670) (-51558) (-66898) 712 0 712) (f7 0 0 8544 4984 2848 2136 0) (f7 0 0 12104 8544 6408 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 8267 5037 7466 5037 0 0) (f7 0 (-568) (-16992) (-23542) 990 180 0) (f7 12952 (-22880) (-46725) 990 (-1439) (-21908) (-1439)) (f7 8905 (-28137) (-57495) (-68805) (-2248) (-3058) (-2248)) (f7 6476 2429 0 (-810) (-1619) (-20980) (-1439)) (f7 0 0 (-810) (-25341) (-810) (-1619) 0) (f7 0 0 0 (-810) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 17989 0 (-2706) 5847 0 0) (f7 0 242 (-16182) (-22733) 1799 990 0) (f7 13762 9714 5847 (-57226) (-45220) (-1439) (-629)) (f7 9714 5667 3238 (-67996) (-55989) (-2248) (-1439)) (f7 7286 (-21142) 810 0 (-629) (-1439) (-629)) (f7 0 0 0 (-810) 0 (-629) 0) (f7 0 0 810 0 810 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-302) (-2048) 0 (-19756) 0 0) (f7 0 (-2350) (-302) 1490 (-498) (-9380) 0) (f7 (-18252) (-302) 1746 (-3358) 738 (-694) 1354) (f7 (-13132) 1746 0 0 3146 1098 (-694)) (f7 (-17844) (-166) 738 (-950) 1098 (-558) 1354) (f7 0 0 (-362) 722 (-558) (-2606) 0) (f7 0 0 (-645) 1403 (-2606) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 4654 (-2840) (-1403) 645 0 0) (f7 0 2606 558 (-722) 362 2214 0) (f7 (-2032) 558 (-7618) 950 (-7618) 166 2214) (f7 694 (-1098) (-14786) (-21954) (-14786) (-2190) 302) (f7 (-1624) 694 (-7618) (-14786) (-7618) 302 2350) (f7 0 0 498 (-1490) 302 2350 0) (f7 0 0 (-2468) 0 2048 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 2500 196 348 0 0 0) (f7 0 (-4426) 2500 2652 2304 4412 0) (f7 196 2500 4608 6912 4412 2108 (-196)) (f7 2500 4804 6912 4608 2304 3042 (-10162)) (f7 (-12482) 2636 4608 2304 4548 2244 (-60)) (f7 0 0 2440 3082 2244 (-60) 0) (f7 0 0 136 778 3082 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 4026 1722 4026 4668 0 0) (f7 0 4864 2560 1722 2364 4472 0) (f7 4864 2560 256 2500 (-7152) 2168 4472) (f7 4066 1762 2500 196 (-2108) 0 2304) (f7 5000 2696 196 (-2108) 196 2304 4608) (f7 0 0 2500 196 2304 4608 0) (f7 0 0 4804 4456 4608 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-42996) 0 0 0) (f7 0 0 (-43928) 0 0 0 0) (f7 0 (-14341) 0 0 (-33217) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-21819) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-67956) 0 0 0 0) (f7 0 0 0 (-66840) (-56508) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 2680 (-8398) (-1008) 316 0 0) (f7 0 (-136) 2680 1808 3132 (-1790) 0) (f7 (-7590) 2680 (-888) (-6520) (-888) 2288 (-528)) (f7 1248 4064 2816 5632 7920 1468 (-632)) (f7 (-7182) 2816 0 (-6520) 5240 2424 (-392)) (f7 0 0 2816 2168 2424 (-392) 0) (f7 0 0 0 787 (-392) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 3208 392 (-787) 0 0 0) (f7 0 392 (-2424) (-2168) (-2816) 0 0) (f7 392 (-4970) (-17754) (-2816) 0 (-2816) 0) (f7 632 (-8162) (-26458) (-35162) (-26458) (-9254) (-1248)) (f7 528 (-2288) (-17754) (-2816) (-17754) (-5226) 136) (f7 0 0 (-5030) (-1808) (-2680) 136 0) (f7 0 0 (-316) 1008 136 0 0)
private def a0 : Fin 7 → ℤ := f7 (-2048) (-2304) (-2048) (-1280) 0 1792 4096
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-13925)
private def a2 : Fin 7 → ℤ := f7 0 0 (-538) 0 (-1045) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 (-1045) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 12626 9771 4552 3941 3856 256 2456
private def b1 : Fin 7 → ℤ := f7 (-7539) 6707 6154 6115 6075 5615 5575
private def b2 : Fin 7 → ℤ := f7 (-9163) (-9419) (-9837) (-9795) (-11575) (-10295) (-10439)
private def b3 : Fin 7 → ℤ := f7 0 (-256) (-512) (-694) (-888) (-1132) (-1388)
private def b4 : Fin 7 → ℤ := f7 1132 876 620 500 244 0 (-194)
private def b5 : Fin 7 → ℤ := f7 764 508 376 132 (-124) (-244) (-500)
private def b6 : Fin 7 → ℤ := f7 632 376 120 0 (-256) (-376) (-632)
private def a7 : Fin 7 → ℤ := f7 121 (-120) 0 241 0 120 (-4277)
private def a8 : Fin 7 → ℤ := f7 15 (-226) (-106) 135 (-106) 14 (-2563)
private def a9 : Fin 7 → ℤ := f7 (-34879) (-35022) (-34607) (-34863) (-34607) (-34662) (-34607)
private def a10 : Fin 7 → ℤ := f7 0 (-16) 0 256 0 256 240
private def a11 : Fin 7 → ℤ := f7 34095 34111 34367 34111 34367 34351 34367
private def a12 : Fin 7 → ℤ := f7 (-272) (-16) (-272) (-16) 0 (-16) 240
private def a13 : Fin 7 → ℤ := f7 (-512) (-256) (-512) (-256) (-512) (-256) 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 (-648) 0 0
private def a14 : Fin 7 → ℤ := f7 (-6882) (-7055) (-858) (-2376) (-1650) (-4896) (-1473)
private def a15 : Fin 7 → ℤ := f7 2507 (-3513) 2684 1166 1892 0 2070
private def a16 : Fin 7 → ℤ := f7 307 (-325) (-485) (-1117) (-861) 35 1032
private def a17 : Fin 7 → ℤ := f7 2150 1894 1638 1518 1774 1834 1267
private def a18 : Fin 7 → ℤ := f7 309 0 (-291) (-565) (-4207) (-445) (-575)
private def a19 : Fin 7 → ℤ := f7 (-1329) (-1512) (-1768) (-4949) (-2614) (-8666) (-1828)
private def b14 : Fin 7 → ℤ := f7 36104 35126 35436 34458 34740 33762 34072
private def b15 : Fin 7 → ℤ := f7 (-3781) 1364 1673 696 977 0 309
private def b16 : Fin 7 → ℤ := f7 507 (-1114) (-1877) (-1810) (-2573) (-1805) (-1525)
private def b17 : Fin 7 → ℤ := f7 (-148) 108 (-148) (-228) (-256) (-284) (-369)
private def b18 : Fin 7 → ℤ := f7 (-4244) (-1940) (-2196) (-5120) (-2304) (-2358) (-2412)
private def b19 : Fin 7 → ℤ := f7 2196 1940 2088 (-839) 2088 1832 1752
private def a20 : Fin 7 → ℤ := f7 (-29286) (-20329) (-20489) (-20329) (-20329) (-20329) (-20329)
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 20329 7969 16757 13712 20329 20329 16681
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-9774) (-1922) (-1928) (-1934) (-1928) (-1922) (-1928)
private def b21 : Fin 7 → ℤ := f7 1922 (-2176) 1934 897 1922 0 1934
private def b22 : Fin 7 → ℤ := f7 (-18) (-12) (-4750) (-24) (-4654) (-12) (-18)
private def b23 : Fin 7 → ℤ := f7 12 6 0 6 12 6 0
private def b24 : Fin 7 → ℤ := f7 (-7276) 0 (-6) (-12) (-6) 0 (-18)
private def a25 : Fin 7 → ℤ := f7 15557 14941 15109 15029 14317 13877 14765
private def a26 : Fin 7 → ℤ := f7 0 (-712) (-792) (-624) (-1240) (-13691) (-792)
private def a27 : Fin 7 → ℤ := f7 24 0 (-36) (-60) (-60) (-60) (-828)
private def a28 : Fin 7 → ℤ := f7 876 108 84 84 84 48 24
private def a29 : Fin 7 → ℤ := f7 (-8412) 36 0 (-24) (-24) (-24) (-5400)
private def b25 : Fin 7 → ℤ := f7 1424 1026 740 342 56 (-342) (-628)
private def b26 : Fin 7 → ℤ := f7 2052 1766 1368 1082 684 398 0
private def b27 : Fin 7 → ℤ := f7 (-718) (-724) (-914) (-1104) (-1110) (-1116) (-1794)
private def b28 : Fin 7 → ℤ := f7 202 12 (-178) (-184) (-190) (-380) (-570)
private def b29 : Fin 7 → ℤ := f7 (-190) 380 190 0 (-6) (-12) (-582)
private def a30 : Fin 7 → ℤ := f7 220 (-463) 274 (-55) 682 0 737
private def a31 : Fin 7 → ℤ := f7 (-34) (-7415) 374 (-309) 428 99 836
private def a32 : Fin 7 → ℤ := f7 (-11209) (-1416) (-136) 256 0 (-1056) (-2336)
private def a33 : Fin 7 → ℤ := f7 1280 0 (-1056) (-1312) (-920) 360 1640
private def b30 : Fin 7 → ℤ := f7 1261 0 508 (-753) (-188) (-1449) (-1363)
private def b31 : Fin 7 → ℤ := f7 1449 (-753) 696 (-565) 0 (-1261) (-753)
private def b32 : Fin 7 → ℤ := f7 (-33441) (-24315) (-23035) (-23395) (-23231) (-24707) (-35321)
private def b33 : Fin 7 → ℤ := f7 25480 23672 22724 22888 22528 23808 24864
private def a34 : Fin 7 → ℤ := f7 10088 5172 2304 0 2712 (-9370) 11312
private def a35 : Fin 7 → ℤ := f7 16679 16883 17087 17291 17223 17699 17903
private def a36 : Fin 7 → ℤ := f7 (-27059) (-26855) (-26651) (-26447) (-26243) (-26039) (-25835)
private def a37 : Fin 7 → ℤ := f7 9157 9361 9565 9541 9973 9137 10381
private def b34 : Fin 7 → ℤ := f7 (-7392) (-14072) 0 6820 (-15520) 26552 39464
private def b35 : Fin 7 → ℤ := f7 9112 8764 8416 8420 8072 7672 7272
private def b36 : Fin 7 → ℤ := f7 688 340 (-8) (-4) (-352) (-752) (-1152)
private def b37 : Fin 7 → ℤ := f7 1496 (-416) 696 348 0 4 (-344)
private def a38 : Fin 7 → ℤ := f7 (-11082) 1271 332 793 863 1631 1700
private def a39 : Fin 7 → ℤ := f7 (-973) 0 (-939) (-477) (-1621) 360 429
private def a40 : Fin 7 → ℤ := f7 (-1223) (-1153) (-1887) (-1631) (-1479) (-793) (-332)
private def b38 : Fin 7 → ℤ := f7 632 939 0 (-291) 0 307 (-632)
private def b39 : Fin 7 → ℤ := f7 0 291 (-648) (-939) (-632) (-325) (-1264)
private def b40 : Fin 7 → ℤ := f7 325 616 325 (-613) (-307) 0 (-291)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a35 (xIdx s) + b35 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a20 (xIdx s) + a27 (xIdx s) + b20 (yIdx s) + b27 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => a32 (xIdx s) + b32 (yIdx s)
  | 12 => a38 (xIdx s) + b38 (yIdx s)
  | 13 => m3 s + a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 14 => a3 (xIdx s) + a11 (xIdx s) + a34 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b34 (yIdx s)
  | 15 => m5 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 21 => m11 s + a30 (xIdx s) + b30 (yIdx s)
  | 22 => m13 s
  | 24 => a36 (xIdx s) + b36 (yIdx s)
  | 25 => a39 (xIdx s) + b39 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m4 s + a18 (xIdx s) + a22 (xIdx s) + a26 (xIdx s) + b18 (yIdx s) + b22 (yIdx s) + b26 (yIdx s)
  | 31 => m6 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a33 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b33 (yIdx s)
  | 33 => m8 s
  | 34 => a23 (xIdx s) + a28 (xIdx s) + a37 (xIdx s) + b23 (yIdx s) + b28 (yIdx s) + b37 (yIdx s)
  | 37 => m10 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a40 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b40 (yIdx s)
  | 43 => m12 s + a19 (xIdx s) + a31 (xIdx s) + b19 (yIdx s) + b31 (yIdx s)
  | 45 => m14 s
  | 48 => a24 (xIdx s) + a29 (xIdx s) + b24 (yIdx s) + b29 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 36 && s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 5 && s.val == 12)) && (!(i.val == 5 && s.val == 20)) && (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 0 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 367 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 103 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ -8648 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 178 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -712 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 202 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -2211 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 4804 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun s => 64 * s ^ 2), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -2304 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 6, fun _ => 0), (26, a8, 0, fun s => 3 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 64 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 28 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 53 * s ^ 2), (7, a16, 2, fun s => 128 * s ^ 2), (3, a17, 2, fun _ => 0), (27, a18, 0, fun _ => 0), (43, a19, 0, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 21 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, 2, fun _ => 0), (13, a21, 0, fun _ => 0), (27, a22, 0, fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a25, 6, fun _ => 0), (27, a26, 0, fun s => 14 * s ^ 2), (6, a27, (-4), fun _ => 0), (34, a28, 0, fun _ => 0), (48, a29, 0, fun s => 192 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 15053 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a30, 0, fun _ => 0), (43, a31, 0, fun s => 149 * s ^ 2), (10, a32, 0, fun _ => 0), (32, a33, 0, fun s => 320 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 7 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a34, 0, fun s => 256 * s ^ 2), (4, a35, 4, fun _ => 0), (24, a36, 0, fun _ => 0), (34, a37, 0, fun s => 128 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1689 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a38, 0, fun _ => 0), (25, a39, 0, fun _ => 0), (38, a40, 0, fun s => 384 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun s => 64 * s ^ 2), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 6, fun _ => 0), (26, b8, 0, fun _ => 0), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 53 * s ^ 2), (7, b16, 0, fun s => 128 * s ^ 2), (3, b17, 6, fun _ => 0), (27, b18, 0, fun _ => 0), (43, b19, 0, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 33236 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, 0, fun _ => 0), (13, b21, 0, fun _ => 0), (27, b22, 0, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 1 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 2 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b25, (-6), fun _ => 0), (27, b26, 0, fun s => 14 * s ^ 2), (6, b27, 6, fun _ => 0), (34, b28, 0, fun _ => 0), (48, b29, 0, fun s => 47 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b30, 0, fun _ => 0), (43, b31, 0, fun s => 193 * s ^ 2), (10, b32, 0, fun _ => 0), (32, b33, 0, fun s => 320 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 2 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b34, 8, fun s => 256 * s ^ 2), (4, b35, (-4), fun _ => 0), (24, b36, 0, fun _ => 0), (34, b37, 0, fun s => 128 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b38, 0, fun _ => 0), (25, b39, 0, fun _ => 0), (38, b40, 0, fun s => 384 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 3609871 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 3672686 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_5_12 : q 5 ≠ 12) (hne_5_20 : q 5 ≠ 20) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 5 && (q i).val == 12)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 12) = false := beq_false_of_ne (fun e => hne_5_12 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 5 && (q i).val == 20)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 20) = false := beq_false_of_ne (fun e => hne_5_20 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 1)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 1) = false := beq_false_of_ne (fun e => hne_43_1 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 43 && (q i).val == 28)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 28) = false := beq_false_of_ne (fun e => hne_43_28 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7282557 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 367 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 103 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -8648 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 178 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -712 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 202 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -2211 := by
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
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 4804 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 0 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (64 * Sx q 6 ^ 2) ≤ -2304 := by
    convert chainVal_zero_le_dpList xq sx0 (-2304) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (3 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2) ≤ 28 := by
    convert chainVal_zero_le_dpList xq sx1 28 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) - (53 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ 21 := by
    convert chainVal_zero_le_dpList xq sx2 21 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) - (14 * Sx q 14 ^ 2 + 192 * Sx q 7 ^ 2) ≤ 15053 := by
    convert chainVal_zero_le_dpList xq sx4 15053 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) - (149 * Sx q 22 ^ 2 + 320 * Sx q 11 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx5 7 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a34 (xq 14) + a35 (xq 4) + a36 (xq 24) + a37 (xq 34)) - (256 * Sx q 15 ^ 2 + 128 * Sx q 5 ^ 2) ≤ 1689 := by
    convert chainVal_zero_le_dpList xq sx6 1689 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a38 (xq 12) + a39 (xq 25) + a40 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (64 * Sy q 6 ^ 2 + 64 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) - (53 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 33236 := by
    convert chainVal_zero_le_dpList yq sy2 33236 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (1 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy3 2 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_4 : (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) - (14 * Sy q 14 ^ 2 + 47 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_5 : (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) - (193 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy5 2 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b34 (yq 14) + b35 (yq 4) + b36 (yq 24) + b37 (yq 34)) - (256 * Sy q 15 ^ 2 + 128 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b38 (yq 12) + b39 (yq 25) + b40 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy7 1 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_41, Xf_5, Xf_7, Yf_36, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) + (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) + (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) + (a34 (xq 14) + a35 (xq 4) + a36 (xq 24) + a37 (xq 34)) + (a38 (xq 12) + a39 (xq 25) + a40 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) + (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) + (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) + (b34 (yq 14) + b35 (yq 4) + b36 (yq 24) + b37 (yq 34)) + (b38 (yq 12) + b39 (yq 25) + b40 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a35 (xq 4) + b35 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a20 (xq 6) + a27 (xq 6) + b20 (yq 6) + b27 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (a32 (xq 10) + b32 (yq 10)) + 0 + (a38 (xq 12) + b38 (yq 12)) + (m3 (q 13) + a21 (xq 13) + a25 (xq 13) + b21 (yq 13) + b25 (yq 13)) + (a3 (xq 14) + a11 (xq 14) + a34 (xq 14) + b3 (yq 14) + b11 (yq 14) + b34 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a30 (xq 21) + b30 (yq 21)) + (m13 (q 22)) + 0 + (a36 (xq 24) + b36 (yq 24)) + (a39 (xq 25) + b39 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a22 (xq 27) + a26 (xq 27) + b18 (yq 27) + b22 (yq 27) + b26 (yq 27)) + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a33 (xq 32) + b5 (yq 32) + b12 (yq 32) + b33 (yq 32)) + (m8 (q 33)) + (a23 (xq 34) + a28 (xq 34) + a37 (xq 34) + b23 (yq 34) + b28 (yq 34) + b37 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a40 (xq 38) + b6 (yq 38) + b13 (yq 38) + b40 (yq 38)) + 0 + 0 + 0 + 0 + (m12 (q 43) + a19 (xq 43) + a31 (xq 43) + b19 (yq 43) + b31 (yq 43)) + 0 + (m14 (q 45)) + 0 + 0 + (a24 (xq 48) + a29 (xq 48) + b24 (yq 48) + b29 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 103 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 178 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 202 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 64 * Sx q 6 ^ 2 + 3 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2 + 53 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 14 * Sx q 14 ^ 2 + 192 * Sx q 7 ^ 2 + 149 * Sx q 22 ^ 2 + 320 * Sx q 11 ^ 2 + 256 * Sx q 15 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 64 * Sy q 6 ^ 2 + 64 * Sy q 3 ^ 2 + 53 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 1 * Sy q 7 ^ 2 + 14 * Sy q 14 ^ 2 + 47 * Sy q 7 ^ 2 + 193 * Sy q 22 ^ 2 + 320 * Sy q 11 ^ 2 + 256 * Sy q 15 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 3328 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L7

namespace L8
private def U : Fin 49 → ℤ := f49 (f7 (-10940) (-9404) (-8805) 0 0 1 1) (f7 (-772) 1 40000 (-8703) 66976 (-8234) 0) (f7 1 1 (-8734) 67808 (-7453) 68640 61152) (f7 1960 (-8123) 115776 (-8489) (-4127) 0 11130) (f7 (-10940) 81952 (-10940) 5547 1 (-5825) (-15376)) (f7 116928 (-10940) (-5825) (-2974) 78624 (-10940) 118080) (f7 (-10940) 2414 71136 (-2158) (-10940) 129600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 53405 39843 36095 39790 0 0) (f7 0 32296 22152 19260 22108 32287 0) (f7 40103 22206 14076 12508 14076 22114 40140) (f7 36198 19260 12508 10940 12508 19260 36107) (f7 40165 22206 14076 12508 14076 22114 40459) (f7 0 32302 22212 19278 22167 32258 0) (f7 0 0 0 36226 40733 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 274 (-302) (-750) (-1070) 0 0) (f7 0 210 (-366) (-814) (-1134) (-1326) 0) (f7 978 274 (-302) (-750) (-1070) (-1262) (-1326)) (f7 1170 466 (-110) (-558) (-878) (-1070) (-1134)) (f7 1490 786 210 (-238) (-558) (-750) (-814)) (f7 0 1234 658 210 (-110) (-302) 0) (f7 0 0 0 786 466 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-3036) 0 57 115 0 0) (f7 0 344 (-172) (-115) 57 344 0) (f7 0 (-172) (-230) (-4705) 0 287 (-373)) (f7 57 (-115) (-4668) (-6657) 57 344 139) (f7 115 57 0 (-4641) (-2468) 517 (-628)) (f7 0 344 287 (-848) 517 380 0) (f7 0 0 0 631 (-770) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-57) 0 57 0 0) (f7 0 287 (-230) (-172) 0 287 0) (f7 (-57) (-230) (-287) (-230) (-57) 230 631) (f7 0 (-172) (-230) (-172) (-4726) 287 689) (f7 57 0 (-57) 0 172 84 861) (f7 0 287 230 287 (-239) 746 0) (f7 0 0 0 689 (-1013) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 768 192 0 192 0 0) (f7 0 576 0 (-192) 0 192 0) (f7 (-21) (-2070) (-8086) (-10451) (-8131) 0 (-192)) (f7 2304 (-3349) (-10743) (-13107) (-10788) (-192) (-384)) (f7 140 2304 1344 768 192 0 (-192)) (f7 0 3264 (-3200) 1344 768 576 0) (f7 0 0 0 2304 1728 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 960 384 (-1637) 0 0 0) (f7 0 (-359) 192 0 (-192) 0 0) (f7 1920 960 384 (-192) (-13967) (-192) 0) (f7 2496 (-8801) 576 0 (-16624) (-384) (-192)) (f7 3456 2112 1152 (-17413) 0 (-192) 0) (f7 0 3072 (-4058) 1152 576 384 0) (f7 0 0 0 (-769) 56 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 2292 1563 1042 729 0 0) (f7 0 557 1042 521 (-3607) 104 0) (f7 736 (-4564) (-10414) 208 (-10787) (-208) (-104)) (f7 312 (-5947) 417 104 (-13548) (-313) (-208)) (f7 992 625 313 0 (-104) (-208) (-104)) (f7 0 521 (-3369) 104 0 104 0) (f7 0 0 0 208 313 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 1224 1667 1146 833 0 0) (f7 0 1875 (-4474) 625 (-4802) 208 0) (f7 2083 (-4807) (-10310) (-13726) (-10683) (-4829) 0) (f7 1563 (-6190) (-13071) (-16487) (-104) (-208) (-104)) (f7 1250 (-4488) 417 (-13408) 0 (-104) 0) (f7 0 625 313 208 104 208 0) (f7 0 0 0 313 417 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-10975) (-351) 161 (-5136) 0 0) (f7 0 (-2826) (-458) 12 (-414) (-926) 0) (f7 (-6) (-512) 0 (-1182) 0 (-420) (-932)) (f7 (-4136) (-6) 506 1024 354 (-158) (-670)) (f7 (-5511) (-512) (-6) 336 0 (-420) (-932)) (f7 0 (-418) (-518) (-176) (-473) (-2788) 0) (f7 0 0 0 (-4164) (-985) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-3899) 985 688 (-364) 0 0) (f7 0 932 473 176 518 418 0) (f7 932 420 0 (-3322) (-1530) 512 1024) (f7 670 158 (-3322) (-5114) (-512) 6 518) (f7 932 420 0 (-512) 0 512 6) (f7 0 926 414 (-12) 458 970 0) (f7 0 0 0 (-161) 351 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-10591) (-5189) (-4161) (-5136) 0 0) (f7 0 (-3082) (-1098) (-522) (-1054) (-1428) 0) (f7 (-5449) (-1152) (-576) 0 (-576) (-1060) (-541)) (f7 (-1152) (-576) 0 (-3486) (-1152) (-576) (-4173)) (f7 (-576) (-1152) (-582) (-6) (-582) (-1060) (-5805)) (f7 0 (-1728) (-1158) (-582) (-1113) (-1636) 0) (f7 0 0 0 (-1158) (-6080) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-2235) 1689 1158 1734 0 0) (f7 0 1636 1113 582 1158 1728 0) (f7 603 1060 582 6 (-1274) 1152 566) (f7 1020 576 1152 576 0 518 1152) (f7 541 1060 576 (-3194) 576 1152 1728) (f7 0 1428 1054 522 1098 1674 0) (f7 0 0 0 1098 1674 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 36 0 125 250 0 0) (f7 0 (-89) 36 (-4517) 125 0 0) (f7 (-89) 36 (-89) (-125) 0 125 250) (f7 (-125) 0 (-10546) 0 (-125) 0 (-125)) (f7 0 (-125) 0 125 0 (-125) (-250)) (f7 0 0 11 0 (-125) 0 0) (f7 0 0 0 11 (-114) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 125 114 (-11) 114 0 0) (f7 0 0 125 0 (-11) 0 0) (f7 250 125 0 (-125) 0 125 0) (f7 (-125) 0 125 0 125 0 125) (f7 (-250) (-125) 0 125 89 (-36) 89) (f7 0 0 (-125) 0 (-6371) 89 0) (f7 0 0 0 (-125) 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-6593) 768 64 (-1906) 0 0) (f7 0 147 851 768 896 192 0) (f7 147 851 0 2697 0 896 192) (f7 (-1290) 768 (-1408) (-2816) (-1408) 1048 (-1200)) (f7 (-2282) 881 1585 (-1408) 0 890 186) (f7 0 177 881 944 836 186 0) (f7 0 0 0 240 132 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 518 (-132) (-240) (-177) 0 0) (f7 0 (-186) (-836) (-2125) (-881) (-177) 0) (f7 (-186) (-890) (-4429) (-6605) (-4429) (-1236) (-542)) (f7 (-344) (-1048) (-6605) (-8781) (-6605) (-2125) (-64)) (f7 (-192) (-896) (-1993) (-2697) (-4429) (-1236) (-147)) (f7 0 (-192) (-1289) (-1993) (-1289) (-147) 0) (f7 0 0 0 (-64) (-768) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 (-9) (-786) 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 (-2414) 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 (-180) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-64)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-64)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-185) 0 0
private def b3 : Fin 7 → ℤ := f7 4158 4158 4158 4158 4158 4158 4158
private def b4 : Fin 7 → ℤ := f7 (-4158) (-4158) (-4158) (-4158) (-4158) (-4158) (-4158)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-4188) (-4220) (-4255) (-4287) (-4319) (-4226) (-4258)
private def a8 : Fin 7 → ℤ := f7 32 0 (-35) (-67) (-99) (-6) (-38)
private def a9 : Fin 7 → ℤ := f7 11 (-11) (-78) (-74) (-78) (-100) (-140)
private def a10 : Fin 7 → ℤ := f7 0 10 (-30) (-52) (-75) (-115) (-137)
private def a11 : Fin 7 → ℤ := f7 67 45 40 0 (-22) (-45) (-85)
private def a12 : Fin 7 → ℤ := f7 85 45 22 0 (-40) (-63) (-67)
private def a13 : Fin 7 → ℤ := f7 192 152 112 125 85 63 40
private def b7 : Fin 7 → ℤ := f7 0 (-4) 0 4 0 4 9
private def b8 : Fin 7 → ℤ := f7 (-4) (-9) (-4) 0 (-4) 0 4
private def b9 : Fin 7 → ℤ := f7 (-9) (-13) (-9) (-4) (-9) (-4) 0
private def b10 : Fin 7 → ℤ := f7 (-9) (-4) 0 (-497) 0 4 0
private def b11 : Fin 7 → ℤ := f7 (-4) (-9) (-4) 0 (-4) 0 4
private def b12 : Fin 7 → ℤ := f7 0 4 0 4 9 4 9
private def b13 : Fin 7 → ℤ := f7 (-22) (-9) (-4) 0 (-4) 0 4
private def a14 : Fin 7 → ℤ := f7 6187 4577 5868 5557 5549 4606 5231
private def a15 : Fin 7 → ℤ := f7 201 319 311 0 (-7) (-319) (-326)
private def a16 : Fin 7 → ℤ := f7 (-145) (-465) (-624) (-784) (-910) (-462) (-14)
private def a17 : Fin 7 → ℤ := f7 (-6394) (-6586) (-6681) (-6745) (-6681) (-6692) (-6884)
private def a18 : Fin 7 → ℤ := f7 192 0 (-95) (-190) (-254) (-265) (-298)
private def a19 : Fin 7 → ℤ := f7 6754 6659 6564 6372 6308 6297 6361
private def b14 : Fin 7 → ℤ := f7 (-307) (-310) (-250) 95 123 152 496
private def b15 : Fin 7 → ℤ := f7 (-555) (-57) (-344) 0 29 57 402
private def b16 : Fin 7 → ℤ := f7 237 (-83) (-206) (-329) (-153) 16 512
private def b17 : Fin 7 → ℤ := f7 (-69) (-5) 0 49 45 87 (-1426)
private def b18 : Fin 7 → ℤ := f7 (-964) (-900) (-1053) (-1134) (-1215) (-1296) (-1304)
private def b19 : Fin 7 → ℤ := f7 640 (-503) 685 674 738 (-575) 807
private def a20 : Fin 7 → ℤ := f7 0 0 (-63) 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 (-52) 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 (-2308) 0 (-673) (-97) 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-8014) (-7992) (-7969) (-7947) (-7925) (-7902) (-7880)
private def b21 : Fin 7 → ℤ := f7 2255 921 2299 1976 2344 1314 2389
private def b22 : Fin 7 → ℤ := f7 759 781 0 826 599 826 848
private def b23 : Fin 7 → ℤ := f7 7643 7665 7688 7710 7732 7755 7777
private def b24 : Fin 7 → ℤ := f7 (-7710) (-7643) (-7621) (-7598) (-7576) (-7554) (-7665)
private def a25 : Fin 7 → ℤ := f7 286 255 223 192 0 (-31) (-2202)
private def a26 : Fin 7 → ℤ := f7 (-255) (-447) (-478) (-509) (-541) (-2843) (-764)
private def a27 : Fin 7 → ℤ := f7 474 442 411 380 349 317 125
private def a28 : Fin 7 → ℤ := f7 (-31) (-223) (-255) (-286) (-317) (-349) (-380)
private def a29 : Fin 7 → ℤ := f7 (-482) 94 0 31 0 (-31) (-607)
private def a30 : Fin 7 → ℤ := f7 574 303 422 152 271 0 89
private def a31 : Fin 7 → ℤ := f7 422 152 271 0 119 (-152) (-33)
private def a32 : Fin 7 → ℤ := f7 (-855) (-541) (-227) (-177) (-135) (-601) (-1067)
private def a33 : Fin 7 → ℤ := f7 380 (-86) (-420) (-365) (-420) 0 314
private def b25 : Fin 7 → ℤ := f7 165 0 183 19 192 27 211
private def b26 : Fin 7 → ℤ := f7 0 (-165) 9 (-156) 27 (-137) 46
private def b27 : Fin 7 → ℤ := f7 692 1012 1332 1419 1377 1057 774
private def b28 : Fin 7 → ℤ := f7 (-985) (-1268) (-1588) (-1630) (-1543) (-1223) (-903)
private def a34 : Fin 7 → ℤ := f7 138 1207 567 0 567 1207 2377
private def a35 : Fin 7 → ℤ := f7 (-3217) 18 (-110) 18 (-110) 0 (-110)
private def a36 : Fin 7 → ℤ := f7 (-18) 110 (-18) 110 (-18) 110 (-3257)
private def a37 : Fin 7 → ℤ := f7 0 (-128) 0 (-128) 0 (-128) (-1)
private def b29 : Fin 7 → ℤ := f7 256 896 2304 3968 6400 9088 12544
private def b30 : Fin 7 → ℤ := f7 (-8526) (-8398) (-8526) (-8398) (-8526) (-8398) (-11645)
private def b31 : Fin 7 → ℤ := f7 (-128) 0 (-128) 0 (-128) 0 (-3248)
private def b32 : Fin 7 → ℤ := f7 8526 8398 8517 8398 8526 8353 8526
private def a38 : Fin 7 → ℤ := f7 (-3235) 0 (-211) (-197) (-211) 20 (-3367)
private def a39 : Fin 7 → ℤ := f7 (-306) (-193) (-404) (-391) (-404) (-173) (-187)
private def a40 : Fin 7 → ℤ := f7 384 370 26 173 286 391 404
private def b33 : Fin 7 → ℤ := f7 0 53 (-190) (-145) (-144) 71 72
private def b34 : Fin 7 → ℤ := f7 (-125) (-72) (-314) (-269) (-269) (-53) (-53)
private def b35 : Fin 7 → ℤ := f7 197 198 0 0 53 216 261
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a35 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a20 (xIdx s) + a27 (xIdx s) + b20 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => a32 (xIdx s) + b27 (yIdx s)
  | 12 => a38 (xIdx s) + b33 (yIdx s)
  | 13 => m3 s + a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s)
  | 14 => a3 (xIdx s) + a11 (xIdx s) + a34 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b29 (yIdx s)
  | 15 => m5 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 21 => m11 s + a30 (xIdx s) + b25 (yIdx s)
  | 22 => m13 s
  | 24 => a36 (xIdx s) + b31 (yIdx s)
  | 25 => a39 (xIdx s) + b34 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m4 s + a18 (xIdx s) + a22 (xIdx s) + a26 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 31 => m6 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a33 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b28 (yIdx s)
  | 33 => m8 s
  | 34 => a23 (xIdx s) + a28 (xIdx s) + a37 (xIdx s) + b23 (yIdx s) + b32 (yIdx s)
  | 37 => m10 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a40 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 43 => m12 s + a19 (xIdx s) + a31 (xIdx s) + b19 (yIdx s) + b26 (yIdx s)
  | 45 => m14 s
  | 48 => a24 (xIdx s) + a29 (xIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 44 && s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -1390 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 14 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 85 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 48 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -192 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 26 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 109 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 31 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 4 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 6, fun _ => 0), (26, a8, 0, fun s => 7 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 10 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -4208 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 37 * s ^ 2), (7, a16, 2, fun s => 32 * s ^ 2), (3, a17, 2, fun _ => 0), (27, a18, 0, fun _ => 0), (43, a19, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 4622 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, 2, fun _ => 0), (13, a21, 0, fun _ => 0), (27, a22, 0, fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a25, 6, fun _ => 0), (27, a26, 0, fun _ => 0), (6, a27, (-4), fun _ => 0), (34, a28, 0, fun _ => 0), (48, a29, 0, fun s => 48 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a30, 0, fun _ => 0), (43, a31, 0, fun s => 48 * s ^ 2), (10, a32, 0, fun _ => 0), (32, a33, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 12 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a34, 0, fun s => 64 * s ^ 2), (4, a35, 6, fun _ => 0), (24, a36, 0, fun _ => 0), (34, a37, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 311 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a38, 0, fun _ => 0), (25, a39, 0, fun _ => 0), (38, a40, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 6, fun _ => 0), (26, b8, 0, fun _ => 0), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 1 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 2 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 37 * s ^ 2), (7, b16, 0, fun s => 32 * s ^ 2), (3, b17, 6, fun _ => 0), (27, b18, 0, fun _ => 0), (43, b19, 0, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 16 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, 0, fun _ => 0), (13, b21, 0, fun _ => 0), (27, b22, 0, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 5 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -4684 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b25, 0, fun _ => 0), (43, b26, 0, fun s => 38 * s ^ 2), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 13 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 8, fun s => 64 * s ^ 2), (4, b30, (-2), fun _ => 0), (24, b31, 0, fun _ => 0), (34, b32, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b33, 0, fun _ => 0), (25, b34, 0, fun _ => 0), (38, b35, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 856147 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 980020 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 44) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1836167 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -1390 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 14 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 85 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -192 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 109 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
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
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 31 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 4 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (7 * Sx q 9 ^ 2 + 10 * Sx q 3 ^ 2) ≤ -4208 := by
    convert chainVal_zero_le_dpList xq sx1 (-4208) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_13, Xf_48, Xf_5, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) - (37 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 4622 := by
    convert chainVal_zero_le_dpList xq sx2 4622 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) - (48 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) - (48 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx5 12 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a34 (xq 14) + a35 (xq 4) + a36 (xq 24) + a37 (xq 34)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 311 := by
    convert chainVal_zero_le_dpList xq sx6 311 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a38 (xq 12) + a39 (xq 25) + a40 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy1 2 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_13, Yf_48, Yf_5, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) - (37 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy2 16 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (5 * Sy q 7 ^ 2) ≤ -4684 := by
    convert chainVal_zero_le_dpList yq sy3 (-4684) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_13, Yf_42]; ring
  have hcy_5 : (b25 (yq 21) + b26 (yq 43) + b27 (yq 10) + b28 (yq 32)) - (38 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList yq sy5 13 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy7 0 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_44, Xf_41, Xf_5, Xf_7, Yf_44, Yf_41, Yf_5, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) + (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) + (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) + (a34 (xq 14) + a35 (xq 4) + a36 (xq 24) + a37 (xq 34)) + (a38 (xq 12) + a39 (xq 25) + a40 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) + (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 21) + b26 (yq 43) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 24) + b32 (yq 34)) + (b33 (yq 12) + b34 (yq 25) + b35 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a35 (xq 4) + b30 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a20 (xq 6) + a27 (xq 6) + b20 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (a32 (xq 10) + b27 (yq 10)) + 0 + (a38 (xq 12) + b33 (yq 12)) + (m3 (q 13) + a21 (xq 13) + a25 (xq 13) + b21 (yq 13)) + (a3 (xq 14) + a11 (xq 14) + a34 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a30 (xq 21) + b25 (yq 21)) + (m13 (q 22)) + 0 + (a36 (xq 24) + b31 (yq 24)) + (a39 (xq 25) + b34 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a22 (xq 27) + a26 (xq 27) + b18 (yq 27) + b22 (yq 27)) + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a33 (xq 32) + b5 (yq 32) + b12 (yq 32) + b28 (yq 32)) + (m8 (q 33)) + (a23 (xq 34) + a28 (xq 34) + a37 (xq 34) + b23 (yq 34) + b32 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a40 (xq 38) + b6 (yq 38) + b13 (yq 38) + b35 (yq 38)) + 0 + 0 + 0 + 0 + (m12 (q 43) + a19 (xq 43) + a31 (xq 43) + b19 (yq 43) + b26 (yq 43)) + 0 + (m14 (q 45)) + 0 + 0 + (a24 (xq 48) + a29 (xq 48) + b24 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 14 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 31 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 7 * Sx q 9 ^ 2 + 10 * Sx q 3 ^ 2 + 37 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 48 * Sx q 7 ^ 2 + 48 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 37 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 5 * Sy q 7 ^ 2 + 38 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 832 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_14, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_5, hcy_6, hcy_7]
end L8

namespace L9
private def U : Fin 49 → ℤ := f49 (f7 (-1983) (-1791) 0 (-807) 0 0 0) (f7 (-1775) 0 0 (-1599) 8372 (-1695) 0) (f7 0 0 (-1767) 8476 (-1735) 8580 7644) (f7 (-319) (-1527) 14472 0 (-2046) (-1167) 0) (f7 (-1983) 10244 (-1983) 253 0 (-1287) (-515)) (f7 14616 (-1983) (-1159) 1 9828 (-1983) 14760) (f7 (-1983) 0 8892 (-967) (-1983) 16200 (-1567))
private def V : Fin 49 → ℤ := f49 (f7 0 7207 5591 5139 5591 0 0) (f7 0 4623 3387 3023 3387 4623 0) (f7 5607 3387 2375 2179 2375 3387 5611) (f7 5115 3023 2179 1983 2179 3023 5115) (f7 5607 3387 2375 2179 2375 3387 5627) (f7 0 4623 3387 3023 3387 4623 0) (f7 0 0 5611 5139 5611 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 208 136 80 40 0 0) (f7 0 200 128 72 32 8 0) (f7 296 208 136 80 40 16 8) (f7 320 232 160 104 64 40 32) (f7 360 272 200 144 104 80 72) (f7 0 328 256 200 160 136 0) (f7 0 0 328 272 232 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 (-8) (-32) (-24) 0 0 0) (f7 0 48 (-48) (-24) 0 72 0) (f7 0 (-48) (-72) (-48) 24 96 216) (f7 0 (-128) (-48) (-24) (-584) 168 0) (f7 24 0 (-320) 0 72 192 (-20)) (f7 0 72 48 72 144 96 0) (f7 0 0 168 192 264 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 72 48 24 48 0 0) (f7 0 96 0 24 48 120 0) (f7 48 0 (-24) 0 72 144 264) (f7 48 24 0 24 96 216 336) (f7 72 80 56 80 152 72 440) (f7 0 152 128 152 224 344 0) (f7 0 0 248 24 344 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 (-3429) (-3413) (-3365) (-3285) 0 0) (f7 0 (-3605) (-3589) (-3541) (-3461) (-3349) 0) (f7 (-3733) (-3749) (-3733) (-3685) (-3605) (-3493) (-3349)) (f7 (-3845) (-3861) (-3845) (-3797) (-3717) (-3605) (-3461)) (f7 (-3925) (-3941) (-3925) (-3877) (-3797) (-3685) (-3541)) (f7 0 (-3989) (-3973) (-3925) (-3845) (-3733) 0) (f7 0 0 (-3989) (-3941) (-3861) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 144 72 48 72 0 0) (f7 0 120 (-332) 24 (-332) (-24) 0) (f7 264 (-292) 72 48 24 0 (-24)) (f7 336 216 (-1292) 72 0 (-24) (-48)) (f7 (-4) (-276) (-952) 96 (-952) 0 (-24)) (f7 0 158 (-294) (-406) (-294) 72 0) (f7 0 0 216 288 216 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 120 48 24 0 0 0) (f7 0 96 (-508) 0 (-24) (-48) 0) (f7 240 (-972) (-1648) 24 (-48) (-964) (-48)) (f7 312 (-1128) 120 (-2252) (-72) (-1120) (-72)) (f7 432 312 144 (-1912) (-1820) (-72) (-48)) (f7 0 384 216 (-944) 24 0 0) (f7 0 0 336 216 144 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 416 576 800 1088 0 0) (f7 0 256 416 640 928 1280 0) (f7 64 160 320 544 832 1184 1600) (f7 32 128 288 512 800 1152 1568) (f7 64 160 320 544 832 1184 1600) (f7 0 256 416 640 928 1280 0) (f7 0 0 576 800 1088 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 268 476 336 252 0 0) (f7 0 (-52) (-636) 196 112 84 0) (f7 476 (-568) 196 (-1680) (-1376) 0 28) (f7 (-12) (-740) 112 28 0 (-28) 0) (f7 252 (-552) 28 0 (-28) 0 28) (f7 0 84 0 (-756) 0 84 0) (f7 0 0 28 0 28 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 512 532 260 308 0 0) (f7 0 476 (-580) (-716) 168 140 0) (f7 532 336 196 (-1624) 84 56 84) (f7 44 (-684) 112 (-1964) 0 28 56) (f7 308 168 (-1304) (-1608) (-28) 0 84) (f7 0 140 56 28 0 84 0) (f7 0 0 84 56 84 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-1228) (-64) (-456) (-584) 0 0) (f7 0 (-264) 0 56 0 (-264) 0) (f7 (-600) 0 64 0 64 0 (-604)) (f7 0 56 120 (-216) 120 40 (-24)) (f7 (-600) 0 64 0 64 0 40) (f7 0 (-264) 0 40 0 (-64) 0) (f7 0 0 64 72 (-604) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 128 (-8) (-72) (-64) 0 0) (f7 0 64 0 (-40) 0 24 0) (f7 (-120) 0 (-64) 0 (-248) 0 64) (f7 24 (-56) (-120) (-696) (-472) (-56) 0) (f7 (-120) 0 (-64) 0 (-248) 0 64) (f7 0 64 0 (-56) 0 64 0) (f7 0 0 64 8 64 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-1052) (-24) 48 92 0 0) (f7 0 (-24) 48 120 48 (-24) 0) (f7 (-472) 48 120 48 40 48 (-476)) (f7 (-320) 72 48 120 48 104 (-320)) (f7 (-472) 48 120 48 120 48 88) (f7 0 (-168) 48 120 48 (-24) 0) (f7 0 0 (-24) 48 72 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-72) (-48) 24 0 0) (f7 0 24 (-48) (-120) (-48) 24 0) (f7 (-88) (-48) (-120) (-48) (-120) (-48) (-92)) (f7 (-32) (-104) (-48) 24 (-48) (-72) 0) (f7 24 (-48) (-40) (-48) (-120) (-48) 24) (f7 0 24 (-48) (-120) (-48) 24 0) (f7 0 0 (-92) (-48) 24 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-1348) 0 0) (f7 0 0 0 (-1340) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-1792) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-2048) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-88) (-96) (-344) 0 0) (f7 0 (-88) 0 (-8) 0 (-120) 0) (f7 (-360) 0 88 (-280) (-104) 0 (-364)) (f7 (-240) 24 (-280) (-456) 88 (-8) (-96)) (f7 (-360) 0 88 (-280) (-104) 0 (-88)) (f7 0 (-88) 0 48 0 (-88) 0) (f7 0 0 (-56) (-264) (-88) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 176 88 40 56 0 0) (f7 0 88 0 (-48) 0 88 0) (f7 88 (-80) (-472) 0 (-472) 0 88) (f7 96 (-184) (-744) (-1016) (-744) (-184) 64) (f7 88 0 0 (-744) (-472) 0 20) (f7 0 88 0 8 0 88 0) (f7 0 0 88 96 88 0 0)
private def a0 : Fin 7 → ℤ := f7 20 20 0 (-12) (-80) 20 20
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-1119) (-1119) (-1119) (-1119) (-1119) (-1119) (-1119)
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 (-72) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 (-11) 0 0
private def b0 : Fin 7 → ℤ := f7 (-779) (-779) (-779) (-883) (-779) (-779) (-779)
private def b1 : Fin 7 → ℤ := f7 (-1798) (-1798) (-1798) (-1798) (-1798) (-1798) (-1798)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-32) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 (-32) 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 (-48) (-24) 0
private def a8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 (-425) 71 71 71 71 71 71
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 (-71) (-71) (-71) (-71) (-71) (-71) (-71)
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 (-45) 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 (-24) 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 (-128) 0 (-32) 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 28 32 44 0 28 16 44
private def a15 : Fin 7 → ℤ := f7 (-212) (-20) (-8) (-52) (-24) (-36) (-8)
private def a16 : Fin 7 → ℤ := f7 800 776 784 760 768 792 800
private def a17 : Fin 7 → ℤ := f7 (-792) (-800) (-808) (-816) (-808) (-800) (-808)
private def a18 : Fin 7 → ℤ := f7 24 16 8 0 (-8) (-16) (-24)
private def a19 : Fin 7 → ℤ := f7 24 (-16) 8 0 (-8) 0 8
private def b14 : Fin 7 → ℤ := f7 117 37 117 37 117 (-27) 117
private def b15 : Fin 7 → ℤ := f7 (-140) (-220) (-140) (-220) (-140) (-284) (-140)
private def b16 : Fin 7 → ℤ := f7 256 248 224 248 224 248 256
private def b17 : Fin 7 → ℤ := f7 0 168 160 165 160 168 0
private def b18 : Fin 7 → ℤ := f7 (-1041) (-1033) (-1041) (-1036) (-1041) (-1041) (-1041)
private def b19 : Fin 7 → ℤ := f7 641 425 641 505 641 425 641
private def a20 : Fin 7 → ℤ := f7 (-1447) (-1447) (-1447) (-1447) (-1447) (-1447) (-1521)
private def a21 : Fin 7 → ℤ := f7 (-399) (-439) (-399) (-399) (-399) (-473) (-547)
private def a22 : Fin 7 → ℤ := f7 1846 1486 1766 1666 1766 1846 1846
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-156) (-132) (-132) (-132) (-132) (-132) (-404)
private def b21 : Fin 7 → ℤ := f7 132 (-36) 56 0 56 108 132
private def b22 : Fin 7 → ℤ := f7 0 0 (-188) (-345) 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 (-272) 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 (-12) 0 (-12) (-16) (-16) (-16)
private def a26 : Fin 7 → ℤ := f7 0 (-12) (-16) (-16) (-16) (-16) (-144)
private def a27 : Fin 7 → ℤ := f7 (-284) 12 12 12 12 12 (-210)
private def a28 : Fin 7 → ℤ := f7 4 (-8) (-12) (-12) (-12) (-12) (-12)
private def a29 : Fin 7 → ℤ := f7 (-12) 0 0 0 0 0 (-12)
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 (-284) 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 (-248) 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b29 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a30 : Fin 7 → ℤ := f7 28 4 12 0 12 0 8
private def a31 : Fin 7 → ℤ := f7 4 (-8) 4 (-8) 0 (-24) 0
private def a32 : Fin 7 → ℤ := f7 (-24) 0 40 48 40 0 (-40)
private def a33 : Fin 7 → ℤ := f7 40 0 (-40) (-48) (-56) 0 24
private def b30 : Fin 7 → ℤ := f7 20 0 20 0 20 0 20
private def b31 : Fin 7 → ℤ := f7 20 0 20 0 20 0 20
private def b32 : Fin 7 → ℤ := f7 (-88) (-48) (-8) 0 (-8) (-48) (-360)
private def b33 : Fin 7 → ℤ := f7 (-711) (-751) (-791) (-807) (-791) (-751) (-711)
private def a34 : Fin 7 → ℤ := f7 40 24 40 0 40 24 8
private def a35 : Fin 7 → ℤ := f7 (-1679) (-1663) (-1679) (-1663) (-1679) (-1663) (-1679)
private def a36 : Fin 7 → ℤ := f7 3318 3302 3126 3230 3318 3302 3318
private def a37 : Fin 7 → ℤ := f7 (-1695) (-1679) (-1695) (-1679) (-1695) (-1679) (-1695)
private def a38 : Fin 7 → ℤ := f7 0 (-16) 0 (-16) 0 (-16) (-4)
private def b34 : Fin 7 → ℤ := f7 0 (-260) (-5) (-27) (-48) (-69) (-53)
private def b35 : Fin 7 → ℤ := f7 (-16) 0 (-16) 0 (-16) 0 (-21)
private def b36 : Fin 7 → ℤ := f7 0 (-16) 0 (-16) 0 (-16) 0
private def b37 : Fin 7 → ℤ := f7 0 16 0 16 0 16 0
private def b38 : Fin 7 → ℤ := f7 0 (-16) 0 (-16) 0 (-16) 0
private def a39 : Fin 7 → ℤ := f7 35 21 0 (-13) 0 21 0
private def a40 : Fin 7 → ℤ := f7 882 895 823 860 823 895 874
private def a41 : Fin 7 → ℤ := f7 (-895) (-882) (-895) (-916) (-930) (-882) (-895)
private def b39 : Fin 7 → ℤ := f7 29 45 0 11 0 45 24
private def b40 : Fin 7 → ℤ := f7 0 16 (-29) (-19) (-29) 16 (-5)
private def b41 : Fin 7 → ℤ := f7 13 3 (-11) (-32) (-16) 3 13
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
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 13 && s.val != 48 && s.val != 5 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 36)) && (!(i.val == 9 && s.val == 44)) && (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 2 * ((4 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 6 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 24 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 4 * ((-6 + X s0) ^ 2 + (4 + Y s0) ^ 2) ≤ -4005 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 6 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -24 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 8 * ((0 + X s0) ^ 2 + (8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 7 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 56 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (2, a1, 2, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -1099 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, 6, fun _ => 0), (26, a8, 0, fun _ => 0), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 1 * s ^ 2), (7, a16, 2, fun s => 4 * s ^ 2), (3, a17, 2, fun _ => 0), (27, a18, 0, fun _ => 0), (43, a19, 0, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 16 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, 2, fun _ => 0), (13, a21, 0, fun _ => 0), (27, a22, 0, fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a25, 6, fun _ => 0), (27, a26, 0, fun _ => 0), (6, a27, (-4), fun _ => 0), (34, a28, 0, fun _ => 0), (48, a29, 0, fun s => 1 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a30, 0, fun _ => 0), (43, a31, 0, fun s => 4 * s ^ 2), (10, a32, 0, fun _ => 0), (32, a33, 0, fun s => 10 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 28 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a34, 0, fun _ => 0), (4, a35, 0, fun _ => 0), (9, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun s => 4 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a39, 0, fun _ => 0), (25, a40, 0, fun _ => 0), (38, a41, 0, fun s => 12 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (2, b1, 10, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -2577 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, 6, fun _ => 0), (26, b8, 0, fun _ => 0), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 1 * s ^ 2), (7, b16, 0, fun s => 4 * s ^ 2), (3, b17, 6, fun _ => 0), (27, b18, 0, fun _ => 0), (43, b19, 0, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -27 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, 0, fun _ => 0), (13, b21, 0, fun _ => 0), (27, b22, 0, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b25, (-6), fun _ => 0), (27, b26, 0, fun _ => 0), (6, b27, 6, fun _ => 0), (34, b28, 0, fun _ => 0), (48, b29, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b30, 0, fun _ => 0), (43, b31, 0, fun s => 5 * s ^ 2), (10, b32, 0, fun _ => 0), (32, b33, 0, fun s => 10 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -759 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b34, 8, fun _ => 0), (4, b35, 0, fun _ => 0), (9, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun s => 4 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b39, 0, fun _ => 0), (25, b40, 0, fun _ => 0), (38, b41, 0, fun s => 12 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 30 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 86734 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 150450 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq20 : q 20 = 13) (hq23 : q 23 = 48) (hq29 : q 29 = 5) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hne_9_36 : q 9 ≠ 36) (hne_9_44 : q 9 ≠ 44) (hne_43_1 : q 43 ≠ 1) (hne_43_28 : q 43 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 9 && (q i).val == 36)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 36) = false := beq_false_of_ne (fun e => hne_9_36 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 44)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 44) = false := beq_false_of_ne (fun e => hne_9_44 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 1)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 1) = false := beq_false_of_ne (fun e => hne_43_1 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 43 && (q i).val == 28)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 28) = false := beq_false_of_ne (fun e => hne_43_28 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 237184 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_5, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_5, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 24 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -4005 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_5, Xf_7, Yf_41, Yf_5, Yf_7]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -24 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_5, Xf_47, Yf_5, Yf_47]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 56 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ -1099 := by
    convert chainVal_zero_le_dpList xq sx0 (-1099) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 2 * Sx q 4 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx2 16 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) - (1 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_13, Xf_42]; ring
  have hcx_5 : (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) - (4 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2) ≤ 28 := by
    convert chainVal_zero_le_dpList xq sx5 28 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) - (4 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_5, Xf_7, Xf_47]; ring
  have hcx_7 : (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ -2577 := by
    convert chainVal_zero_le_dpList yq sy0 (-2577) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 2 * Sy q 4 ^ 2) ≤ -27 := by
    convert chainVal_zero_le_dpList yq sy2 (-27) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) - (5 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2) ≤ -759 := by
    convert chainVal_zero_le_dpList yq sy5 (-759) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) - (4 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_5, Yf_7, Yf_47]; ring
  have hcy_7 : (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ 30 := by
    convert chainVal_zero_le_dpList yq sy7 30 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) + (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) + (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) + (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) + (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) + (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) + (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) + (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) + (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a35 (xq 4) + b35 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a20 (xq 6) + a27 (xq 6) + b20 (yq 6) + b27 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a36 (xq 9) + b36 (yq 9)) + (a32 (xq 10) + b32 (yq 10)) + 0 + (a39 (xq 12) + b39 (yq 12)) + (m4 (q 13) + a21 (xq 13) + a25 (xq 13) + b21 (yq 13) + b25 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a34 (xq 14) + b3 (yq 14) + b11 (yq 14) + b34 (yq 14)) + (m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (m13 (q 21) + a30 (xq 21) + b30 (yq 21)) + (m15 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a40 (xq 25) + b40 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m5 (q 27) + a18 (xq 27) + a22 (xq 27) + a26 (xq 27) + b18 (yq 27) + b22 (yq 27) + b26 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a33 (xq 32) + b5 (yq 32) + b12 (yq 32) + b33 (yq 32)) + (m10 (q 33)) + (a23 (xq 34) + a28 (xq 34) + a38 (xq 34) + b23 (yq 34) + b28 (yq 34) + b38 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a41 (xq 38) + b6 (yq 38) + b13 (yq 38) + b41 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a19 (xq 43) + a31 (xq 43) + b19 (yq 43) + b31 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a24 (xq 48) + a29 (xq 48) + b24 (yq 48) + b29 (yq 48)) = _; abel
  have hbud : (2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 2 * Sx q 4 ^ 2 + 1 * Sx q 7 ^ 2 + 4 * Sx q 22 ^ 2 + 10 * Sx q 11 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 2 * Sy q 4 ^ 2 + 5 * Sy q 22 ^ 2 + 10 * Sy q 11 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 88 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L9


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43n1 h43n28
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
  have hne_43_1 : q 43 ≠ 1 := fun e => h43n1 (by
    have hv : 7 * (g 43).1.val + (g 43).2.val = 1 := congrArg Fin.val e
    have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
  have hne_43_28 : q 43 ≠ 28 := fun e => h43n28 (by
    have hv : 7 * (g 43).1.val + (g 43).2.val = 28 := congrArg Fin.val e
    have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
  by_cases heq_9_36 : q 9 = 36
  · by_cases heq_5_12 : q 5 = 12
    · by_cases heq_13_20 : q 13 = 20
      · by_cases heq_7_4 : q 7 = 4
        · by_cases heq_45_40 : q 45 = 40
          · exact L0.bound q heq_5_12 heq_7_4 heq_9_36 hq11 heq_13_20 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 heq_45_40 hq47 hne_43_1 hne_43_28
          ·
            by_cases heq_45_45 : q 45 = 45
            · exact L1.bound q heq_5_12 heq_7_4 heq_9_36 hq11 heq_13_20 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 heq_45_45 hq47 hne_43_1 hne_43_28
            · exact L2.bound q heq_5_12 heq_7_4 heq_9_36 hq11 heq_13_20 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hne_43_1 hne_43_28 heq_45_40 heq_45_45
        · exact L3.bound q heq_5_12 heq_9_36 hq11 heq_13_20 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 heq_7_4 hne_43_1 hne_43_28
      ·
        by_cases heq_13_27 : q 13 = 27
        · exact L4.bound q heq_5_12 heq_9_36 hq11 heq_13_27 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hne_43_1 hne_43_28
        · exact L5.bound q heq_5_12 heq_9_36 hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 heq_13_20 heq_13_27 hne_43_1 hne_43_28
    ·
      by_cases heq_5_20 : q 5 = 20
      · exact L6.bound q heq_5_20 heq_9_36 hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hne_43_1 hne_43_28
      · exact L7.bound q heq_9_36 hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 heq_5_12 heq_5_20 hne_43_1 hne_43_28
  ·
    by_cases heq_9_44 : q 9 = 44
    · exact L8.bound q heq_9_44 hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hne_43_1 hne_43_28
    · exact L9.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 heq_9_36 heq_9_44 hne_43_1 hne_43_28

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2.solve
