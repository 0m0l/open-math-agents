import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1: pins g 43=(5,6), g 21=(2,0) and splits on g 32=(0,3) and g 13=(4,6). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-2224) (-1840) 1 2004 (-1244) 0 1) (f7 1 (-544) 1 (-1420) 16744 1 0) (f7 0 1 (-1642) 16952 (-1667) 17160 15288) (f7 1024 (-1339) 28944 (-1219) (-546) (-475) 12560) (f7 (-2224) 20488 (-2224) 1977 1 (-965) 396) (f7 29232 (-2224) (-620) (-141) 19656 (-2224) 29520) (f7 (-2224) 1 17784 (-222) (-2224) 32400 (-1436))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 8471 9487 0 0) (f7 0 7534 4980 4281 4980 7558 0) (f7 9470 4988 3008 2616 3008 5012 9532) (f7 8471 4284 2616 2224 2616 4322 8550) (f7 9557 5035 3008 2616 3008 5059 9579) (f7 0 7613 5067 4325 5067 7613 12837) (f7 0 0 9649 8611 9682 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 133 106 0 0) (f7 0 213 133 53 27 0 0) (f7 213 133 53 27 0 (-27) (-53)) (f7 186 106 27 0 (-27) 0 (-27)) (f7 160 80 53 27 0 27 0) (f7 0 53 27 0 27 53 (-776)) (f7 0 0 0 (-27) (-53) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 133 106 0 0) (f7 0 106 27 0 27 0 0) (f7 (-69) 27 (-53) (-80) (-694) (-27) (-53)) (f7 80 0 (-80) (-1682) (-80) (-53) (-80)) (f7 53 (-27) (-53) (-80) (-53) (-80) (-106)) (f7 0 0 (-27) (-53) (-27) (-53) (-133)) (f7 0 0 0 (-27) (-53) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 1088 1312 0 0) (f7 0 544 640 800 1024 1312 0) (f7 288 320 416 576 800 1088 1440) (f7 128 160 256 416 640 928 1280) (f7 32 64 160 320 544 832 1184) (f7 0 32 128 288 512 800 1152) (f7 0 0 160 320 544 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 1200 864 0 0) (f7 0 1920 1392 960 624 384 0) (f7 2400 1776 1248 816 480 240 96) (f7 2352 1728 1200 768 432 192 48) (f7 2400 1776 1248 816 480 240 96) (f7 0 1920 1392 960 624 384 240) (f7 0 0 1632 1200 864 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 3136 3200 0 0) (f7 0 2560 2368 2304 2368 2560 0) (f7 2176 1856 1664 1600 1664 1856 2176) (f7 1600 1280 1088 1024 1088 1280 1600) (f7 1152 832 640 576 640 832 1152) (f7 0 512 320 256 320 512 832) (f7 0 0 128 64 128 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 240 257 0 0) (f7 0 188 137 (-980) (-592) 154 0) (f7 188 (-905) 51 (-2956) 51 103 120) (f7 137 (-1251) (-2950) (-3614) (-2918) 51 103) (f7 120 (-905) (-17) (-2908) (-2213) 34 120) (f7 0 (-174) (-995) (-17) 0 51 171) (f7 0 0 51 34 51 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 68 86 0 0) (f7 0 17 (-795) (-51) (-34) (-17) 0) (f7 17 (-68) (-120) (-137) (-120) (-68) (-51)) (f7 (-34) (-120) (-171) (-188) (-171) (-120) (-68)) (f7 (-51) (-137) (-188) (-3080) (-188) (-137) (-51)) (f7 0 (-120) (-171) (-188) (-171) (-120) 0) (f7 0 0 (-120) (-137) (-120) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-128) 0 0 0) (f7 0 (-226) (-98) 0 (-98) (-226) 0) (f7 22 (-106) 22 (-326) (-2) (-130) (-258)) (f7 25 (-25) (-326) 199 71 (-57) (-177)) (f7 (-25) (-153) (-57) 71 (-57) (-177) (-305)) (f7 0 (-281) (-185) (-57) (-185) (-787) (-177)) (f7 0 0 (-1527) (-185) (-57) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 185 (-122) 0 0) (f7 0 305 185 57 185 281 0) (f7 305 177 57 (-71) 57 153 25) (f7 177 57 (-811) (-1259) (-811) 25 (-25)) (f7 258 130 (-363) (-811) (-22) 106 (-22)) (f7 0 226 98 0 98 226 106) (f7 0 0 0 128 226 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 73 (-1019) 0 0) (f7 0 (-57) 87 217 87 17 0) (f7 (-1003) 79 223 361 199 55 (-1065)) (f7 (-684) 176 320 432 (-269) 147 3) (f7 (-112) 32 144 288 144 8 (-136)) (f7 0 (-38) 0 144 0 (-136) (-2329)) (f7 0 0 (-144) (-824) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 144 0 0) (f7 0 136 0 (-144) 0 38 0) (f7 136 (-8) (-144) (-1124) (-176) (-32) 112) (f7 (-3) (-147) (-1124) (-217) (-1124) (-176) (-32)) (f7 89 (-55) (-217) (-1124) (-644) (-79) 65) (f7 0 (-17) (-87) (-217) (-87) 57 (-881)) (f7 0 0 57 (-73) 57 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-16) (-18) 0 0) (f7 0 (-8) (-16) (-24) (-16) (-24) 0) (f7 (-8) (-16) (-8) (-16) (-24) (-32) (-24)) (f7 0 (-8) (-16) (-8) (-16) (-24) (-32)) (f7 (-8) (-16) (-8) (-16) (-1997) (-32) (-41)) (f7 0 (-8) (-16) (-24) (-32) (-41) (-32)) (f7 0 0 (-24) (-32) (-24) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-8) (-16) 0 0) (f7 0 0 (-8) (-2088) (-24) (-32) 0) (f7 0 (-8) (-3571) (-24) (-3532) (-24) (-32)) (f7 (-8) (-16) (-4338) (-16) (-4299) (-32) (-41)) (f7 (-16) (-8) (-16) (-4148) (-32) (-24) (-32)) (f7 0 (-16) (-1686) (-16) (-24) (-32) (-24)) (f7 0 0 (-23) (-24) (-16) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-436) 67 0 0) (f7 0 (-97) 79 34 79 (-267) 0) (f7 (-3) 79 255 (-533) 255 79 (-97)) (f7 (-145) 31 176 255 (-533) (-7) (-183)) (f7 (-778) 24 (-181) 79 (-97) 0 (-176)) (f7 0 (-322) 24 (-10) 0 (-322) (-1826)) (f7 0 0 (-152) (-186) (-10) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 186 152 0 0) (f7 0 176 0 0 (-78) 152 0) (f7 176 0 97 (-79) 0 (-24) 152) (f7 183 7 (-79) 0 (-176) (-31) 145) (f7 97 (-133) (-255) (-79) (-255) (-79) 3) (f7 0 97 (-79) (-34) (-79) 97 0) (f7 0 0 (-67) 109 97 0 0)
private def a0 : Fin 7 → ℤ := f7 (-8) 0 39 (-34) 70 206 374
private def a1 : Fin 7 → ℤ := f7 25 16 8 0 (-8) (-16) (-25)
private def a2 : Fin 7 → ℤ := f7 0 (-8) (-16) (-25) (-33) (-41) (-49)
private def a3 : Fin 7 → ℤ := f7 74 66 58 49 41 33 25
private def a4 : Fin 7 → ℤ := f7 0 (-8) (-16) (-25) (-84) (-41) (-49)
private def a5 : Fin 7 → ℤ := f7 74 66 58 49 41 33 25
private def a6 : Fin 7 → ℤ := f7 25 10 2 0 (-8) (-16) (-25)
private def b0 : Fin 7 → ℤ := f7 613 462 (-147) 256 202 179 188
private def b1 : Fin 7 → ℤ := f7 (-145) (-152) (-159) (-166) (-172) (-179) (-186)
private def b2 : Fin 7 → ℤ := f7 7 0 (-70) (-13) (-70) (-27) (-34)
private def b3 : Fin 7 → ℤ := f7 13 7 0 (-7) (-13) (-20) (-27)
private def b4 : Fin 7 → ℤ := f7 7 0 (-7) (-13) (-20) (-27) (-34)
private def b5 : Fin 7 → ℤ := f7 61 54 47 40 34 27 20
private def b6 : Fin 7 → ℤ := f7 7 0 (-7) (-13) (-20) (-27) (-34)
private def a7 : Fin 7 → ℤ := f7 (-38) 56 0 (-14) 0 17 31
private def a8 : Fin 7 → ℤ := f7 30 (-23) (-36) (-23) (-9) 8 (-49)
private def a9 : Fin 7 → ℤ := f7 (-1547) (-1540) (-1548) (-1540) (-1532) (-1540) (-2589)
private def a10 : Fin 7 → ℤ := f7 0 8 0 8 14 8 16
private def a11 : Fin 7 → ℤ := f7 1400 1392 1400 1407 1400 1407 1415
private def a12 : Fin 7 → ℤ := f7 109 101 109 117 109 117 121
private def a13 : Fin 7 → ℤ := f7 (-8) (-16) (-8) 0 (-8) 0 (-8)
private def b7 : Fin 7 → ℤ := f7 7 6 (-15) (-16) 0 70 86
private def b8 : Fin 7 → ℤ := f7 1 0 (-21) (-5) 11 80 79
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 (-7) 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 2030 1585 1745 1635 1698 1869 2040
private def a15 : Fin 7 → ℤ := f7 208 (-237) (-77) (-187) (-124) 47 218
private def a16 : Fin 7 → ℤ := f7 (-15) (-78) (-62) (-31) (-94) (-78) (-48)
private def a17 : Fin 7 → ℤ := f7 79 63 47 16 0 (-24) (-430)
private def a18 : Fin 7 → ℤ := f7 86 79 56 32 16 (-15) (-31)
private def b14 : Fin 7 → ℤ := f7 225 (-28) (-141) (-246) (-173) (-17) 203
private def b15 : Fin 7 → ℤ := f7 242 (-11) (-124) (-229) (-156) 0 220
private def b16 : Fin 7 → ℤ := f7 272 288 79 255 208 264 210
private def b17 : Fin 7 → ℤ := f7 (-3507) (-3159) (-3167) (-3201) (-3167) (-3183) (-3167)
private def b18 : Fin 7 → ℤ := f7 2895 2879 2895 2744 2872 2888 2935
private def a19 : Fin 7 → ℤ := f7 (-624) (-7) 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 (-451) 0 0 0 (-186) 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-1451) (-1451) (-1451) (-1451) (-1451) (-1451) (-1451)
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 1059 1036 1012 978 965 941 100
private def a24 : Fin 7 → ℤ := f7 142 118 94 71 47 24 0
private def a25 : Fin 7 → ℤ := f7 24 0 (-24) (-47) (-71) (-94) (-118)
private def a26 : Fin 7 → ℤ := f7 142 118 94 71 47 24 0
private def b23 : Fin 7 → ℤ := f7 (-6) 2 (-12) (-20) (-6) (-14) 0
private def b24 : Fin 7 → ℤ := f7 (-6) 8 0 14 0 (-14) 0
private def b25 : Fin 7 → ℤ := f7 14 0 (-14) 0 (-8) 6 (-2)
private def b26 : Fin 7 → ℤ := f7 (-20) (-6) (-14) 0 (-14) (-30) (-72)
private def a27 : Fin 7 → ℤ := f7 97 23 74 0 43 (-31) 19
private def a28 : Fin 7 → ℤ := f7 117 43 93 20 62 (-11) 39
private def a29 : Fin 7 → ℤ := f7 (-80) 0 80 58 33 (-44) (-140)
private def a30 : Fin 7 → ℤ := f7 85 (-1) (-112) (-97) (-119) (-39) 0
private def b27 : Fin 7 → ℤ := f7 81 15 65 0 50 (-15) 35
private def b28 : Fin 7 → ℤ := f7 46 (-20) 31 (-35) 15 (-394) 0
private def b29 : Fin 7 → ℤ := f7 (-154) (-74) 0 (-13) 0 (-112) (-201)
private def b30 : Fin 7 → ℤ := f7 111 (-10) (-162) (-68) (-108) (-7) 73
private def a31 : Fin 7 → ℤ := f7 110 (-1976) 88 56 66 34 44
private def a32 : Fin 7 → ℤ := f7 66 76 44 54 22 32 0
private def a33 : Fin 7 → ℤ := f7 0 (-32) (-22) (-54) (-44) (-76) (-108)
private def a34 : Fin 7 → ℤ := f7 (-290) (-280) (-312) (-302) (-334) (-324) (-356)
private def a35 : Fin 7 → ℤ := f7 302 270 280 248 258 226 236
private def b31 : Fin 7 → ℤ := f7 38 19 19 0 0 (-555) (-43)
private def b32 : Fin 7 → ℤ := f7 (-374) (-374) (-412) (-393) (-412) (-412) (-1240)
private def b33 : Fin 7 → ℤ := f7 455 431 298 412 (-118) 393 374
private def b34 : Fin 7 → ℤ := f7 (-43) (-43) (-62) (-62) (-81) (-81) (-105)
private def b35 : Fin 7 → ℤ := f7 62 38 38 19 19 0 0
private def a36 : Fin 7 → ℤ := f7 79 60 27 0 (-9) 15 (-29)
private def a37 : Fin 7 → ℤ := f7 (-47) (-55) (-125) (-115) (-135) (-111) (-204)
private def a38 : Fin 7 → ℤ := f7 91 71 55 11 3 27 0
private def b36 : Fin 7 → ℤ := f7 (-1583) (-1564) (-1625) (-1620) (-1640) (-1602) (-1607)
private def b37 : Fin 7 → ℤ := f7 38 43 (-19) (-13) (-19) 20 0
private def b38 : Fin 7 → ℤ := f7 76 56 (-40) 0 20 33 38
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
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 43 && s.val == 41))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -30 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 12 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 16 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 4 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -15 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 2 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -40 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 4 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 2 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 3 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 5 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 1 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -8 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 11 * s ^ 2), (7, a16, 0, fun s => 8 * s ^ 2), (3, a17, (-2), fun _ => 0), (43, a18, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1894 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, (-6), fun _ => 0), (13, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a23, 0, fun _ => 0), (6, a24, (-6), fun _ => 0), (34, a25, 0, fun _ => 0), (48, a26, 0, fun s => 5 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1017 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a27, 0, fun _ => 0), (43, a28, 0, fun s => 9 * s ^ 2), (10, a29, 0, fun _ => 0), (32, a30, 0, fun s => 20 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 103 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a31, (-8), fun _ => 0), (4, a32, 0, fun _ => 0), (9, a33, 0, fun _ => 0), (24, a34, 0, fun _ => 0), (34, a35, 0, fun s => 8 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 24 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -28 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 4 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 5 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 5 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 70 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 11 * s ^ 2), (7, b16, 2, fun s => 8 * s ^ 2), (3, b17, 2, fun _ => 0), (43, b18, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 26 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-4), fun _ => 0), (13, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1451 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b23, (-8), fun _ => 0), (6, b24, 4, fun _ => 0), (34, b25, 0, fun _ => 0), (48, b26, 0, fun s => 3 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b27, 0, fun _ => 0), (43, b28, 0, fun s => 11 * s ^ 2), (10, b29, 0, fun _ => 0), (32, b30, 0, fun s => 20 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 3 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b31, 0, fun _ => 0), (4, b32, 0, fun _ => 0), (9, b33, 0, fun _ => 0), (24, b34, 0, fun _ => 0), (34, b35, 0, fun s => 8 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 24 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -1543 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 231249 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 226334 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_43_41 : q 43 ≠ 41) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 43 && (q i).val == 41)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 41) = false := beq_false_of_ne (fun e => hne_43_41 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 457583 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -30 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : m3 (q 13) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m4 (q 14) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 4 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -15 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 2 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -40 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (4 * Sx q 6 ^ 2 + 2 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx0 3 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (5 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2) ≤ -8 := by
    convert chainVal_zero_le_dpList xq sx1 (-8) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 43)) - (11 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 1894 := by
    convert chainVal_zero_le_dpList xq sx2 1894 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 34) + a22 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a23 (xq 13) + a24 (xq 6) + a25 (xq 34) + a26 (xq 48)) - (5 * Sx q 7 ^ 2) ≤ 1017 := by
    convert chainVal_zero_le_dpList xq sx4 1017 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) - (9 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 103 := by
    convert chainVal_zero_le_dpList xq sx5 103 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a31 (xq 14) + a32 (xq 4) + a33 (xq 9) + a34 (xq 24) + a35 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -28 := by
    convert chainVal_zero_le_dpList xq sx7 (-28) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (4 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy0 5 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (5 * Sy q 9 ^ 2) ≤ 70 := by
    convert chainVal_zero_le_dpList yq sy1 70 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 43)) - (11 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 26 := by
    convert chainVal_zero_le_dpList yq sy2 26 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ -1451 := by
    convert chainVal_zero_le_dpList yq sy3 (-1451) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b23 (yq 13) + b24 (yq 6) + b25 (yq 34) + b26 (yq 48)) - (3 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) - (11 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy5 3 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b31 (yq 14) + b32 (yq 4) + b33 (yq 9) + b34 (yq 24) + b35 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -1543 := by
    convert chainVal_zero_le_dpList yq sy7 (-1543) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13)) + (m4 (q 14)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 43)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 13) + a24 (xq 6) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) + (a31 (xq 14) + a32 (xq 4) + a33 (xq 9) + a34 (xq 24) + a35 (xq 34)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 43)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 13) + b24 (yq 6) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) + (b31 (yq 14) + b32 (yq 4) + b33 (yq 9) + b34 (yq 24) + b35 (yq 34)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a32 (xq 4) + b32 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a24 (xq 6) + b19 (yq 6) + b24 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a33 (xq 9) + b33 (yq 9)) + (a29 (xq 10) + b29 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a23 (xq 13) + b20 (yq 13) + b23 (yq 13)) + (m4 (q 14) + a3 (xq 14) + a11 (xq 14) + a31 (xq 14) + b3 (yq 14) + b11 (yq 14) + b31 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + (m11 (q 21) + a27 (xq 21) + b27 (yq 21)) + (m13 (q 22)) + 0 + (a34 (xq 24) + b34 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a30 (xq 32) + b5 (yq 32) + b12 (yq 32) + b30 (yq 32)) + (m8 (q 33)) + (a21 (xq 34) + a25 (xq 34) + a35 (xq 34) + b21 (yq 34) + b25 (yq 34) + b35 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a38 (xq 38) + b6 (yq 38) + b13 (yq 38) + b38 (yq 38)) + 0 + 0 + 0 + 0 + (m12 (q 43) + a18 (xq 43) + a28 (xq 43) + b18 (yq 43) + b28 (yq 43)) + 0 + (m14 (q 45)) + 0 + 0 + (a22 (xq 48) + a26 (xq 48) + b22 (yq 48) + b26 (yq 48)) = _; abel
  have hbud : (6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 4 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 2 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 6 ^ 2 + 2 * Sx q 3 ^ 2 + 5 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2 + 11 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 5 * Sx q 7 ^ 2 + 9 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 4 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2 + 5 * Sy q 9 ^ 2 + 11 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 3 * Sy q 7 ^ 2 + 11 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 176 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-8093) (-6557) (-6226) 62 (-5707) 1 (-6585)) (f7 (-2817) 0 0 0 66976 (-5675) 0) (f7 1 1 (-6545) 67808 (-5884) 68640 61152) (f7 0 (-4993) 115776 (-4072) (-1797) 1 50240) (f7 (-8093) 81952 (-8093) 8221 1 (-2348) (-2744)) (f7 116928 (-8093) (-1729) 459 78624 (-8093) 118080) (f7 (-8093) 65312 71136 485 (-8093) 129600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 32979 36818 0 0) (f7 0 29468 19371 16300 19148 29132 0) (f7 37188 19484 11229 9661 11229 19136 37040) (f7 33255 16518 9661 8093 9661 16416 33063) (f7 37407 19517 11229 9661 11229 19170 37171) (f7 0 29594 19505 16426 19282 29266 0) (f7 0 0 37618 33515 37890 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 2169 1977 0 0) (f7 0 3001 2553 2233 2041 1977 0) (f7 3769 3193 2745 2425 2233 2169 2233) (f7 4089 3513 3065 2745 2553 2489 2553) (f7 4537 3961 3513 3193 3001 2937 3001) (f7 0 4537 4089 3769 3577 3513 0) (f7 0 0 4793 4473 4281 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 224 196 0 0) (f7 0 132 112 (-684) 112 84 0) (f7 (-423) 112 (-2177) (-4125) 28 0 (-28)) (f7 112 28 0 (-6482) 0 (-28) (-56)) (f7 84 0 (-2180) 0 (-2052) 0 (-84)) (f7 0 28 0 28 0 28 0) (f7 0 0 (-531) 56 (-28) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 4260 4176 0 0) (f7 0 4288 4204 3296 4092 4064 0) (f7 4344 4204 4120 4092 1497 4036 4064) (f7 4316 3225 (-35) 4064 4092 4064 4092) (f7 4288 4204 2299 0 4120 4092 4120) (f7 0 4176 4148 4120 4092 4120 0) (f7 0 0 4064 4036 4008 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 6895 7791 0 0) (f7 0 4719 5103 5743 6639 7791 0) (f7 3695 3823 4207 4847 5743 6895 8303) (f7 3055 3183 3567 4207 5103 6255 7663) (f7 2671 2799 3183 3823 4719 5871 7279) (f7 0 2671 3055 3695 4591 5743 0) (f7 0 0 3183 3823 4719 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 4800 3456 0 0) (f7 0 7680 5568 3840 2496 1536 0) (f7 9600 7104 4992 3264 1920 960 384) (f7 9408 6912 4800 3072 1728 768 192) (f7 9600 7104 4992 3264 1920 960 384) (f7 0 7680 5568 3840 2496 1536 0) (f7 0 0 6528 4800 3456 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 12544 12800 0 0) (f7 0 10240 9472 9216 9472 10240 0) (f7 8704 7424 6656 6400 6656 7424 8704) (f7 6400 5120 4352 4096 4352 5120 6400) (f7 4608 3328 2560 2304 2560 3328 4608) (f7 0 2048 1280 1024 1280 2048 0) (f7 0 0 512 256 512 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 2247 1634 0 0) (f7 0 (-231) 1838 1226 613 409 0) (f7 3268 (-4409) (-10995) (-13734) 0 (-204) 0) (f7 (-158) 1226 204 (-409) (-13550) (-5433) (-204)) (f7 1634 (-4311) (-10863) (-613) (-817) (-3659) 0) (f7 0 409 (-4975) (-409) (-613) 409 0) (f7 0 0 0 (-204) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 550 1290 0 0) (f7 0 885 (-4492) 1838 (-3996) 1021 0) (f7 2334 2451 (-10382) (-13121) (-10109) 409 613) (f7 2860 (-4594) 817 (-15949) 0 204 193) (f7 2247 (-3066) (-10250) (-12989) (-204) 0 613) (f7 0 1021 409 204 0 1021 0) (f7 0 0 613 409 613 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 927 (-4353) 0 0) (f7 0 (-2187) 134 613 357 (-1851) 0) (f7 (-4723) 21 533 1150 869 369 881) (f7 (-3382) 395 (-524) 1524 1242 730 (-3190)) (f7 500 (-12) 500 1012 730 336 (-4706)) (f7 0 (-2313) 0 500 223 240 0) (f7 0 0 (-5153) (-3642) (-5425) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 12 0 0 0) (f7 0 (-240) (-223) (-500) 0 512 0) (f7 176 (-336) (-730) (-3953) (-500) 12 (-500)) (f7 (-369) (-730) (-3953) (-730) (-3953) (-628) 12) (f7 (-881) (-369) (-869) (-1150) (-638) (-21) 491) (f7 0 143 (-357) (-638) (-134) 378 0) (f7 0 0 (-415) (-927) (-1942) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2615) (-240) 0 0) (f7 0 (-463) 113 689 336 (-228) 0) (f7 518 0 576 1152 912 348 (-228)) (f7 (-2891) 246 822 837 1413 710 134) (f7 430 (-33) 543 261 778 314 578) (f7 0 (-501) (-21) 433 202 (-1622) 0) (f7 0 0 (-597) (-143) 433 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 143 597 0 0) (f7 0 262 (-202) (-619) 21 501 0) (f7 (-578) (-314) (-2524) (-261) (-2524) 33 (-430)) (f7 (-134) (-837) (-4444) (-6364) (-4444) (-246) 58) (f7 228 (-348) (-2524) (-4444) (-576) 0 (-518)) (f7 0 228 (-336) (-689) (-113) 463 0) (f7 0 0 240 (-393) 463 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 303 662 0 0) (f7 0 (-202) 502 1007 737 (-331) 0) (f7 (-202) 502 (-284) (-1692) (-284) 737 33) (f7 (-149) 555 (-1692) 4224 (-1692) 481 (-1286)) (f7 84 368 (-284) (-988) (-284) 704 (-2418)) (f7 0 (-336) 368 471 704 (-464) 0) (f7 0 0 (-2864) (-1737) (-3137) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 233 336 0 0) (f7 0 0 (-704) (-1808) (-912) 336 0) (f7 0 (-704) (-2816) (-6402) (-4226) (-704) (-84)) (f7 223 (-2026) (-6402) 1692 (-3520) (-1408) 149) (f7 (-33) (-1282) (-4226) (-6402) (-4226) (-704) 202) (f7 0 (-33) (-737) (-1935) (-704) 202 0) (f7 0 0 (-662) (-303) 202 0 0)
private def a0 : Fin 7 → ℤ := f7 0 (-29) (-58) (-627) (-1307) (-145) (-175)
private def a1 : Fin 7 → ℤ := f7 29 0 (-29) (-58) (-87) (-116) (-145)
private def a2 : Fin 7 → ℤ := f7 (-6367) (-6396) (-6803) (-6454) (-6944) (-6513) (-6542)
private def a3 : Fin 7 → ℤ := f7 7012 6983 6953 1359 6895 6866 6837
private def a4 : Fin 7 → ℤ := f7 58 29 0 (-29) (-499) (-87) (-116)
private def a5 : Fin 7 → ℤ := f7 (-92) (-121) (-150) (-179) (-208) (-237) (-324)
private def a6 : Fin 7 → ℤ := f7 29 0 (-29) (-58) (-348) (-116) (-145)
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 (-3999) 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 5655 5655 5655 5655 5599 5655 5655
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 (-5655) (-5655) (-6006) (-5655) (-5655) (-5655) (-5655)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 49 (-95) (-263) (-239) (-120) 0 (-144)
private def a8 : Fin 7 → ℤ := f7 218 74 (-95) (-239) (-120) 0 24
private def a9 : Fin 7 → ℤ := f7 241 246 241 236 244 236 (-3863)
private def a10 : Fin 7 → ℤ := f7 5 0 (-367) (-13) (-18) (-23) (-27)
private def a11 : Fin 7 → ℤ := f7 4 (-1) (-6) 2 (-3) (-23) 0
private def a12 : Fin 7 → ℤ := f7 (-3) (-8) 0 (-5) (-13) (-18) (-23)
private def a13 : Fin 7 → ℤ := f7 8 (-10) (-18) (-10) (-15) (-7) (-15)
private def b7 : Fin 7 → ℤ := f7 168 (-348) (-536) (-572) (-608) 36 0
private def b8 : Fin 7 → ℤ := f7 319 388 200 164 128 772 736
private def b9 : Fin 7 → ℤ := f7 120 96 72 48 24 0 (-24)
private def b10 : Fin 7 → ℤ := f7 15 (-9) (-33) (-305) (-80) (-104) (-128)
private def b11 : Fin 7 → ℤ := f7 72 48 24 0 (-24) (-48) (-72)
private def b12 : Fin 7 → ℤ := f7 (-143) (-167) (-191) (-215) (-239) (-263) (-287)
private def b13 : Fin 7 → ℤ := f7 120 48 24 48 24 0 (-24)
private def a14 : Fin 7 → ℤ := f7 131 (-241) 0 (-244) (-131) (-375) (-263)
private def a15 : Fin 7 → ℤ := f7 71 (-173) (-61) (-304) (-192) (-436) (-323)
private def a16 : Fin 7 → ℤ := f7 805 227 259 320 128 192 410
private def a17 : Fin 7 → ℤ := f7 0 (-64) (-128) (-192) (-161) (-97) (-161)
private def b14 : Fin 7 → ℤ := f7 8906 8125 9045 8712 8773 7821 9360
private def b15 : Fin 7 → ℤ := f7 (-1282) (-1280) 273 (-60) 0 (-952) 588
private def b16 : Fin 7 → ℤ := f7 4090 4099 3817 3881 4269 4434 4443
private def b17 : Fin 7 → ℤ := f7 (-4602) (-3898) (-3849) (-3882) (-3283) (-2835) (-2387)
private def a18 : Fin 7 → ℤ := f7 2337 2337 2239 2337 2337 2337 0
private def a19 : Fin 7 → ℤ := f7 (-2337) (-3970) (-2337) (-2337) (-2337) (-3736) (-5668)
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 4647 4647 4647 4647 4647 4647 4647
private def b21 : Fin 7 → ℤ := f7 (-4647) (-4647) (-4647) (-4647) (-4647) (-4647) (-4647)
private def a22 : Fin 7 → ℤ := f7 3398 6069 6025 5938 5894 5702 5657
private def a23 : Fin 7 → ℤ := f7 0 (-44) (-131) (-176) (-263) (-307) (-499)
private def a24 : Fin 7 → ℤ := f7 323 131 87 0 (-44) (-131) (-176)
private def a25 : Fin 7 → ℤ := f7 (-445) 131 44 0 (-87) (-131) (-707)
private def b22 : Fin 7 → ℤ := f7 778 933 1001 0 1225 1281 1448
private def b23 : Fin 7 → ℤ := f7 (-613) (-446) (-390) (-223) (-167) (-98) 56
private def b24 : Fin 7 → ℤ := f7 (-68) 0 56 223 279 446 503
private def b25 : Fin 7 → ℤ := f7 (-1057) (-223) (-167) 0 56 125 (-376)
private def a26 : Fin 7 → ℤ := f7 1427 3104 320 4076 5708 2978 10913
private def a27 : Fin 7 → ℤ := f7 (-5652) (-5332) (-5182) (-5310) (-5215) (-5458) (-5523)
private def a28 : Fin 7 → ℤ := f7 2419 2354 2111 2206 2006 2228 2548
private def b26 : Fin 7 → ℤ := f7 973 1476 (-1195) 3898 4315 9201 12778
private def b27 : Fin 7 → ℤ := f7 0 184 240 424 424 286 286
private def b28 : Fin 7 → ℤ := f7 (-286) (-424) (-907) (-240) (-184) 0 50
private def a29 : Fin 7 → ℤ := f7 67 67 33 33 33 0 0
private def a30 : Fin 7 → ℤ := f7 160 160 126 126 93 33 0
private def a31 : Fin 7 → ℤ := f7 (-126) (-126) (-126) (-160) (-160) (-219) (-252)
private def a32 : Fin 7 → ℤ := f7 (-959) (-959) (-992) (-992) (-1026) (-1085) (-1119)
private def a33 : Fin 7 → ℤ := f7 1152 1093 1059 1026 1026 992 992
private def b29 : Fin 7 → ℤ := f7 125 84 129 0 (-96) (-224) (-178)
private def b30 : Fin 7 → ℤ := f7 165 124 82 128 0 46 (-82)
private def b31 : Fin 7 → ℤ := f7 82 (-46) (-142) (-270) (-2356) (-353) (-307)
private def b32 : Fin 7 → ℤ := f7 (-353) (-394) (-435) (-389) (-517) (-472) (-600)
private def b33 : Fin 7 → ℤ := f7 472 344 247 119 165 37 82
private def a34 : Fin 7 → ℤ := f7 325 255 70 0 (-70) 129 59
private def a35 : Fin 7 → ℤ := f7 266 196 11 (-59) (-129) 70 0
private def a36 : Fin 7 → ℤ := f7 255 185 0 (-70) (-139) 59 (-11)
private def b34 : Fin 7 → ℤ := f7 (-7) 37 (-44) 0 (-44) 284 329
private def b35 : Fin 7 → ℤ := f7 (-7) 37 (-44) 0 44 373 329
private def b36 : Fin 7 → ℤ := f7 0 (-85) (-37) (-82) (-153) 291 336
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
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 21 && s.val == 14))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 1913 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 7 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 4092 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 2543 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 51 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 209 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 7 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 3 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 40 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 1 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 8 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 12 * s ^ 2), (7, a16, 0, fun s => 32 * s ^ 2), (3, a17, 2, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -341 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-6), fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 0, fun _ => 0), (6, a23, (-6), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 48 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 5588 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a26, 4, fun s => 80 * s ^ 2), (10, a27, 0, fun _ => 0), (32, a28, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, (-8), fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 256 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 40 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 5 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 21 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 12 * s ^ 2), (7, b16, 2, fun s => 32 * s ^ 2), (3, b17, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 9342 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, (-4), fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, (-8), fun _ => 0), (6, b23, 4, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 41 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1284 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b26, 6, fun s => 80 * s ^ 2), (10, b27, 0, fun _ => 0), (32, b28, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1157 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 0, fun _ => 0), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (24, b32, 0, fun _ => 0), (34, b33, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -94 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b34, 0, fun _ => 0), (25, b35, 0, fun _ => 0), (38, b36, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 329 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 981126 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 823330 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_21_14 : q 21 ≠ 14) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 21 && (q i).val == 14)) = true := by
      by_cases hi : i = 21
      · subst hi; have : ((q 21).val == 14) = false := beq_false_of_ne (fun e => hne_21_14 (Fin.ext e)); simp [this]
      · have : (i.val == 21) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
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
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1804456 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 1913 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 7 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 4092 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 2543 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : m4 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 51 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 209 := by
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
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (7 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx0 3 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (40 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList xq sx1 8 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (12 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ -341 := by
    convert chainVal_zero_le_dpList xq sx2 (-341) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (48 * Sx q 7 ^ 2) ≤ 5588 := by
    convert chainVal_zero_le_dpList xq sx4 5588 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) - (80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_41]; ring
  have hcx_6 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 256 := by
    convert chainVal_zero_le_dpList xq sx7 256 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (40 * Sy q 9 ^ 2 + 5 * Sy q 3 ^ 2) ≤ 21 := by
    convert chainVal_zero_le_dpList yq sy1 21 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (12 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 9342 := by
    convert chainVal_zero_le_dpList yq sy2 9342 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (41 * Sy q 7 ^ 2) ≤ 1284 := by
    convert chainVal_zero_le_dpList yq sy4 1284 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) - (80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 1157 := by
    convert chainVal_zero_le_dpList yq sy5 1157 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_41]; ring
  have hcy_6 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ -94 := by
    convert chainVal_zero_le_dpList yq sy6 (-94) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 329 := by
    convert chainVal_zero_le_dpList yq sy7 329 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 21) + a27 (xq 10) + a28 (xq 32)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 21) + b27 (yq 10) + b28 (yq 32)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) + (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a31 (xq 9) + b31 (yq 9)) + (a27 (xq 10) + b27 (yq 10)) + 0 + (a34 (xq 12) + b34 (yq 12)) + (m4 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (a26 (xq 21) + b26 (yq 21)) + (m12 (q 22)) + 0 + (a32 (xq 24) + b32 (yq 24)) + (a35 (xq 25) + b35 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a28 (xq 32) + b5 (yq 32) + b12 (yq 32) + b28 (yq 32)) + (m9 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a33 (xq 34) + b20 (yq 34) + b24 (yq 34) + b33 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a36 (xq 38) + b6 (yq 38) + b13 (yq 38) + b36 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 7 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 51 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 7 * Sx q 3 ^ 2 + 40 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2 + 12 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 48 * Sx q 7 ^ 2 + 80 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 40 * Sy q 9 ^ 2 + 5 * Sy q 3 ^ 2 + 12 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 41 * Sy q 7 ^ 2 + 80 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase g 32 ≠ (0, 3) and g 13 ≠ (4, 6). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) → g 43 = (5, 6) → g 21 = (2, 0) →
  g 32 ≠ (0, 3) → g 13 ≠ (4, 6) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 32 ≠ (0, 3) and g 13 = (4, 6). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) → g 43 = (5, 6) → g 21 = (2, 0) →
  g 32 ≠ (0, 3) → g 13 = (4, 6) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 32 = (0, 3). -/
def H3 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) → g 43 = (5, 6) → g 21 = (2, 0) →
  g 32 = (0, 3) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27
  by_cases h43 : g 43 = (5, 6)
  · by_cases h21 : g 21 = (2, 0)
    · by_cases h32 : g 32 = (0, 3)
      · exact h3 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h32
      · by_cases h13 : g 13 = (4, 6)
        · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h32 h13
        · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h32 h13
    · let q := toPerm g hinj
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
      have hq27 : q 27 = 2 := Fin.ext (by simp [hq, h27])
      have hq43 : q 43 = 41 := Fin.ext (by simp [hq, h43])
      have hne_21_14 : q 21 ≠ 14 := fun e => h21 (by
        have hv : 7 * (g 21).1.val + (g 21).2.val = 14 := congrArg Fin.val e
        have hlt := (g 21).2.isLt; ext <;> (try simp) <;> omega)
      exact L1.bound q hq11 hq17 hq19 hq20 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_21_14
  · let q := toPerm g hinj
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
    have hq27 : q 27 = 2 := Fin.ext (by simp [hq, h27])
    have hne_43_41 : q 43 ≠ 41 := fun e => h43 (by
      have hv : 7 * (g 43).1.val + (g 43).2.val = 41 := congrArg Fin.val e
      have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
    exact L0.bound q hq11 hq17 hq19 hq20 hq23 hq27 hq29 hq35 hq39 hq41 hq44 hq47 hne_43_41

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
