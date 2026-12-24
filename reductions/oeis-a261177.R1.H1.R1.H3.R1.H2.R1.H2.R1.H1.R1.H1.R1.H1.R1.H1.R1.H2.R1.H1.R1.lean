import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1: pins g 43=(2,0), g 21=(4,6), g 27=(5,6), splits g 9=(5,1) vs (4,0). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-234802) (-210226) (-273722) (-213994) (-191865) 0 1) (f7 (-108093) (-132533) 0 (-178879) 1071616 0 1) (f7 0 50333 (-208731) 1084928 (-186559) 1098240 978432) (f7 1 (-188590) 1852416 (-200238) (-133291) 1 1) (f7 (-234802) 1311232 (-234802) 1 0 (-143470) 1) (f7 1870848 (-234802) (-145162) (-94326) 1257984 (-234802) 1889280) (f7 (-234802) 1 1138176 (-95717) (-234802) 2073600 (-179995))
private def V : Fin 49 → ℤ := f49 (f7 0 0 698403 633852 697983 0 0) (f7 0 575370 413375 366761 412955 574950 0) (f7 695468 413375 284978 259890 284978 412271 698654) (f7 635213 368503 259890 234802 259890 368592 636334) (f7 705388 416091 284978 259890 284978 414987 701047) (f7 0 580421 415407 368792 414987 576981 914551) (f7 0 0 706982 640934 710062 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 9216 4096 1024 0 0) (f7 0 17408 10240 5120 2048 1024 0) (f7 29696 20480 13312 8192 5120 4096 5120) (f7 34816 25600 18432 13312 10240 9216 10240) (f7 41984 32768 25600 20480 17408 16384 17408) (f7 0 41984 34816 29696 26624 25600 26624) (f7 0 0 46080 40960 37888 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 2264 1132 (-4794) 0 0) (f7 0 1510 377 0 (-377) 0 0) (f7 1510 377 (-755) (-1132) (-755) (-377) 0) (f7 1132 (-15394) (-1132) (-104954) (-71837) (-17413) 377) (f7 755 (-377) (-755) (-1132) (-755) 377 755) (f7 0 0 (-377) 0 377 1510 377) (f7 0 0 0 377 755 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 1887 755 377 0 0) (f7 0 1132 0 (-13520) (-755) (-377) 0) (f7 1132 0 (-1132) (-1510) (-1132) (-755) (-1687)) (f7 755 (-15771) (-1510) (-105331) (-1510) (-377) 0) (f7 377 (-755) (-37442) (-1510) (-34698) 0 377) (f7 0 (-377) (-755) (-377) 0 1132 0) (f7 0 0 (-377) 0 377 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 313 10553 24889 0 0) (f7 0 (-24263) (-18119) (-7879) 6457 24889 0) (f7 (-40647) (-38599) (-32455) (-22215) (-7879) 10553 33081) (f7 (-50887) (-48839) (-42695) (-32455) (-18119) 313 22841) (f7 (-57031) (-54983) (-48839) (-38599) (-24263) (-5831) 16697) (f7 0 (-57031) (-50887) (-40647) (-26311) (-7879) 14649) (f7 0 0 (-48839) (-38599) (-24263) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 2719 0 2719 0 0) (f7 0 13326 5169 (-59379) 0 2719 0) (f7 29639 (-45050) 7888 0 (-2719) (-5438) (-2719)) (f7 37795 24201 (-171403) 2719 (-5438) (-8157) (-5438)) (f7 (-1297) (-45373) (-127752) 5438 (-2719) (-55295) (-2719)) (f7 0 46221 (-55295) (-76502) (-55295) 2719 5438) (f7 0 0 22533 27189 19032 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 10607 7888 10607 0 0) (f7 0 16044 7888 5169 2450 5169 0) (f7 32358 18763 (-210398) (-270538) (-269) 2450 0) (f7 40514 (-132713) 13326 (-330203) 2450 (-269) 2450) (f7 54109 (-87987) (-202835) (-262976) 5169 2450 5169) (f7 0 (-30655) (-111604) (-150219) 13326 (-44061) 13326) (f7 0 0 (-533) (-19714) 26920 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 204800 200704 204800 0 0) (f7 0 163840 151552 147456 151552 163840 0) (f7 139264 118784 106496 102400 106496 118784 139264) (f7 102400 81920 69632 65536 69632 81920 102400) (f7 73728 53248 40960 36864 40960 53248 73728) (f7 0 32768 20480 16384 20480 32768 53248) (f7 0 0 8192 4096 8192 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 17169 58771 52919 0 0) (f7 0 47017 35263 (-58785) 33329 29410 0) (f7 47017 27427 15672 (-205859) 15672 (-61983) 21574) (f7 35263 (-71715) 3918 0 3918 (-89958) 17656) (f7 31345 11754 0 (-3918) (-155507) 11754 21574) (f7 0 15672 3918 0 3918 958 33329) (f7 0 0 15672 11754 15672 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 37664 32249 41165 0 0) (f7 0 35263 23509 19590 (-74718) 17656 0) (f7 11260 15672 3918 0 (-169655) 5902 9820) (f7 23509 3918 (-7836) (-11754) (-7836) 1984 5902) (f7 19590 0 (-170342) (-215220) (-167262) (-74060) 9820) (f7 0 3918 (-7836) (-11754) (-7836) (-10797) 21574) (f7 0 0 3918 0 3918 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 10908 (-51873) 11328 0 0) (f7 0 (-5476) 2716 10282 3136 (-4371) 0) (f7 (-72016) 2716 10908 (-9686) 10908 3821 12013) (f7 (-53234) 8192 16384 (-26070) 16384 8192 (-54355)) (f7 (-81936) 0 8192 (-9686) 8192 1105 (-77595)) (f7 0 (-39913) 685 8192 1105 (-7087) 1105) (f7 0 0 (-83531) 0 8192 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-8192) 0 7507 0 0) (f7 0 7087 (-1105) (-8192) (-685) 7507 0) (f7 (-14397) (-1105) (-8192) 0 (-8192) 0 0) (f7 (-3821) (-8192) (-16384) (-8192) (-16384) (-8192) 0) (f7 (-12013) (-3821) (-10908) (-2716) (-10908) (-2716) (-19976)) (f7 0 4371 (-3136) (-10282) (-2716) 5476 13668) (f7 0 0 (-11328) (-3136) (-10908) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-9216) 0 0 0) (f7 0 (-18432) (-9216) 0 (-8796) (-17327) 0) (f7 (-18432) (-9216) (-2716) (-29810) 420 (-8111) (-17327)) (f7 (-11932) (-2716) (-11932) (-2716) 7605 (-7953) (-17169)) (f7 (-21148) (-11932) (-2716) 6500 (-11378) (-10827) (-7953)) (f7 0 (-16677) (-11247) (-5260) (-10827) (-20043) (-10827)) (f7 0 0 (-5260) (-14476) (-5260) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 5260 14476 5260 0 0) (f7 0 20043 10827 2716 11247 16677 0) (f7 7953 10827 (-28199) (-58919) (-28199) 11932 21148) (f7 17169 1611 (-58919) 1611 11932 2716 11932) (f7 17327 8111 (-420) (-58919) (-28199) 9216 18432) (f7 0 17327 8796 0 9216 18432 (-43884)) (f7 0 0 0 9216 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 9547 11514 10127 0 0) (f7 0 5614 7580 (-67137) 8160 6193 0) (f7 5614 (-50808) (-127632) 4226 6193 4226 5524) (f7 3647 5614 3647 (-207561) 4226 6193 7491) (f7 1967 0 1967 (-162400) (-120327) 4226 9405) (f7 0 (-1967) 0 (-1674) (-3640) (-1674) 4226) (f7 0 0 (-1967) (-3640) (-5607) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 3640 1674 0 0 0) (f7 0 (-7438) (-2260) (-111317) (-1967) 0 0) (f7 (-11371) (-9405) (-4226) (-264456) (-3933) (-5614) (-3933)) (f7 (-9458) (-8160) (-6193) (-323563) (-5614) (-7580) (-5614)) (f7 (-7491) (-6193) (-8160) (-6193) (-237172) (-5614) (-7580)) (f7 0 (-8160) (-10127) (-11514) (-9547) (-7580) (-5614)) (f7 0 0 (-12093) (-13480) (-11514) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 2031 1030 12224 0 0) (f7 0 2031 13295 12294 16735 (-5431) 0) (f7 (-30717) 13295 24559 13295 5471 16735 (-33903)) (f7 (-712) 10552 13295 0 13295 10463 (-801)) (f7 0 11264 0 0 (-1155) 11684 710) (f7 0 0 11264 10262 11684 420 0) (f7 0 0 0 (-1002) 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-420) 1002 0 0 0) (f7 0 (-420) (-18138) (-10262) (-11264) 0 0) (f7 (-710) (-11684) (-69452) (-104268) (-2031) (-11264) 0) (f7 801 (-10463) (-104268) (-2031) (-13295) (-10552) 712) (f7 (-5471) (-16735) (-5471) (-13295) (-69452) (-13295) (-2031)) (f7 0 (-5471) (-16735) (-12294) (-19749) (-2031) 9233) (f7 0 0 (-12224) (-1030) (-2031) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-80358) (-80358) (-83383) (-86974) (-96322) (-86974) (-86974)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-62095)
private def a2 : Fin 7 → ℤ := f7 0 0 (-3804) 0 (-5781) 0 0
private def a3 : Fin 7 → ℤ := f7 128082 128082 128082 128082 128082 128082 128082
private def a4 : Fin 7 → ℤ := f7 (-128082) (-128082) (-131874) (-128082) (-133863) (-128082) (-128082)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 (-893) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 (-40615) 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 (-5359) 0 0
private def a7 : Fin 7 → ℤ := f7 9038 6244 2678 2686 2695 2703 2711
private def a8 : Fin 7 → ℤ := f7 6335 3541 (-25) (-16) (-8) 0 8
private def a9 : Fin 7 → ℤ := f7 216 (-655) (-1526) (-2397) (-1815) (-2686) (-5373)
private def a10 : Fin 7 → ℤ := f7 871 0 (-871) (-2032) (-2613) (-2322) (-2902)
private def a11 : Fin 7 → ℤ := f7 2321 1740 1160 579 (-1) (-582) 0
private def a12 : Fin 7 → ℤ := f7 1160 289 871 0 (-871) (-1742) (-2613)
private def a13 : Fin 7 → ℤ := f7 0 (-871) (-1742) (-2613) (-3484) (-2902) (-3773)
private def b7 : Fin 7 → ℤ := f7 6762 4067 1372 0 (-1372) 5997 4624
private def b8 : Fin 7 → ℤ := f7 3619 2695 0 (-1372) (-2745) 4624 3252
private def b9 : Fin 7 → ℤ := f7 73504 73504 73504 73504 73504 73504 58659
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-73504) (-73504) (-73504) (-73504) (-73504) (-73504) (-73504)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 (-23504) (-57074) (-25849) (-28436) (-28242) (-30780) (-30586)
private def a15 : Fin 7 → ℤ := f7 3252 32963 33157 25154 30764 28226 28420
private def a16 : Fin 7 → ℤ := f7 31809 28737 28042 26344 25648 25266 24727
private def a17 : Fin 7 → ℤ := f7 (-14247) (-3991) (-1024) 0 1352 (-6022) (-32132)
private def a18 : Fin 7 → ℤ := f7 (-157412) (-156388) (-153421) (-150454) (-147487) (-144415) (-143391)
private def a19 : Fin 7 → ℤ := f7 117397 98762 119774 122741 125813 128780 131418
private def b14 : Fin 7 → ℤ := f7 (-565) (-21725) 0 (-4274) (-3080) (-3571) (-2311)
private def b15 : Fin 7 → ℤ := f7 2515 2620 3080 (-1194) 0 (-490) 769
private def b16 : Fin 7 → ℤ := f7 4104 2048 1024 0 994 1989 2983
private def b17 : Fin 7 → ℤ := f7 44843 49963 52930 52168 53350 54374 53320
private def b18 : Fin 7 → ℤ := f7 (-15306) (-13180) (-10213) (-5093) 27 0 5120
private def b19 : Fin 7 → ℤ := f7 (-57026) (-56002) (-53035) (-64017) (-47942) (-51077) (-39750)
private def a20 : Fin 7 → ℤ := f7 6833 6833 6833 6833 6833 6833 6833
private def a21 : Fin 7 → ℤ := f7 (-19981) (-32792) (-19981) (-19981) (-19981) (-19981) (-47154)
private def a22 : Fin 7 → ℤ := f7 13148 (-14249) 13148 13148 0 13148 13148
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-276888) (-243481) (-243481) (-243536) (-243481) (-243481) (-243481)
private def b21 : Fin 7 → ℤ := f7 0 (-7361) 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 243481 243481 243481 243481 243481 243481 243481
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 228 (-1522) 1750 0 (-643) 759 (-991)
private def a26 : Fin 7 → ℤ := f7 (-4413) (-6163) (-6807) (-5405) (-7155) (-3883) (-5633)
private def a27 : Fin 7 → ℤ := f7 2374 1377 1720 0 (-996) (-654) (-2374)
private def a28 : Fin 7 → ℤ := f7 7110 7452 6456 4736 5078 4082 2362
private def a29 : Fin 7 → ℤ := f7 (-22355) 0 342 (-1377) (-2374) (-2031) (-14069)
private def b25 : Fin 7 → ℤ := f7 (-2506) (-2253) (-409) (-685) 11 1413 3256
private def b26 : Fin 7 → ℤ := f7 (-2097) (-1844) 0 (-275) 420 1822 3665
private def b27 : Fin 7 → ℤ := f7 54170 54512 54855 54932 55275 55617 55695
private def b28 : Fin 7 → ℤ := f7 (-58178) (-58100) (-57758) (-57415) (-57337) (-56995) (-56653)
private def b29 : Fin 7 → ℤ := f7 (-1789) (-762) (-420) (-342) 0 342 (-1369)
private def a30 : Fin 7 → ℤ := f7 (-844) 0 4120 0 (-2153) (-1309) 2811
private def a31 : Fin 7 → ℤ := f7 38466 34346 32193 33036 37157 0 31600
private def a32 : Fin 7 → ℤ := f7 (-6931) (-3089) 2031 142 (-685) (-5120) (-10240)
private def a33 : Fin 7 → ℤ := f7 5120 0 (-4435) (-5262) (-7151) (-2031) 1811
private def b30 : Fin 7 → ℤ := f7 (-24241) (-26208) (-25274) (-27240) (-26306) (-28273) (-27338)
private def b31 : Fin 7 → ℤ := f7 0 (-1967) (-1032) (-2999) (-2065) (-4031) (-3097)
private def b32 : Fin 7 → ℤ := f7 (-11581) (-7493) (-3406) (-2521) (-2462) (-7582) (-12702)
private def b33 : Fin 7 → ℤ := f7 1121 (-3999) (-11659) (-9060) (-11239) (-4088) 0
private def a34 : Fin 7 → ℤ := f7 (-122324) (-122354) (-123339) (-123370) (-179781) (-124385) (-124416)
private def a35 : Fin 7 → ℤ := f7 31 0 (-985) (-1016) (-3208) (-2031) (-56573)
private def a36 : Fin 7 → ℤ := f7 (-7140) (-8125) (-8156) (-9141) (-9171) (-10157) (-11142)
private def a37 : Fin 7 → ℤ := f7 2062 2031 1046 1016 31 0 (-985)
private def a38 : Fin 7 → ℤ := f7 9141 8156 8125 7140 7110 6125 6094
private def b34 : Fin 7 → ℤ := f7 3896 1848 3080 1032 0 (-2048) (-1154)
private def b35 : Fin 7 → ℤ := f7 1032 0 (-2048) (-815) (-2863) (-1631) (-3679)
private def b36 : Fin 7 → ℤ := f7 815 (-1233) (-2265) (-4313) (-3419) (-5128) (-4573)
private def b37 : Fin 7 → ℤ := f7 7374 6342 4294 5526 3478 4711 2663
private def b38 : Fin 7 → ℤ := f7 (-1631) (-3679) (-6656) (-6759) (-6342) (-8390) (-6342)
private def a39 : Fin 7 → ℤ := f7 (-194515) (-194195) (-196777) (-197097) (-196777) (-196226) (-195906)
private def a40 : Fin 7 → ℤ := f7 1391 1711 (-871) (-1191) (-871) (-320) 0
private def a41 : Fin 7 → ℤ := f7 1191 (-520) (-2613) (-1391) (-1071) (-520) (-2118)
private def b39 : Fin 7 → ℤ := f7 (-46436) 2674 0 1514 (-1160) 3094 (-47557)
private def b40 : Fin 7 → ℤ := f7 1542 2674 0 1514 (-1160) 3094 420
private def b41 : Fin 7 → ℤ := f7 2254 (-420) 1094 (-1581) (-448) 0 1133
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
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2)) && (!(i.val == 43 && s.val == 14)) && (!(i.val == 43 && s.val == 41))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 256 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 94 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -363 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 512 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -59079 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 679 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2508 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 1024 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 979 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 17689 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 491 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -1954 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -80358 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 673 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 217 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 6 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 44 * s ^ 2), (7, a16, 0, fun s => 512 * s ^ 2), (3, a17, 4, fun _ => 0), (27, a18, 0, fun _ => 0), (43, a19, 0, fun s => 256 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 17 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, 0, fun _ => 0), (13, a21, 0, fun _ => 0), (27, a22, 0, fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a25, 6, fun _ => 0), (27, a26, 0, fun s => 88 * s ^ 2), (6, a27, (-6), fun _ => 0), (34, a28, 0, fun _ => 0), (48, a29, 0, fun s => 429 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -624 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a30, 0, fun _ => 0), (43, a31, 0, fun s => 249 * s ^ 2), (10, a32, 0, fun _ => 0), (32, a33, 0, fun s => 1280 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 36171 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a34, (-8), fun _ => 0), (4, a35, 0, fun _ => 0), (9, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun s => 512 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -126446 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a39, 0, fun _ => 0), (25, a40, 0, fun _ => 0), (38, a41, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -195906 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 673 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 4627 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 44 * s ^ 2), (7, b16, 2, fun s => 512 * s ^ 2), (3, b17, 4, fun _ => 0), (27, b18, 0, fun _ => 0), (43, b19, 0, fun s => 256 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 639 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, (-2), fun _ => 0), (13, b21, 0, fun _ => 0), (27, b22, 0, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b25, (-6), fun _ => 0), (27, b26, 0, fun s => 88 * s ^ 2), (6, b27, 4, fun _ => 0), (34, b28, 0, fun _ => 0), (48, b29, 0, fun s => 85 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 10 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b30, 0, fun _ => 0), (43, b31, 0, fun s => 788 * s ^ 2), (10, b32, 0, fun _ => 0), (32, b33, 0, fun s => 1280 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -38917 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b34, 0, fun _ => 0), (4, b35, 0, fun _ => 0), (9, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun s => 512 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 217 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b39, 0, fun _ => 0), (25, b40, 0, fun _ => 0), (38, b41, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 4189 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 11148088 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 18582963 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) (hne_43_14 : q 43 ≠ 14) (hne_43_41 : q 43 ≠ 41) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 43 && (q i).val == 14)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 14) = false := beq_false_of_ne (fun e => hne_43_14 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 41)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 41) = false := beq_false_of_ne (fun e => hne_43_41 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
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
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 29731051 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 94 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -363 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -59079 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 679 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 2508 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 979 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 17689 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 491 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -1954 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ -80358 := by
    convert chainVal_zero_le_dpList xq sx0 (-80358) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (673 * Sx q 9 ^ 2 + 217 * Sx q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx1 6 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) - (44 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx2 17 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_0]; ring
  have hcx_3 : (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) - (88 * Sx q 14 ^ 2 + 429 * Sx q 7 ^ 2) ≤ -624 := by
    convert chainVal_zero_le_dpList xq sx4 (-624) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_5 : (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) - (249 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2) ≤ 36171 := by
    convert chainVal_zero_le_dpList xq sx5 36171 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) - (512 * Sx q 5 ^ 2) ≤ -126446 := by
    convert chainVal_zero_le_dpList xq sx6 (-126446) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ -195906 := by
    convert chainVal_zero_le_dpList xq sx7 (-195906) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (673 * Sy q 9 ^ 2) ≤ 4627 := by
    convert chainVal_zero_le_dpList yq sy1 4627 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) - (44 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2) ≤ 639 := by
    convert chainVal_zero_le_dpList yq sy2 639 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_0]; ring
  have hcy_3 : (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) - (88 * Sy q 14 ^ 2 + 85 * Sy q 7 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList yq sy4 10 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_5 : (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) - (788 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2) ≤ -38917 := by
    convert chainVal_zero_le_dpList yq sy5 (-38917) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) - (512 * Sy q 5 ^ 2) ≤ 217 := by
    convert chainVal_zero_le_dpList yq sy6 217 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ 4189 := by
    convert chainVal_zero_le_dpList yq sy7 4189 dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) + (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) + (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) + (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) + (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) + (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) + (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) + (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) + (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a35 (xq 4) + b35 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a20 (xq 6) + a27 (xq 6) + b20 (yq 6) + b27 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a36 (xq 9) + b36 (yq 9)) + (a32 (xq 10) + b32 (yq 10)) + 0 + (a39 (xq 12) + b39 (yq 12)) + (m4 (q 13) + a21 (xq 13) + a25 (xq 13) + b21 (yq 13) + b25 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a34 (xq 14) + b3 (yq 14) + b11 (yq 14) + b34 (yq 14)) + (m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (m13 (q 21) + a30 (xq 21) + b30 (yq 21)) + (m15 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a40 (xq 25) + b40 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m5 (q 27) + a18 (xq 27) + a22 (xq 27) + a26 (xq 27) + b18 (yq 27) + b22 (yq 27) + b26 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a33 (xq 32) + b5 (yq 32) + b12 (yq 32) + b33 (yq 32)) + (m10 (q 33)) + (a23 (xq 34) + a28 (xq 34) + a38 (xq 34) + b23 (yq 34) + b28 (yq 34) + b38 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a41 (xq 38) + b6 (yq 38) + b13 (yq 38) + b41 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a19 (xq 43) + a31 (xq 43) + b19 (yq 43) + b31 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a24 (xq 48) + a29 (xq 48) + b24 (yq 48) + b29 (yq 48)) = _; abel
  have hbud : (256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 94 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 679 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 979 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 491 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 673 * Sx q 9 ^ 2 + 217 * Sx q 3 ^ 2 + 44 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2 + 88 * Sx q 14 ^ 2 + 429 * Sx q 7 ^ 2 + 249 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 673 * Sy q 9 ^ 2 + 44 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2 + 88 * Sy q 14 ^ 2 + 85 * Sy q 7 ^ 2 + 788 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 11264 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-6520) (-3448) (-2084) 16770 (-2132) 1 1) (f7 1 7481 0 0 133952 1 1) (f7 0 1 (-4149) 135616 (-3320) 137280 122304) (f7 1 860 231552 (-1603) 9527 1 2) (f7 (-6520) 163904 (-6520) 25639 20599 5723 47774) (f7 233856 (-6520) 7454 7198 157248 (-6520) 236160) (f7 (-6520) 130624 142272 9388 (-6520) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 63939 56257 64385 0 0) (f7 0 49197 28901 22882 28578 48972 0) (f7 64797 29135 12792 9656 12792 28578 64577) (f7 56902 23333 9656 6520 9656 23107 56691) (f7 65030 29368 12792 9656 12792 28812 64810) (f7 0 49431 29368 23288 29046 49108 0) (f7 0 0 65203 57075 65603 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 2595 1483 1112 0 0) (f7 0 2166 1053 371 0 371 0) (f7 2907 1053 (-5186) (-430) (-371) 0 (-371)) (f7 2029 682 (-430) (-801) (-430) (-59) (-1)) (f7 1658 545 (-59) (-9777) (-59) 312 (-372)) (f7 0 175 (-196) (-59) 312 1111 0) (f7 0 0 173 (-198) 173 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 101 1251 880 0 0) (f7 0 (-193) 313 (-58) (-232) 138 0) (f7 2167 313 (-799) (-1170) (-799) (-232) (-603)) (f7 1796 (-58) (-1170) (-14092) (-1170) (-371) (-234)) (f7 1425 313 (-799) (-1170) (-799) 0 (-605)) (f7 0 (-58) (-429) (-371) 0 371 0) (f7 0 0 (-59) (-430) (-59) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 22892 24172 25964 0 0) (f7 0 19820 20588 21868 23660 25964 0) (f7 17772 18028 18796 20076 21868 24172 26988) (f7 16492 16748 17516 18796 20588 22892 25708) (f7 15724 15980 16748 18028 19820 22124 24940) (f7 0 15724 16492 17772 19564 21868 0) (f7 0 0 16748 18028 19820 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 21588 21210 20842 0 0) (f7 0 22343 16002 20833 20455 20833 0) (f7 24609 15219 21588 0 20078 19700 20078) (f7 25741 23853 21966 20833 19700 19323 19700) (f7 27629 24986 5158 21210 4857 19700 20078) (f7 0 26874 24231 13691 21210 20833 0) (f7 0 0 26119 24231 23098 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 1510 1133 1510 0 0) (f7 0 2265 1133 755 378 755 0) (f7 4531 2643 1510 (-32132) 0 369 0) (f7 2493 3776 1888 (-38928) 369 (-9) (-378)) (f7 4531 (-8080) (-24648) (-31898) (-26529) 369 0) (f7 0 6796 4900 (-14473) (-11725) 1502 0) (f7 0 0 6787 2354 2331 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 25600 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 17408 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 12800) (f7 9216 6656 5120 4608 5120 6656 9216) (f7 0 4096 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 2349 3456 2304 0 0) (f7 0 5376 3456 (-11951) (-8735) 0 0) (f7 (-270) (-10240) (-23065) (-28441) (-768) (-9322) (-768)) (f7 (-646) (-12708) (-28199) (-33575) (-1152) (-1536) (-1152)) (f7 (-270) (-10240) (-22831) (-1152) (-1536) (-1152) (-768)) (f7 0 0 (-10557) (-1536) (-1152) 0 0) (f7 0 0 (-768) (-1152) (-768) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 7296 885 4224 0 0) (f7 0 234 (-8637) (-11130) (-7914) 821 0) (f7 7296 4608 (-21145) 1536 (-20744) 768 1152) (f7 5376 (-10788) (-26279) (-31655) 0 384 768) (f7 1650 2304 (-20911) (-26287) (-20511) 0 1152) (f7 0 1920 768 (-11069) (-7914) 1152 0) (f7 0 0 1152 768 1152 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 145 1107 (-8395) 0 0) (f7 0 (-3576) 1169 2131 1491 (-3350) 0) (f7 (-8807) 935 1959 (-323) 2048 1491 (-8587)) (f7 701 1725 1024 3773 1024 2176 1152) (f7 1725 701 1725 1024 2048 1258 2176) (f7 0 (-323) 701 1725 1024 234 0) (f7 0 0 (-9213) 1024 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1024) 0 0 0) (f7 0 (-234) (-1024) (-1725) (-701) 323 0) (f7 (-3320) (-1258) (-5075) (-8659) (-1725) (-701) (-1725)) (f7 (-1152) (-2176) (-2749) 0 (-8659) (-1725) (-701)) (f7 (-467) (-1491) (-2048) (-8659) (-5075) (-935) 89) (f7 0 (-467) (-1491) (-2131) (-1169) (-145) 0) (f7 0 0 (-467) (-1107) (-145) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 2771 1619 (-6664) 0 0) (f7 0 (-2357) 1619 2771 1942 790 0) (f7 (-7076) 1386 1792 2944 1408 1942 (-6856)) (f7 1152 2304 1152 (-3200) (-896) 1973 (-4410)) (f7 2271 1152 2304 2944 2627 1709 557) (f7 0 (-2591) 1152 1792 1475 843 0) (f7 0 0 1792 (-4794) 1633 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-1633) (-640) (-1792) 0 0) (f7 0 (-843) (-1475) (-1792) (-1152) 0 0) (f7 (-557) (-1709) (-6294) (-10134) (-6294) (-1152) (-2271)) (f7 (-821) (-1973) (-1475) (-1792) (-1152) (-2304) (-1152)) (f7 (-790) (-1942) (-6294) (-10134) (-1792) (-1386) (-234)) (f7 0 (-790) (-1942) (-2771) (-1619) (-467) 0) (f7 0 0 (-790) (-1619) (-2771) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 19075 19075 19075 0 0) (f7 0 19075 19075 19075 19075 19075 0) (f7 19075 19075 19075 19075 19075 19075 19075) (f7 19075 19075 19075 19075 19075 19075 19075) (f7 19075 19075 19075 19075 19075 19075 19075) (f7 0 19075 19075 19075 19075 19075 0) (f7 0 0 19075 19075 19075 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-1408) (-929) (-5724) 0 0) (f7 0 (-1408) 0 479 323 (-1085) 0) (f7 (-1408) 0 1408 (-4563) (-1747) 323 (-1085)) (f7 (-4193) 95 0 1408 (-4563) 306 (-3982)) (f7 (-6369) (-136) (-1747) 1408 1263 89 (-6150)) (f7 0 (-1544) (-136) (-339) (-145) (-1319) 0) (f7 0 0 (-6542) (-1747) (-1553) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 1553 1747 1544 0 0) (f7 0 1319 145 0 (-526) 1544 0) (f7 1319 (-89) (-1263) (-1408) (-7204) (-526) 1544) (f7 1102 (-2769) (-11556) 0 0 (-2543) 1313) (f7 1085 (-1316) (-7204) 0 (-7204) 0 1408) (f7 0 1085 (-323) (-479) (-993) 1408 0) (f7 0 0 289 929 1408 0 0)
private def a0 : Fin 7 → ℤ := f7 102 128 (-83) 40 835 22 1329
private def a1 : Fin 7 → ℤ := f7 102 0 (-102) (-203) (-305) (-406) (-2371)
private def a2 : Fin 7 → ℤ := f7 203 102 0 (-102) (-203) (-305) (-406)
private def a3 : Fin 7 → ℤ := f7 609 508 406 305 203 102 0
private def a4 : Fin 7 → ℤ := f7 1117 1016 914 813 711 609 508
private def a5 : Fin 7 → ℤ := f7 (-406) (-508) (-609) (-711) (-813) (-914) (-1016)
private def a6 : Fin 7 → ℤ := f7 609 508 406 305 203 102 0
private def b0 : Fin 7 → ℤ := f7 3200 2048 1152 512 128 0 128
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-7663)
private def b2 : Fin 7 → ℤ := f7 (-2426) 0 (-839) 0 (-561) 0 0
private def b3 : Fin 7 → ℤ := f7 0 (-5423) 0 0 0 (-4299) 0
private def b4 : Fin 7 → ℤ := f7 6653 6653 6653 6653 6653 6653 6653
private def b5 : Fin 7 → ℤ := f7 (-6653) (-6653) (-6653) (-6653) (-6653) (-6653) (-6653)
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-38) 13 0 13 0 51 38
private def a8 : Fin 7 → ℤ := f7 (-51) 0 (-446) 0 (-13) 38 24
private def a9 : Fin 7 → ℤ := f7 (-141) (-62) (-88) (-84) (-35) (-62) (-5964)
private def a10 : Fin 7 → ℤ := f7 (-26) 0 (-34) (-15) (-42) (-31) (-4)
private def a11 : Fin 7 → ℤ := f7 (-49) (-64) (-53) (-53) (-68) (-42) (-15)
private def a12 : Fin 7 → ℤ := f7 4 (-22) (-11) 0 (-26) 0 26
private def a13 : Fin 7 → ℤ := f7 26 0 11 22 (-4) 22 49
private def b7 : Fin 7 → ℤ := f7 40 0 (-40) (-53) (-93) (-106) (-145)
private def b8 : Fin 7 → ℤ := f7 198 159 (-720) 106 66 53 13
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 12852 12852 12852 12852 12852 12852 12852
private def b11 : Fin 7 → ℤ := f7 (-12852) (-12852) (-12852) (-12852) (-12852) (-12852) (-12852)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 (-1077) (-632) 1244 234 1010 0 776
private def a15 : Fin 7 → ℤ := f7 (-181) (-1191) (-415) (-1425) (-648) (-1658) (-882)
private def a16 : Fin 7 → ℤ := f7 1597 723 339 490 106 490 896
private def a17 : Fin 7 → ℤ := f7 (-256) (-362) (-234) (-595) (-467) (-339) (-979)
private def a18 : Fin 7 → ℤ := f7 (-106) (-234) (-339) (-211) (-317) (-957) (-1341)
private def b14 : Fin 7 → ℤ := f7 27030 26262 27589 26821 27188 25900 27747
private def b15 : Fin 7 → ℤ := f7 1130 362 1689 921 1288 0 1848
private def b16 : Fin 7 → ℤ := f7 12304 12031 11903 11842 11458 12354 12642
private def b17 : Fin 7 → ℤ := f7 (-15638) (-14631) (-14265) (-13900) (-13705) (-13339) (-12974)
private def b18 : Fin 7 → ℤ := f7 1980 (-245) 2711 2717 3735 566 5271
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 5 (-1635) 5 0 5 (-1253) (-2666)
private def a21 : Fin 7 → ℤ := f7 30983 30623 30983 30983 30961 30983 30983
private def a22 : Fin 7 → ℤ := f7 (-30988) (-30988) (-30988) (-30988) (-30988) (-30988) (-30988)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-995) (-489) (-463) (-203) 57 83 418
private def b20 : Fin 7 → ℤ := f7 163 (-634) 449 0 735 1071 1577
private def b21 : Fin 7 → ℤ := f7 (-1154) (-894) (-868) (-532) (-26) 0 260
private def b22 : Fin 7 → ℤ := f7 (-286) (-260) 0 260 286 622 1128
private def b23 : Fin 7 → ℤ := f7 (-1293) (-286) (-260) 0 260 286 (-721)
private def a24 : Fin 7 → ℤ := f7 (-835) (-1130) (-1120) (-1363) (-1354) (-1649) (-1639)
private def a25 : Fin 7 → ℤ := f7 (-3) (-299) (-289) (-532) (-522) (-818) (-808)
private def a26 : Fin 7 → ℤ := f7 (-3615) 701 490 467 256 234 (-81)
private def a27 : Fin 7 → ℤ := f7 314 0 (-22) (-234) (-256) (-467) (-490)
private def a28 : Fin 7 → ℤ := f7 (-476) 467 256 234 22 0 (-1572)
private def b24 : Fin 7 → ℤ := f7 (-3333) (-45) (-27) (-29) (-11) (-14) 4
private def b25 : Fin 7 → ℤ := f7 (-28) (-31) (-13) (-15) 3 0 18
private def b26 : Fin 7 → ℤ := f7 (-3959) (-15) (-19) (-23) (-27) (-31) (-34)
private def b27 : Fin 7 → ℤ := f7 15 11 8 4 0 4 15
private def b28 : Fin 7 → ℤ := f7 4 15 11 8 4 0 (-11)
private def a29 : Fin 7 → ℤ := f7 640 (-403) 877 259 643 8175 13295
private def a30 : Fin 7 → ℤ := f7 0 640 237 625 (-15) 173 221
private def a31 : Fin 7 → ℤ := f7 (-409) (-221) (-861) (-473) (-877) (-237) (-640)
private def b29 : Fin 7 → ℤ := f7 371 227 1465 636 1020 6353 8786
private def b30 : Fin 7 → ℤ := f7 (-1111) (-873) (-925) (-677) (-738) (-180) (-552)
private def b31 : Fin 7 → ℤ := f7 180 (-273) 367 305 (-79) 49 739
private def a32 : Fin 7 → ℤ := f7 36533 36388 36243 36274 36305 36335 36480
private def a33 : Fin 7 → ℤ := f7 323 353 498 529 264 0 (-6639)
private def a34 : Fin 7 → ℤ := f7 (-735) (-704) (-673) (-643) (-498) (-643) (-907)
private def a35 : Fin 7 → ℤ := f7 (-498) (-175) (-31) 0 (-264) (-520) (-665)
private def a36 : Fin 7 → ℤ := f7 634 370 114 (-31) 0 31 175
private def b32 : Fin 7 → ℤ := f7 801 545 401 17 0 (-256) (-456)
private def b33 : Fin 7 → ℤ := f7 1202 946 801 657 401 256 0
private def b34 : Fin 7 → ℤ := f7 (-256) (-512) (-712) (-913) (-4516) (-1369) (-1569)
private def b35 : Fin 7 → ℤ := f7 (-6339) 1057 78 657 401 256 (-6127)
private def b36 : Fin 7 → ℤ := f7 0 (-256) (-401) (-657) (-801) (-1057) (-1202)
private def a37 : Fin 7 → ℤ := f7 718 671 136 89 42 534 0
private def a38 : Fin 7 → ℤ := f7 (-3161) (-3208) (-3743) (-3790) (-3837) (-3345) (-3879)
private def a39 : Fin 7 → ℤ := f7 3303 2872 3208 2674 2351 3119 3072
private def b37 : Fin 7 → ℤ := f7 (-1809) (-1662) (-1954) (-1793) (-1954) (-1437) (-1598)
private def b38 : Fin 7 → ℤ := f7 145 292 14 161 0 518 356
private def b39 : Fin 7 → ℤ := f7 292 131 (-195) 0 (-640) 356 504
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
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a32 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b32 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a29 (xIdx s) + b29 (yIdx s)
  | 22 => m13 s
  | 24 => a35 (xIdx s) + b35 (yIdx s)
  | 25 => a38 (xIdx s) + b38 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m4 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a31 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b31 (yIdx s)
  | 33 => m9 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a36 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b36 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b39 (yIdx s)
  | 45 => m14 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 92 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -402 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 15468 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 94 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 20864 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 96 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -384 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 0 * ((4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 19075 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 32 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 25 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 4 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 3 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 6 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 32 * s ^ 2), (7, a16, 0, fun s => 64 * s ^ 2), (3, a17, 8, fun _ => 0), (27, a18, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 0, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun s => 1 * s ^ 2), (6, a26, (-6), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 78 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -1107 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, 4, fun s => 160 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, (-8), fun _ => 0), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 36480 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 3 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 5 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 32 * s ^ 2), (7, b16, 2, fun s => 64 * s ^ 2), (3, b17, 10, fun _ => 0), (27, b18, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 28908 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-2), fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 83 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1066 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun s => 1 * s ^ 2), (6, b26, 4, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 18 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, 6, fun s => 56 * s ^ 2), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 60 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 0, fun _ => 0), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -1144 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2180016 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1362685 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) : obj q ≤ 228768 := by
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
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3542701 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 92 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -402 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 15468 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 94 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 20864 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m5 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 96 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -384 := by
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
  have h2d_22 : m12 (q 21) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 19075 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_41, Yf_41]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (32 * Sx q 6 ^ 2 + 25 * Sx q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx0 4 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (3 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx1 6 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (32 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx2 1 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (1 * Sx q 14 ^ 2 + 78 * Sx q 7 ^ 2) ≤ -1107 := by
    convert chainVal_zero_le_dpList xq sx4 (-1107) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_41]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 36480 := by
    convert chainVal_zero_le_dpList xq sx6 36480 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (3 * Sy q 9 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy1 5 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (32 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 28908 := by
    convert chainVal_zero_le_dpList yq sy2 28908 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (83 * Sy q 7 ^ 2) ≤ 1066 := by
    convert chainVal_zero_le_dpList yq sy3 1066 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (1 * Sy q 14 ^ 2) ≤ 18 := by
    convert chainVal_zero_le_dpList yq sy4 18 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (56 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 60 := by
    convert chainVal_zero_le_dpList yq sy5 60 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_41]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -1144 := by
    convert chainVal_zero_le_dpList yq sy7 (-1144) dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) + (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) + (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a34 (xq 9) + b34 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + 0 + (a37 (xq 12) + b37 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a32 (xq 14) + b3 (yq 14) + b11 (yq 14) + b32 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a29 (xq 21) + b29 (yq 21)) + (m13 (q 22)) + 0 + (a35 (xq 24) + b35 (yq 24)) + (a38 (xq 25) + b38 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a31 (xq 32) + b5 (yq 32) + b12 (yq 32) + b31 (yq 32)) + (m9 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a36 (xq 34) + b22 (yq 34) + b27 (yq 34) + b36 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a39 (xq 38) + b6 (yq 38) + b13 (yq 38) + b39 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (92 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 94 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 96 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 25 * Sx q 3 ^ 2 + 3 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2 + 32 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 1 * Sx q 14 ^ 2 + 78 * Sx q 7 ^ 2 + 160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 3 * Sy q 9 ^ 2 + 32 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 83 * Sy q 7 ^ 2 + 1 * Sy q 14 ^ 2 + 56 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1408 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-9237) (-7701) 1 1 0 1 0) (f7 0 0 0 (-6094) 66976 0 1) (f7 1 0 (-9918) 67808 (-6800) 68640 61152) (f7 0 (-6420) 115776 (-6933) 672 (-4816) 1) (f7 (-9237) 81952 (-9237) 7704 828 (-1355) (-10044)) (f7 116928 (-9237) (-3193) (-1009) 78624 (-9237) 118080) (f7 (-9237) 50240 71136 (-683) (-9237) 129600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 38472 34443 38337 0 0) (f7 0 30831 20633 17557 20464 30676 0) (f7 0 20633 12373 10805 12373 20401 38140) (f7 34639 17721 10805 9237 10805 17553 34636) (f7 38575 20633 12373 10805 12373 20401 38140) (f7 0 30831 20569 17557 20401 30654 52028) (f7 0 0 38637 34758 38697 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-1780) (-2152) (-2276) 0 0) (f7 0 (-2276) (-2400) (-2524) (-2648) (-2524) 0) (f7 0 (-2648) (-2772) (-2896) (-2772) (-2648) (-2772)) (f7 (-2400) (-3542) (-2896) (-3020) (-2896) (-2772) (-2896)) (f7 (-2276) (-2648) (-2772) (-2896) (-2772) (-2648) (-2772)) (f7 0 (-2524) (-2648) (-2772) (-2648) (-2524) (-2648)) (f7 0 0 (-2772) (-2648) (-2524) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 1876 2857 2733 0 0) (f7 0 2981 2857 2485 2247 2485 0) (f7 0 2609 0 2361 2237 2361 2485) (f7 2857 2485 (-1959) 2237 2361 2485 2361) (f7 2981 2609 2485 2361 41 2609 2485) (f7 0 2733 2609 1842 2609 2733 2609) (f7 0 0 2485 2361 2485 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 3712 4352 5248 0 0) (f7 0 2176 2560 3200 4096 5248 0) (f7 0 1280 1664 2304 3200 4352 5760) (f7 512 640 1024 1664 2560 3712 5120) (f7 128 256 640 1280 2176 3328 4736) (f7 0 128 512 1152 2048 3200 4608) (f7 0 0 640 1280 2176 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 10609 10418 10609 0 0) (f7 0 11008 10435 10243 10435 10609 0) (f7 0 11199 2652 0 10243 10435 10626) (f7 12728 11772 11199 10626 390 10243 10435) (f7 13683 12728 11772 11199 10626 8112 10626) (f7 0 13683 12728 11772 7638 11008 11199) (f7 0 0 13683 12728 12154 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 191 0 191 0 0) (f7 0 573 0 (-191) 0 191 0) (f7 0 764 (-12893) 0 (-13797) (-4298) 191) (f7 2293 1338 764 (-18424) 16 (-5128) 16) (f7 3249 (-3976) 1354 (-16297) 207 16 207) (f7 0 3265 (-6612) 1354 781 590 781) (f7 0 0 436 2310 1736 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 12800 12544 12800 0 0) (f7 0 10240 9472 9216 9472 10240 0) (f7 0 7424 6656 6400 6656 7424 8704) (f7 6400 5120 4352 4096 4352 5120 6400) (f7 4608 3328 2560 2304 2560 3328 4608) (f7 0 2048 1280 1024 1280 2048 3328) (f7 0 0 512 256 512 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 2723 2496 1872 0 0) (f7 0 1891 1267 (-6220) 832 624 0) (f7 0 (-3671) 227 19 (-10985) 0 208) (f7 1267 227 (-13189) (-605) (-397) (-6037) 0) (f7 1059 (-3671) (-11045) (-13564) (-10985) 0 208) (f7 0 227 (-397) (-605) (-397) (-1330) 416) (f7 0 0 (-189) (-397) (-189) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 3120 2893 2269 0 0) (f7 0 2288 1664 1456 1229 1021 0) (f7 0 1248 624 (-13580) (-10588) 397 605) (f7 1664 624 (-13544) (-16476) 0 (-6392) 397) (f7 1456 (-4908) (-208) (-13580) (-208) 397 605) (f7 0 (-1011) 0 (-208) 0 208 813) (f7 0 0 208 0 208 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-2634) (-1197) (-2499) 0 0) (f7 0 2419 2245 2757 2414 (-21) 0) (f7 0 2245 2757 3269 2926 2477 1965) (f7 2245 2757 3269 2761 1706 2925 2413) (f7 1733 2245 2757 1706 2730 2477 2925) (f7 0 2440 2309 2761 2477 0 (-8414)) (f7 0 0 (-2798) (-1512) 2989 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-2989) (-2477) (-3381) 0 0) (f7 0 (-1965) (-2477) (-2761) (-2309) (-2440) 0) (f7 0 (-2477) (-4297) (-2249) (-4297) (-2245) (-1733)) (f7 (-2413) (-2925) (-6089) (-2757) (-3269) (-2757) (-3040)) (f7 (-1965) (-2477) (-2926) (-3269) (-2757) (-2245) (-1733)) (f7 0 (-1965) (-2414) (-2757) (-2245) (-2419) (-1907)) (f7 0 0 (-1902) (-2245) (-3741) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-4472) (-452) 124 0 0) (f7 0 (-443) (-232) 124 (-64) (-576) 0) (f7 0 (-232) 344 700 502 0 502) (f7 51 (-40) 444 0 (-74) 502 (-74)) (f7 (-525) (-232) (-132) 0 0 0 502) (f7 0 (-421) (-169) 407 0 (-576) 0) (f7 0 0 0 (-169) (-576) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 576 169 (-264) 0 0) (f7 0 576 0 (-407) 169 421 0) (f7 0 0 (-2204) (-4124) 132 232 525) (f7 74 (-576) 74 (-6044) (-4124) (-408) (-51)) (f7 (-502) 0 (-502) (-4124) (-2204) 232 525) (f7 0 576 64 (-124) 232 443 (-3491)) (f7 0 0 (-124) 452 (-624) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 13268 11028 9428 0 0) (f7 0 13908 11028 8788 7188 6228 0) (f7 0 12308 9428 7188 5588 4628 4308) (f7 14868 11348 8468 6228 4628 3668 3348) (f7 14548 11028 8148 5908 4308 3348 3028) (f7 0 11348 8468 6228 4628 3668 3348) (f7 0 0 9428 7188 5588 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-2292) 378 (-2156) 0 0) (f7 0 16 723 1082 836 196 0) (f7 0 720 0 2244 0 900 (-1959)) (f7 256 960 0 2948 (-1408) 964 260) (f7 16 720 0 (-1408) 1604 900 (-1959)) (f7 0 40 744 768 900 0 0) (f7 0 0 40 64 (-2516) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-196) (-64) (-40) 0 0) (f7 0 (-196) (-900) (-1897) (-744) (-40) 0) (f7 0 (-900) (-4201) (-6377) (-4201) (-997) (-16)) (f7 (-260) (-2062) (-6377) (-8553) (-2244) (-1893) (-256)) (f7 (-196) (-900) (-4201) (-6377) (-1540) (-997) (-16)) (f7 0 (-196) (-836) (-1540) (-836) (-19) 688) (f7 0 0 (-513) (-378) (-573) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 43 256 (-113) 335 66 1615
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-689)
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-74) 0 (-116) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 1669 1079 617 284 78 0 50
private def b1 : Fin 7 → ℤ := f7 83 69 55 41 28 14 0
private def b2 : Fin 7 → ℤ := f7 (-10) 69 (-150) 41 (-44) 14 0
private def b3 : Fin 7 → ℤ := f7 55 41 28 (-205) 0 (-14) (-28)
private def b4 : Fin 7 → ℤ := f7 (-41) (-55) (-69) (-83) (-97) (-110) (-124)
private def b5 : Fin 7 → ℤ := f7 0 (-14) (-28) (-41) (-55) (-69) (-83)
private def b6 : Fin 7 → ℤ := f7 83 69 55 41 28 14 0
private def a7 : Fin 7 → ℤ := f7 162 (-21) (-120) (-80) (-40) 0 (-183)
private def a8 : Fin 7 → ℤ := f7 366 183 0 (-99) (-59) (-19) 21
private def a9 : Fin 7 → ℤ := f7 (-10818) (-6891) (-6860) (-6859) (-6860) (-6891) (-6890)
private def a10 : Fin 7 → ℤ := f7 0 (-31) (-31) (-31) (-39) (-33) (-50)
private def a11 : Fin 7 → ℤ := f7 6967 6957 6947 6946 6947 6947 6968
private def a12 : Fin 7 → ℤ := f7 (-132) (-163) (-163) (-163) (-142) (-141) (-172)
private def a13 : Fin 7 → ℤ := f7 132 101 71 101 102 123 31
private def b7 : Fin 7 → ℤ := f7 (-181) 40 (-11) 0 51 272 308
private def b8 : Fin 7 → ℤ := f7 (-478) (-257) (-308) (-272) (-221) 0 11
private def b9 : Fin 7 → ℤ := f7 (-4535) (-373) (-356) (-339) (-356) (-339) (-356)
private def b10 : Fin 7 → ℤ := f7 272 289 272 121 305 289 305
private def b11 : Fin 7 → ℤ := f7 (-34) (-17) 0 (-17) 0 (-17) 0
private def b12 : Fin 7 → ℤ := f7 (-17) 0 (-17) 0 (-17) 0 17
private def b13 : Fin 7 → ℤ := f7 17 0 17 34 17 34 17
private def a14 : Fin 7 → ℤ := f7 176 0 176 (-752) 176 0 176
private def a15 : Fin 7 → ℤ := f7 (-128) (-2280) (-128) (-304) (-128) (-304) (-128)
private def a16 : Fin 7 → ℤ := f7 2226 1906 1842 1906 1842 1906 1912
private def a17 : Fin 7 → ℤ := f7 (-4945) (-4881) (-4817) (-4817) (-4817) (-4753) (-6562)
private def a18 : Fin 7 → ℤ := f7 2911 2975 2975 1172 2497 3103 3103
private def b14 : Fin 7 → ℤ := f7 6606 6062 7777 7223 7716 7796 7876
private def b15 : Fin 7 → ℤ := f7 (-180) (-100) (-20) (-160) (-80) 0 80
private def b16 : Fin 7 → ℤ := f7 (-1697) (-1761) (-1828) (-1821) (-1629) (-1486) (-1262)
private def b17 : Fin 7 → ℤ := f7 (-401) (-296) (-232) (-260) (-64) (-64) 0
private def b18 : Fin 7 → ℤ := f7 256 (-975) 1024 943 1792 (-745) 2057
private def a19 : Fin 7 → ℤ := f7 (-9562) (-7235) (-7235) (-7235) (-7235) (-7235) (-7235)
private def a20 : Fin 7 → ℤ := f7 0 0 0 (-566) (-9) (-395) (-395)
private def a21 : Fin 7 → ℤ := f7 7095 7095 6782 7235 7235 7235 7235
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-1148) 1117 1117 1117 1117 1117 1117
private def b20 : Fin 7 → ℤ := f7 0 (-1184) 0 (-81) 0 (-937) 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 5909 5909 5909 5909 5909 5909 5909
private def b23 : Fin 7 → ℤ := f7 (-5909) (-5909) (-5909) (-5909) (-5909) (-5909) (-5909)
private def a24 : Fin 7 → ℤ := f7 (-4) 1 5 10 14 19 (-1514)
private def a25 : Fin 7 → ℤ := f7 (-5) 0 5 9 14 18 23
private def a26 : Fin 7 → ℤ := f7 (-11) (-11) (-11) (-11) (-11) (-11) (-2652)
private def a27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 (-6690) (-6608) (-6518) (-6473) (-6382) (-6301) (-6211)
private def b25 : Fin 7 → ℤ := f7 (-389) (-307) (-217) (-172) (-81) 0 90
private def b26 : Fin 7 → ℤ := f7 (-37) 56 120 221 288 288 (-2299)
private def b27 : Fin 7 → ℤ := f7 (-228) (-161) (-93) 0 72 164 236
private def b28 : Fin 7 → ℤ := f7 (-443) (-164) (-93) 0 68 68 (-211)
private def a29 : Fin 7 → ℤ := f7 (-320) (-2856) (-208) 0 (-2469) (-274) (-594)
private def a30 : Fin 7 → ℤ := f7 (-274) (-594) (-386) (-322) (-274) (-594) (-3555)
private def a31 : Fin 7 → ℤ := f7 594 274 320 0 48 112 320
private def b29 : Fin 7 → ℤ := f7 (-1031) (-760) (-4910) (-3048) (-320) 0 320
private def b30 : Fin 7 → ℤ := f7 (-232) 88 359 524 528 320 0
private def b31 : Fin 7 → ℤ := f7 (-320) (-640) (-848) (-844) (-835) (-408) (-88)
private def a32 : Fin 7 → ℤ := f7 (-1313) (-1313) (-1313) (-1185) (-1185) (-3046) (-1057)
private def a33 : Fin 7 → ℤ := f7 1057 1185 1057 1185 1057 1185 1057
private def a34 : Fin 7 → ℤ := f7 (-3584) (-3456) (-3456) (-3456) (-3328) (-3456) (-3328)
private def a35 : Fin 7 → ℤ := f7 0 128 0 128 0 128 0
private def a36 : Fin 7 → ℤ := f7 3200 3051 3200 3072 3200 3072 3200
private def b32 : Fin 7 → ℤ := f7 (-132) (-709) 33 (-95) 0 (-477) (-573)
private def b33 : Fin 7 → ℤ := f7 (-7957) (-8026) (-7989) (-7861) (-7986) (-7858) (-8334)
private def b34 : Fin 7 → ℤ := f7 4625 4497 4051 3290 2455 1602 452
private def b35 : Fin 7 → ℤ := f7 0 128 0 128 4 132 (-3351)
private def b36 : Fin 7 → ℤ := f7 3229 2927 3196 3068 3167 2757 3200
private def a37 : Fin 7 → ℤ := f7 3453 3601 3421 3461 3391 3601 0
private def a38 : Fin 7 → ℤ := f7 (-3570) (-3421) (-3632) (-3561) (-3632) (-3421) (-3601)
private def a39 : Fin 7 → ℤ := f7 31 (-40) 0 (-180) (-31) (-40) (-182)
private def b37 : Fin 7 → ℤ := f7 (-10476) (-10302) (-10323) (-10278) (-10323) (-10125) (-10170)
private def b38 : Fin 7 → ℤ := f7 (-351) (-177) (-198) (-153) (-198) 0 (-45)
private def b39 : Fin 7 → ℤ := f7 45 0 (-107) 24 (-94) 177 222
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
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a32 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b32 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a29 (xIdx s) + b29 (yIdx s)
  | 22 => m13 s
  | 24 => a35 (xIdx s) + b35 (yIdx s)
  | 25 => a38 (xIdx s) + b38 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m4 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a31 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b31 (yIdx s)
  | 33 => m9 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a36 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b36 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b39 (yIdx s)
  | 45 => m14 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 21 && s.val == 34)) && (!(i.val == 27 && s.val == 2))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 31 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -287 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 47 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 10491 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 52 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 80 * ((-2 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 3028 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 16 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 16 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 7 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 16 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 12 * s ^ 2), (7, a16, 0, fun s => 32 * s ^ 2), (3, a17, 2, fun _ => 0), (27, a18, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 0, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun _ => 0), (6, a26, (-6), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 31 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, (-2), fun _ => 0), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -274 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, (-8), fun _ => 0), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 16 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 3 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 4 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 16 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 12 * s ^ 2), (7, b16, 2, fun s => 32 * s ^ 2), (3, b17, (-2), fun _ => 0), (27, b18, 0, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 7749 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-2), fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1117 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun _ => 0), (6, b26, 4, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun s => 23 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -6278 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, (-6), fun _ => 0), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 0, fun _ => 0), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -10278 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 906497 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 918966 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_21_34 : q 21 ≠ 34) (hne_27_2 : q 27 ≠ 2) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 21 && (q i).val == 34)) = true := by
      by_cases hi : i = 21
      · subst hi; have : ((q 21).val == 34) = false := beq_false_of_ne (fun e => hne_21_34 (Fin.ext e)); simp [this]
      · have : (i.val == 21) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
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
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1825463 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 31 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -287 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 10491 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m5 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 52 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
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
  have h2d_22 : m12 (q 21) - 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 3028 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_14, Yf_14]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (16 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (16 * Sx q 9 ^ 2 + 7 * Sx q 3 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx1 16 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (12 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (0) ≤ 31 := by
    convert chainVal_zero_le_dpList xq sx4 31 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ -274 := by
    convert chainVal_zero_le_dpList xq sx5 (-274) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_14]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (16 * Sy q 6 ^ 2 + 3 * Sy q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy0 4 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (16 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (12 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 7749 := by
    convert chainVal_zero_le_dpList yq sy2 7749 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (0) ≤ 1117 := by
    convert chainVal_zero_le_dpList yq sy3 1117 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (23 * Sy q 7 ^ 2) ≤ -6278 := by
    convert chainVal_zero_le_dpList yq sy4 (-6278) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (80 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq43, Yf_14]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -10278 := by
    convert chainVal_zero_le_dpList yq sy7 (-10278) dpY_7_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) + (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) + (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a34 (xq 9) + b34 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + 0 + (a37 (xq 12) + b37 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a32 (xq 14) + b3 (yq 14) + b11 (yq 14) + b32 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a29 (xq 21) + b29 (yq 21)) + (m13 (q 22)) + 0 + (a35 (xq 24) + b35 (yq 24)) + (a38 (xq 25) + b38 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a31 (xq 32) + b5 (yq 32) + b12 (yq 32) + b31 (yq 32)) + (m9 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a36 (xq 34) + b22 (yq 34) + b27 (yq 34) + b36 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a39 (xq 38) + b6 (yq 38) + b13 (yq 38) + b39 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (31 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 52 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 6 ^ 2 + 16 * Sx q 9 ^ 2 + 7 * Sx q 3 ^ 2 + 12 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 6 ^ 2 + 3 * Sy q 3 ^ 2 + 16 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 12 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 23 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-2388) (-2004) (-1920) (-1329) (-3281) 0 0) (f7 0 1 0 (-1741) 16744 1 1) (f7 0 0 (-1951) 16952 (-1843) 17160 15288) (f7 10640 (-1231) 28944 0 0 1 1) (f7 (-2388) 20488 (-2388) 1991 36 (-1021) 3210) (f7 29232 (-2388) (-809) 1 19656 (-2388) 29520) (f7 (-2388) 12560 17784 (-706) (-2388) 32400 (-1582))
private def V : Fin 49 → ℤ := f49 (f7 0 0 9636 8688 9636 0 0) (f7 0 7751 5192 4450 5169 7728 0) (f7 0 5194 3172 2780 3172 5172 9698) (f7 8680 4465 2780 2388 2780 4502 8730) (f7 9711 5241 3172 2780 3172 5219 0) (f7 0 7801 5244 4490 5221 7778 12996) (f7 0 0 9804 8794 9836 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 144 64 16 0 0) (f7 0 272 160 80 32 16 0) (f7 0 320 208 128 80 64 80) (f7 544 400 288 208 160 144 160) (f7 656 512 400 320 272 256 0) (f7 0 656 544 464 416 400 416) (f7 0 0 720 640 592 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 48 40 32 0 0) (f7 0 32 8 0 8 16 0) (f7 0 8 (-16) (-24) (-16) 8 0) (f7 24 (-151) (-24) (-1611) (-24) 0 8) (f7 0 (-24) (-32) (-40) (-542) (-8) 0) (f7 0 (-32) (-40) (-32) (-24) 0 (-8)) (f7 0 0 (-32) (-24) (-32) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 40 32 24 0 0) (f7 0 8 0 (-277) 0 (-8) 0) (f7 0 (-16) (-24) (-32) (-702) (-16) (-8)) (f7 0 (-24) (-32) (-1619) (-32) (-8) 0) (f7 (-8) (-32) (-40) (-32) (-671) 0 0) (f7 0 (-40) (-48) (-40) (-32) (-8) (-32)) (f7 0 0 (-40) (-48) (-40) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 928 1088 1312 0 0) (f7 0 544 640 800 1024 1312 0) (f7 0 320 416 576 800 1088 1440) (f7 128 160 256 416 640 928 1280) (f7 32 64 160 320 544 832 0) (f7 0 32 128 288 512 800 1152) (f7 0 0 160 320 544 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 30 69 (-775) 0 0) (f7 0 30 110 149 132 (-291) 0) (f7 0 110 149 69 52 132 0) (f7 44 124 69 149 69 88 8) (f7 (-850) 73 (-7) 69 2 82 0) (f7 0 (-7) 57 99 80 2 82) (f7 0 0 0 19 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-19) 0 0 0) (f7 0 (-2) (-80) (-99) (-57) 7 0) (f7 0 (-82) (-2) (-69) 7 (-73) 7) (f7 (-8) (-88) (-1838) 11 (-69) (-124) (-44)) (f7 (-52) (-411) (-52) (-69) (-149) (-110) 0) (f7 0 (-52) (-132) (-149) (-377) (-30) 50) (f7 0 0 (-52) (-69) (-30) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 828 780 828 0 0) (f7 0 924 780 732 780 828 0) (f7 0 972 (-1173) (-1778) (-1173) 0 790) (f7 1356 1116 (-1797) (-2402) 742 694 742) (f7 1596 1356 1116 (-1730) (-1126) 0 0) (f7 0 1596 1318 1078 934 836 934) (f7 0 0 1558 1219 1174 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 37 (-11) 37 0 0) (f7 0 133 (-1678) (-59) (-48) 0 0) (f7 0 181 (-3454) (-48) (-96) (-48) 0) (f7 565 325 (-4078) 0 (-4118) (-96) (-48)) (f7 805 (-898) 288 (-3844) 0 (-48) 0) (f7 0 229 (-1585) 288 144 96 144) (f7 0 0 150 528 78 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 3200 3136 3200 0 0) (f7 0 2560 2368 2304 2368 2560 0) (f7 0 1856 1664 1600 1664 1856 2176) (f7 1600 1280 1088 1024 1088 1280 1600) (f7 1152 832 640 576 640 832 0) (f7 0 512 320 256 320 512 832) (f7 0 0 128 64 128 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 314 (-100) 314 0 0) (f7 0 174 (-1050) 35 70 105 0) (f7 0 (-901) (-2593) (-3246) (-2561) 0 35) (f7 70 (-105) (-209) (-244) (-209) (-105) 0) (f7 35 (-140) (-2588) (-3241) (-244) (-140) 0) (f7 0 (-105) (-1262) (-244) (-209) (-105) 140) (f7 0 0 (-105) (-140) (-105) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 101 384 133 0 0) (f7 0 279 174 140 174 209 0) (f7 0 (-796) 0 (-3141) 0 105 140) (f7 174 0 (-3169) (-140) (-3137) 0 105) (f7 140 (-35) (-2483) (-174) (-140) (-35) 0) (f7 0 0 (-1158) (-1449) (-1103) 0 244) (f7 0 0 0 (-35) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-1204) 23 (-1204) 0 0) (f7 0 (-128) 0 109 23 59 0) (f7 0 (-2) 126 (-180) 76 20 (-108)) (f7 (-50) 78 204 0 (-180) 84 20) (f7 (-1279) (-50) 76 197 98 (-27) 0) (f7 0 (-13) (-52) 69 (-30) (-155) (-27)) (f7 0 0 (-1372) (-1010) (-1404) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 158 59 (-215) 0 0) (f7 0 155 30 (-69) 52 13 0) (f7 0 27 (-471) (-919) (-76) 50 178) (f7 (-20) (-84) (-919) (-1367) (-919) (-78) 50) (f7 108 (-20) (-76) (-919) (-471) 2 0) (f7 0 (-59) (-23) (-109) 0 128 (-1055)) (f7 0 0 105 (-23) (-414) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 114 (-724) (-992) 0 0) (f7 0 (-92) 52 114 75 (-444) 0) (f7 0 50 32 (-256) 144 72 167) (f7 2 146 0 144 0 167 (-766)) (f7 (-1067) 2 144 0 144 25 0) (f7 0 (-142) 0 107 23 (-494) (-2312)) (f7 0 0 107 (-830) 107 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-107) 37 (-107) 0 0) (f7 0 119 (-23) (-153) 0 142 0) (f7 0 (-25) (-619) 0 (-619) (-2) 142) (f7 (-23) (-167) (-1099) 144 (-1099) (-146) (-2)) (f7 (-167) (-72) (-144) 0 (-32) (-50) 0) (f7 0 69 (-75) (-114) (-52) 92 236) (f7 0 0 69 30 (-306) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-230) (-406) (-964) 0 0) (f7 0 (-419) (-240) (-230) (-217) (-393) 0) (f7 0 (-243) (-64) (-804) (-452) (-217) (-1026)) (f7 (-400) (-224) 112 288 (-804) (-294) (-802)) (f7 (-466) (-290) (-452) 112 (-452) (-267) 0) (f7 0 (-617) (-290) (-282) (-267) (-443) (-2092)) (f7 0 0 (-430) (-866) (-1164) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 443 458 430 0 0) (f7 0 443 240 0 217 466 0) (f7 0 267 (-594) (-112) 64 240 466) (f7 470 294 (-1138) 64 (-112) (-52) 400) (f7 393 217 64 (-112) 64 167 0) (f7 0 393 142 (-40) 240 416 595) (f7 0 0 393 406 230 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 (-66) 0 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-762) (-762) (-778) (-762) (-779) (-762) (-762)
private def a3 : Fin 7 → ℤ := f7 0 0 (-1725) 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 762 762 762 762 762 762 762
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 (-292) 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 (-977) 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 57 57 57 57 0 57 57
private def b3 : Fin 7 → ℤ := f7 1465 1465 1465 1465 1465 1465 1465
private def b4 : Fin 7 → ℤ := f7 (-1522) (-1522) (-1522) (-1522) (-1522) (-1522) (-1522)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-31) 34 (-50) (-98) (-80) 0 (-99)
private def a8 : Fin 7 → ℤ := f7 63 170 70 22 40 120 37
private def a9 : Fin 7 → ℤ := f7 (-936) 62 54 49 44 22 0
private def a10 : Fin 7 → ℤ := f7 14 0 (-98) (-112) (-126) (-148) (-170)
private def a11 : Fin 7 → ℤ := f7 (-249) (-254) (-268) (-137) (-121) (-84) (-89)
private def a12 : Fin 7 → ℤ := f7 9 0 (-8) (-9) (-25) (-40) (-48)
private def a13 : Fin 7 → ℤ := f7 48 10 (-6) 10 (-6) 0 (-8)
private def b7 : Fin 7 → ℤ := f7 91 40 0 26 5 31 57
private def b8 : Fin 7 → ℤ := f7 50 (-17) (-57) (-31) (-5) (-26) 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 (-14) (-14)
private def b10 : Fin 7 → ℤ := f7 14 14 (-114) (-54) 14 0 0
private def b11 : Fin 7 → ℤ := f7 (-28) (-28) (-28) (-28) (-28) (-42) (-42)
private def b12 : Fin 7 → ℤ := f7 14 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 14 14 0 14 0 0 0
private def a14 : Fin 7 → ℤ := f7 178 (-131) (-48) (-136) (-53) 29 112
private def a15 : Fin 7 → ℤ := f7 149 (-160) (-77) (-165) (-82) 0 82
private def a16 : Fin 7 → ℤ := f7 264 201 138 212 149 207 197
private def a17 : Fin 7 → ℤ := f7 (-140) (-171) (-187) (-219) (-235) (-224) (-324)
private def a18 : Fin 7 → ℤ := f7 13 (-3) 8 (-23) (-39) (-70) (-86)
private def b14 : Fin 7 → ℤ := f7 1907 1555 1789 1674 1758 1578 1915
private def b15 : Fin 7 → ℤ := f7 (-98) (-511) (-277) (-392) (-309) (-488) (-151)
private def b16 : Fin 7 → ℤ := f7 (-180) (-208) (-220) (-239) (-206) (-185) (-156)
private def b17 : Fin 7 → ℤ := f7 198 203 207 208 212 225 223
private def b18 : Fin 7 → ℤ := f7 (-82) (-617) (-18) (-233) 0 (-484) 5
private def a19 : Fin 7 → ℤ := f7 (-651) 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 (-191) 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 (-16) 0 (-161) (-161) 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-508) 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-1627) (-1601) (-1605) (-1579) (-1582) (-1579) (-2226)
private def b20 : Fin 7 → ℤ := f7 (-42) (-119) (-19) (-87) (-19) 0 3
private def b21 : Fin 7 → ℤ := f7 2781 2800 2803 2800 2826 2822 2848
private def b22 : Fin 7 → ℤ := f7 (-2833) (-2836) (-2833) (-2807) (-2810) (-2784) (-2787)
private def b23 : Fin 7 → ℤ := f7 (-149) (-19) (-23) 3 0 3 (-23)
private def a24 : Fin 7 → ℤ := f7 195 147 148 100 101 (-102) (-351)
private def a25 : Fin 7 → ℤ := f7 48 0 1 (-47) (-46) (-94) (-93)
private def a26 : Fin 7 → ℤ := f7 94 95 47 48 0 1 (-663)
private def a27 : Fin 7 → ℤ := f7 93 45 46 (-2) (-1) (-49) (-48)
private def a28 : Fin 7 → ℤ := f7 (-49) 95 47 48 0 1 (-663)
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 (-409) 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 (-548) 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 60 50 40 30 20 10 0
private def a30 : Fin 7 → ℤ := f7 20 10 0 (-10) (-40) (-30) (-40)
private def a31 : Fin 7 → ℤ := f7 4 (-6) (-16) (-26) (-36) (-46) (-56)
private def a32 : Fin 7 → ℤ := f7 146 136 126 116 106 96 0
private def a33 : Fin 7 → ℤ := f7 (-40) (-50) (-60) (-70) (-80) (-90) (-100)
private def b29 : Fin 7 → ℤ := f7 32 0 0 (-54) (-32) (-64) (-64)
private def b30 : Fin 7 → ℤ := f7 731 1546 1541 1541 1509 1510 1478
private def b31 : Fin 7 → ℤ := f7 293 261 261 229 230 198 198
private def b32 : Fin 7 → ℤ := f7 (-1834) (-1834) (-1866) (-1866) (-1898) (-1898) (-1930)
private def b33 : Fin 7 → ℤ := f7 159 127 127 95 73 63 64
private def a34 : Fin 7 → ℤ := f7 (-1743) (-1720) (-1763) (-1786) (-1763) (-1770) (-1793)
private def a35 : Fin 7 → ℤ := f7 (-23) 0 (-43) (-65) (-72) (-50) (-72)
private def a36 : Fin 7 → ℤ := f7 20 43 0 (-23) (-30) (-7) (-30)
private def b34 : Fin 7 → ℤ := f7 34 40 10 0 (-49) 8 14
private def b35 : Fin 7 → ℤ := f7 (-767) (-775) (-805) (-815) (-809) (-752) (-801)
private def b36 : Fin 7 → ℤ := f7 (-257) (-319) (-316) (-346) (-345) (-283) (-293)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a19 (xIdx s) + a26 (xIdx s) + b19 (yIdx s) + b26 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a31 (xIdx s) + b31 (yIdx s)
  | 10 => m4 s
  | 12 => a34 (xIdx s) + b34 (yIdx s)
  | 13 => m6 s + a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | 14 => m8 s + a3 (xIdx s) + a11 (xIdx s) + a29 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b29 (yIdx s)
  | 15 => m9 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 22 => m15 s
  | 24 => a32 (xIdx s) + b32 (yIdx s)
  | 25 => a35 (xIdx s) + b35 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m7 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m10 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m12 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 37 => m14 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a36 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b36 (yIdx s)
  | 45 => m16 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2)) && (!(i.val == 27 && s.val == 41))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 1 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 20 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 732 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 16 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 14 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 10 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 7 * s ^ 2), (7, a16, 0, fun s => 8 * s ^ 2), (3, a17, 2, fun _ => 0), (27, a18, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 11 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 0, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun _ => 0), (6, a26, (-6), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 12 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 196 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, (-8), fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -1792 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 10 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 3 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 2 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 7 * s ^ 2), (7, b16, 2, fun s => 8 * s ^ 2), (3, b17, (-2), fun _ => 0), (27, b18, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1588 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-2), fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 6 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1577 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun _ => 0), (6, b26, 4, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 0, fun _ => 0), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (24, b32, 0, fun _ => 0), (34, b33, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 2 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b34, 0, fun _ => 0), (25, b35, 0, fun _ => 0), (38, b36, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -1058 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 236477 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 223022 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) (hne_27_41 : q 27 ≠ 41) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 27 && (q i).val == 41)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 41) = false := beq_false_of_ne (fun e => hne_27_41 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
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
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 459499 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : (m6 (q 13) + m7 (q 27)) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 732 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m8 (q 14) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 14 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (10 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (7 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList xq sx2 11 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ 196 := by
    convert chainVal_zero_le_dpList xq sx4 196 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_5 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -1792 := by
    convert chainVal_zero_le_dpList xq sx6 (-1792) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (10 * Sy q 9 ^ 2 + 3 * Sy q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy1 2 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (7 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 1588 := by
    convert chainVal_zero_le_dpList yq sy2 1588 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (6 * Sy q 7 ^ 2) ≤ -1577 := by
    convert chainVal_zero_le_dpList yq sy3 (-1577) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy5 2 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -1058 := by
    convert chainVal_zero_le_dpList yq sy6 (-1058) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 13) + m7 (q 27)) + (m8 (q 14)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) + (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a31 (xq 9) + b31 (yq 9)) + (m4 (q 10)) + 0 + (a34 (xq 12) + b34 (yq 12)) + (m6 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (m8 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m9 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + 0 + (m15 (q 22)) + 0 + (a32 (xq 24) + b32 (yq 24)) + (a35 (xq 25) + b35 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m7 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m10 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m12 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a33 (xq 34) + b22 (yq 34) + b27 (yq 34) + b33 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a36 (xq 38) + b6 (yq 38) + b13 (yq 38) + b36 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 10 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 7 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 7 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 10 * Sy q 9 ^ 2 + 3 * Sy q 3 ^ 2 + 7 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 6 * Sy q 7 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 176 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-6560) (-3488) (-2464) 12381 (-1791) 0 1) (f7 1604 1 1 56 133952 1 0) (f7 0 26500 (-2794) 135616 (-1514) 137280 122304) (f7 85120 (-640) 231552 1390 6110 1 130624) (f7 (-6560) 163904 (-6560) 26152 0 4259 0) (f7 233856 (-6560) 5539 11985 157248 (-6560) 236160) (f7 (-6560) 100480 142272 10742 (-6560) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 64200 56456 64205 0 0) (f7 0 49163 29064 22941 28715 48813 0) (f7 0 29064 12832 9696 12832 28715 64808) (f7 57176 23325 9696 6560 9696 23293 56827) (f7 65048 29341 12832 9696 12832 28992 0) (f7 0 49440 29341 23296 28992 49091 0) (f7 0 0 65613 57357 65928 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 1152 512 128 0 0) (f7 0 2176 1280 640 256 128 0) (f7 0 2560 1664 1024 640 512 640) (f7 4352 3200 2304 1664 1280 1152 1280) (f7 5248 4096 3200 2560 2176 2048 0) (f7 0 5248 4352 3712 3328 3200 0) (f7 0 0 5760 5120 4736 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-8424) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-8147) 0 0 0) (f7 0 0 0 (-1648) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-1571) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 27752 29032 30824 0 0) (f7 0 24680 25448 26728 28520 30824 0) (f7 0 22888 23656 24936 26728 29032 31848) (f7 21352 21608 22376 23656 25448 27752 30568) (f7 20584 20840 21608 22888 24680 26984 0) (f7 0 20584 21352 22632 24424 26728 0) (f7 0 0 21608 22888 24680 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-1280) (-5248) (-931) 0 0) (f7 0 (-3651) (-640) (-213) (-291) (-931) 0) (f7 0 (-640) 0 640 (-1496) (-291) (-7904)) (f7 (-1237) (-597) (-4056) 0 (-4056) (-565) (-5619)) (f7 (-1280) (-640) 0 (-4056) 0 (-568) 0) (f7 0 (-3928) (-640) (-568) (-568) (-3579) 0) (f7 0 0 (-1280) (-1208) (-9024) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 1208 1208 1280 0 0) (f7 0 1208 568 568 640 1280 0) (f7 0 568 0 640 0 640 1280) (f7 776 565 640 0 640 597 1237) (f7 729 291 (-9007) (-640) 0 640 0) (f7 0 931 291 0 640 1280 0) (f7 0 0 931 853 1280 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 18688 18688 18688 0 0) (f7 0 18688 18688 18688 18688 18688 0) (f7 0 18688 18688 18688 18688 18688 18688) (f7 18688 18688 18688 18688 18688 18688 18688) (f7 18688 18688 18688 18688 18688 18688 0) (f7 0 18688 18688 18688 18688 18688 0) (f7 0 0 18688 18688 18688 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 25600 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 12800) (f7 9216 6656 5120 4608 5120 6656 0) (f7 0 4096 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 8162 228 1914 0 0) (f7 0 (-1665) (-9693) (-12690) (-9029) (-1255) 0) (f7 0 5761 (-21589) (-27573) 480 0 480) (f7 355 4321 (-26915) 480 0 (-12325) 0) (f7 6666 (-8615) (-20232) 0 (-480) (-8205) 0) (f7 0 495 (-7533) 480 (-6869) 905 0) (f7 0 0 905 425 905 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 1605 5761 1914 0 0) (f7 0 1031 (-6997) 3361 (-6333) 1440 0) (f7 0 (-9695) 3361 1920 (-21275) 0 480) (f7 7682 4321 (-26915) 480 (-26600) (-12325) 0) (f7 6666 3841 (-20232) 0 (-480) 0 0) (f7 0 2825 1385 480 0 905 0) (f7 0 0 905 425 905 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-9565) (-7005) 1024 0 0) (f7 0 (-411) (-349) 675 0 (-61) 0) (f7 0 (-349) 331 (-1717) 331 0 (-1024)) (f7 (-627) 397 1421 4416 0 237 0) (f7 (-10413) (-627) 397 1344 747 (-277) 0) (f7 0 (-1651) (-627) 320 (-277) (-4824) 0) (f7 0 0 397 (-627) (-1301) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 1301 627 (-397) 0 0) (f7 0 1301 277 (-320) 627 1651 0) (f7 0 277 (-3651) (-3392) (-2368) 627 1651) (f7 (-955) (-320) (-3392) (-10819) (-7235) (-397) 627) (f7 1024 0 (-3651) (-7235) (-2368) 349 0) (f7 0 61 0 (-675) 349 411 0) (f7 0 0 (-1024) 0 1373 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-8285) 0 (-8291) 0 0) (f7 0 (-1179) (-349) 333 0 (-1152) 0) (f7 0 (-349) 525 0 1152 0 (-8893)) (f7 (-6701) 525 (-2741) (-5045) (-2741) (-19) (-6352)) (f7 (-9133) (-627) 525 (-2741) 875 (-277) 0) (f7 0 (-4405) (-627) (-21) (-277) (-4056) 0) (f7 0 0 (-21) (-1173) (-21) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 21 1173 21 0 0) (f7 0 1429 277 21 627 1779 0) (f7 0 277 (-4419) 277 (-4419) 627 (-587)) (f7 1171 19 (-8259) 1152 627 (-928) 419) (f7 1152 0 (-1152) (-8259) (-525) 349 0) (f7 0 1152 0 (-333) 349 1179 0) (f7 0 0 1152 0 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-4040) 707 277 0 0) (f7 0 (-72) 1336 1507 1685 (-557) 0) (f7 0 1336 1507 (-3104) 1507 1685 (-4648)) (f7 (-2968) 1123 (-3104) (-5920) (-3104) 1507 525) (f7 669 1059 (-288) (-3104) 0 1408 0) (f7 0 (-1184) 1059 1213 1408 0 0) (f7 0 0 (-5453) (-195) 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 195 349 0 0) (f7 0 0 (-1408) (-3731) (-2016) 349 0) (f7 0 (-2365) 0 (-12949) (-8597) (-1059) (-669)) (f7 (-525) (-4115) (-99) 1309 (-99) (-4083) 285) (f7 (-277) (-1685) (-8597) (-99) (-8597) (-1336) 0) (f7 0 (-277) (-2643) (-1507) (-1336) 72 0) (f7 0 0 (-277) (-707) 72 0 0)
private def a0 : Fin 7 → ℤ := f7 56683 56683 56683 55453 56683 56683 56683
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 (-733) 0 (-1017) 0 0
private def a3 : Fin 7 → ℤ := f7 (-19064) (-19064) (-19064) (-19064) (-19064) (-19064) (-19064)
private def a4 : Fin 7 → ℤ := f7 7741 7741 7008 7741 6724 7741 7741
private def a5 : Fin 7 → ℤ := f7 11323 11323 11323 11323 11323 11323 11323
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 (-1019) 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 (-829) 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 1104 669 189 0 196 392 203
private def a8 : Fin 7 → ℤ := f7 712 277 (-203) (-392) (-196) 0 (-189)
private def a9 : Fin 7 → ℤ := f7 355 259 163 81 0 (-96) (-192)
private def a10 : Fin 7 → ℤ := f7 (-43576) (-43672) (-44691) (-43864) (-43945) (-44041) (-44123)
private def a11 : Fin 7 → ℤ := f7 43849 43768 43672 43576 43480 43399 43317
private def a12 : Fin 7 → ℤ := f7 709 613 517 421 340 259 163
private def a13 : Fin 7 → ℤ := f7 0 (-259) (-1368) (-259) (-355) (-451) (-547)
private def b7 : Fin 7 → ℤ := f7 7240 7000 6616 6376 6136 7349 7109
private def b8 : Fin 7 → ℤ := f7 (-109) (-349) (-733) (-973) (-1213) 0 (-240)
private def b9 : Fin 7 → ℤ := f7 (-8137) 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 (-2397) 0 (-379) 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-5651)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 497 530 819 0 (-539) (-1907) (-217)
private def a15 : Fin 7 → ℤ := f7 497 (-2165) 819 0 (-539) (-1907) (-217)
private def a16 : Fin 7 → ℤ := f7 139 (-177) (-708) (-1024) (-1152) (-768) (-763)
private def a17 : Fin 7 → ℤ := f7 1152 1280 1408 1644 1131 1003 (-2309)
private def b14 : Fin 7 → ℤ := f7 (-509) (-287) 0 (-160) (-315) (-347) 195
private def b15 : Fin 7 → ℤ := f7 (-163) 60 347 187 32 0 541
private def b16 : Fin 7 → ℤ := f7 11940 11754 11626 11498 11880 12262 12290
private def b17 : Fin 7 → ℤ := f7 (-12196) (-11812) (-11684) (-11556) (-11335) (-10951) (-14980)
private def a18 : Fin 7 → ℤ := f7 581 581 581 581 488 581 581
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 (-15491) 0 0
private def a20 : Fin 7 → ℤ := f7 6515 6027 6515 6515 6515 6515 6515
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-4843)
private def b18 : Fin 7 → ℤ := f7 (-563) (-341) (-349) (-128) 0 128 213
private def b19 : Fin 7 → ℤ := f7 (-136) (-8) 213 205 427 555 683
private def b20 : Fin 7 → ℤ := f7 (-683) (-555) (-469) (-341) (-213) 8 0
private def b21 : Fin 7 → ℤ := f7 (-435) (-213) (-221) 0 128 256 (-4595)
private def a22 : Fin 7 → ℤ := f7 1635 3456 (-1981) (-2576) 13555 18461 24123
private def a23 : Fin 7 → ℤ := f7 0 (-99) (-184) (-269) (-368) (-453) (-552)
private def a24 : Fin 7 → ℤ := f7 355 269 171 85 (-13) (-99) (-184)
private def a25 : Fin 7 → ℤ := f7 59 355 269 184 85 0 (-99)
private def b22 : Fin 7 → ℤ := f7 3456 (-3203) 384 (-376) 165 (-3416) 3456
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 (-120) 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 (-336) (-549) (-611) (-672) (-928) (-947) (-965)
private def a27 : Fin 7 → ℤ := f7 611 355 336 317 61 0 (-61)
private def a28 : Fin 7 → ℤ := f7 (-7435) (-7691) (-7709) (-7728) (-7984) (-8045) (-8107)
private def a29 : Fin 7 → ℤ := f7 7472 7216 7197 7179 6923 6861 0
private def a30 : Fin 7 → ℤ := f7 1832 1576 1515 1453 1197 1179 1160
private def b26 : Fin 7 → ℤ := f7 629 (-4732) 315 59 0 (-256) (-512)
private def b27 : Fin 7 → ℤ := f7 (-6741) 571 315 256 0 (-59) (-315)
private def b28 : Fin 7 → ℤ := f7 1200 944 885 (-139) 373 (-3773) 59
private def b29 : Fin 7 → ℤ := f7 (-9413) (-9472) (-9728) (-9787) (-10043) (-10101) (-10357)
private def b30 : Fin 7 → ℤ := f7 9216 8960 8901 8645 8587 8331 8272
private def a31 : Fin 7 → ℤ := f7 901 893 192 184 115 616 0
private def a32 : Fin 7 → ℤ := f7 901 893 192 184 115 616 0
private def a33 : Fin 7 → ℤ := f7 (-731) (-992) (-893) (-1509) (-1517) (-1077) (-1085)
private def b31 : Fin 7 → ℤ := f7 (-1757) (-1749) (-2067) (-2075) (-2067) (-1400) (-1392)
private def b32 : Fin 7 → ℤ := f7 (-685) (-357) (-691) (-683) (-675) (-8) (-336)
private def b33 : Fin 7 → ℤ := f7 0 8 (-573) (-317) (-579) 357 349
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a27 (xIdx s) + b27 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a28 (xIdx s) + b28 (yIdx s)
  | 10 => m4 s
  | 12 => a31 (xIdx s) + b31 (yIdx s)
  | 13 => m6 s + a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b26 (yIdx s)
  | 15 => m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a29 (xIdx s) + b29 (yIdx s)
  | 25 => a32 (xIdx s) + b32 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a30 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b30 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a33 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b33 (yIdx s)
  | 45 => m15 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 9 && s.val == 36))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 20328 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 160 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 0 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 18688 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 120 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 427 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 56683 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 96 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 24 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 7 * s ^ 2), (7, a16, 0, fun s => 64 * s ^ 2), (3, a17, 6, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 667 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 4, fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 7096 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 10, fun s => 96 * s ^ 2), (6, a23, (-6), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 24 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a26, (-8), fun _ => 0), (4, a27, 0, fun _ => 0), (9, a28, 0, fun _ => 0), (24, a29, 0, fun _ => 0), (34, a30, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a31, 0, fun _ => 0), (25, a32, 0, fun _ => 0), (38, a33, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 96 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 6376 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 7 * s ^ 2), (7, b16, 2, fun s => 64 * s ^ 2), (3, b17, 4, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 230 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 4, fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 55 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -339 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, 0, fun s => 96 * s ^ 2), (6, b23, 4, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b26, 0, fun _ => 0), (4, b27, 0, fun _ => 0), (9, b28, 0, fun _ => 0), (24, b29, 0, fun _ => 0), (34, b30, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b31, 0, fun _ => 0), (25, b32, 0, fun _ => 0), (38, b33, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -2074 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2317681 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1235876 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_9_36 : q 9 ≠ 36) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 9 && (q i).val == 28)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 28) = false := beq_false_of_ne (fun e => hne_9_28 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 36)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 36) = false := beq_false_of_ne (fun e => hne_9_36 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3553557 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 20328 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 18688 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m7 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 120 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 427 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 56683 := by
    convert chainVal_zero_le_dpList xq sx0 56683 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (96 * Sx q 9 ^ 2 + 24 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (7 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 667 := by
    convert chainVal_zero_le_dpList xq sx2 667 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ 7096 := by
    convert chainVal_zero_le_dpList xq sx3 7096 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (96 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx4 3 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_5 : (a26 (xq 14) + a27 (xq 4) + a28 (xq 9) + a29 (xq 24) + a30 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a31 (xq 12) + a32 (xq 25) + a33 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (96 * Sy q 9 ^ 2) ≤ 6376 := by
    convert chainVal_zero_le_dpList yq sy1 6376 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (7 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 230 := by
    convert chainVal_zero_le_dpList yq sy2 230 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (55 * Sy q 7 ^ 2) ≤ -339 := by
    convert chainVal_zero_le_dpList yq sy3 (-339) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (96 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_41, Yf_42]; ring
  have hcy_5 : (b26 (yq 14) + b27 (yq 4) + b28 (yq 9) + b29 (yq 24) + b30 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b31 (yq 12) + b32 (yq 25) + b33 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -2074 := by
    convert chainVal_zero_le_dpList yq sy6 (-2074) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 13)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 14) + a27 (xq 4) + a28 (xq 9) + a29 (xq 24) + a30 (xq 34)) + (a31 (xq 12) + a32 (xq 25) + a33 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 14) + b27 (yq 4) + b28 (yq 9) + b29 (yq 24) + b30 (yq 34)) + (b31 (yq 12) + b32 (yq 25) + b33 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a27 (xq 4) + b27 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a28 (xq 9) + b28 (yq 9)) + (m4 (q 10)) + 0 + (a31 (xq 12) + b31 (yq 12)) + (m6 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a26 (xq 14) + b3 (yq 14) + b11 (yq 14) + b26 (yq 14)) + (m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a29 (xq 24) + b29 (yq 24)) + (a32 (xq 25) + b32 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a30 (xq 34) + b20 (yq 34) + b24 (yq 34) + b30 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a33 (xq 38) + b6 (yq 38) + b13 (yq 38) + b33 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 120 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 96 * Sx q 9 ^ 2 + 24 * Sx q 3 ^ 2 + 7 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 96 * Sy q 9 ^ 2 + 7 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 55 * Sy q 7 ^ 2 + 96 * Sy q 14 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1408 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L4


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase g 9 = (5, 1). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 43 = (2, 0) → g 21 = (4, 6) → g 27 = (5, 6) → g 9 = (5, 1) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 9 = (4, 0). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 43 = (2, 0) → g 21 = (4, 6) → g 27 = (5, 6) → g 9 = (4, 0) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27n2
  by_cases h43_14 : g 43 = (2, 0)
  · by_cases h21_34 : g 21 = (4, 6)
    · by_cases h27_41 : g 27 = (5, 6)
      · by_cases h9_36 : g 9 = (5, 1)
        · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43_14 h21_34 h27_41 h9_36
        · by_cases h9_28 : g 9 = (4, 0)
          · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43_14 h21_34 h27_41 h9_28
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
            have hq43_14 : q 43 = 14 := Fin.ext (by simp [hq, h43_14])
            have hq21_34 : q 21 = 34 := Fin.ext (by simp [hq, h21_34])
            have hq27_41 : q 27 = 41 := Fin.ext (by simp [hq, h27_41])
            have hne_9_28 : q 9 ≠ 28 := fun e => h9_28 (by
              have hv : 7 * (g 9).1.val + (g 9).2.val = 28 := congrArg Fin.val e
              have hlt := (g 9).2.isLt; ext <;> (try simp) <;> omega)
            have hne_9_36 : q 9 ≠ 36 := fun e => h9_36 (by
              have hv : 7 * (g 9).1.val + (g 9).2.val = 36 := congrArg Fin.val e
              have hlt := (g 9).2.isLt; ext <;> (try simp) <;> omega)
            exact L4.bound q hq11 hq17 hq19 hq20 hq21_34 hq23 hq27_41 hq29 hq35 hq39 hq41 hq43_14 hq44 hq47 hne_9_28 hne_9_36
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
        have hq43_14 : q 43 = 14 := Fin.ext (by simp [hq, h43_14])
        have hq21_34 : q 21 = 34 := Fin.ext (by simp [hq, h21_34])
        have hne_27_2 : q 27 ≠ 2 := fun e => h27n2 (by
          have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
          have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
        have hne_27_41 : q 27 ≠ 41 := fun e => h27_41 (by
          have hv : 7 * (g 27).1.val + (g 27).2.val = 41 := congrArg Fin.val e
          have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
        exact L3.bound q hq11 hq17 hq19 hq20 hq21_34 hq23 hq29 hq35 hq39 hq41 hq43_14 hq44 hq47 hne_27_2 hne_27_41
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
      have hq43_14 : q 43 = 14 := Fin.ext (by simp [hq, h43_14])
      have hne_27_2 : q 27 ≠ 2 := fun e => h27n2 (by
        have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
        have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
      have hne_21_34 : q 21 ≠ 34 := fun e => h21_34 (by
        have hv : 7 * (g 21).1.val + (g 21).2.val = 34 := congrArg Fin.val e
        have hlt := (g 21).2.isLt; ext <;> (try simp) <;> omega)
      exact L2.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq43_14 hq44 hq47 hne_21_34 hne_27_2
  · by_cases h43_41 : g 43 = (5, 6)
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
      have hq43_41 : q 43 = 41 := Fin.ext (by simp [hq, h43_41])
      have hne_27_2 : q 27 ≠ 2 := fun e => h27n2 (by
        have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
        have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
      exact L1.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq43_41 hq44 hq47 hne_27_2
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
      have hne_27_2 : q 27 ≠ 2 := fun e => h27n2 (by
        have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
        have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
      have hne_43_14 : q 43 ≠ 14 := fun e => h43_14 (by
        have hv : 7 * (g 43).1.val + (g 43).2.val = 14 := congrArg Fin.val e
        have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
      have hne_43_41 : q 43 ≠ 41 := fun e => h43_41 (by
        have hv : 7 * (g 43).1.val + (g 43).2.val = 41 := congrArg Fin.val e
        have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
      exact L0.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hne_27_2 hne_43_14 hne_43_41

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
