import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Reduction of 7x7 Delacorte H1.R1.H1: pins g 29 in {(0,5),(1,6)}, g 39 in {(0,1),(1,0)}, R(g 19)=52, R(g 44)=52 via 8 exact coupled-chain LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-13867) (-10795) (-9771) (-5248) (-8746) 0 (-7586)) (f7 0 (-810) 7578 (-8064) 133952 (-8763) 1) (f7 15167 19665 (-10453) 135616 (-7936) 36367 0) (f7 13163 (-6528) 231552 (-8559) 1 0 1) (f7 (-13867) 60842 (-13867) 20050 5334 (-2645) 44340) (f7 233856 (-13867) (-2602) 8457 24458 (-13867) 236160) (f7 (-13867) 1 37623 1579 (-13867) 259200 (-7211))
private def V : Fin 49 → ℤ := f49 (f7 0 102174 72491 64363 72491 101864 0) (f7 101497 56875 36288 30635 36288 56875 101949) (f7 72363 36288 20139 17003 20139 36288 72815) (f7 64363 30507 17003 13867 17003 30677 64687) (f7 72363 36331 20139 17003 20139 36331 72815) (f7 0 56917 36331 30549 36331 56917 102750) (f7 0 0 72491 64448 72491 101911 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-1502) 4949 5333 4949 (-1192) 0) (f7 (-825) 5077 2432 341 2432 5077 (-1277)) (f7 5077 2432 (-4651) (-9259) (-4651) 2432 4625) (f7 5333 469 (-9259) (-13867) (-9259) 299 5009) (f7 5077 2389 (-4651) (-9259) (-4651) 2389 4625) (f7 0 5035 2389 427 2389 5035 (-2078)) (f7 0 0 4949 5248 4949 (-1239) 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-896) (-1536) (-2116) (-2500) 0) (f7 1536 384 (-512) (-1348) (-1988) (-1988) (-2500)) (f7 2176 1024 (-68) (-964) (-1604) (-1988) (-2244)) (f7 3072 1724 572 (-324) (-964) (-1476) (-1860)) (f7 4028 2620 1468 572 (-196) (-836) (-1220)) (f7 0 3772 2620 1596 700 60 (-324)) (f7 0 0 3900 2748 1852 1212 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 9005 12384 12004 12384 9485 0) (f7 10439 12384 11243 10862 11243 12117 12497) (f7 13906 12004 10862 (-8661) 10595 10975 12117) (f7 13397 12384 (-8661) 10595 (-8661) 10595 11736) (f7 13906 6823 (-3289) (-8661) 10595 10975 12117) (f7 0 15160 6229 3502 6229 12117 13258) (f7 0 0 13638 14019 13638 14019 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 1141 0 (-380) 0 1141 0) (f7 2663 761 (-380) (-761) (-380) 494 874) (f7 405 (-13286) (-761) (-34869) (-761) (-648) (-267)) (f7 2663 761 (-34869) (-761) (-34869) (-18030) (-648)) (f7 405 (-13328) (-27961) (-34869) (-267) (-13638) (-267)) (f7 0 (-3696) 2663 2015 874 494 16) (f7 0 0 1302 (-700) 2776 2396 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 7616 5376 4032 3584 3136 0) (f7 3190 (-1724) (-9297) (-12604) (-9297) 896 (-718)) (f7 6772 4032 1792 (-27388) (-21564) (-448) 0) (f7 5252 (-12476) (-27132) (-32956) (-27132) (-896) (-448)) (f7 3908 (-9596) (-21564) (-124) 0 (-448) 0) (f7 0 1220 (-9340) (-572) (-124) 0 (-448)) (f7 0 0 324 (-124) 324 772 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 7168 4928 3584 3136 3584 0) (f7 182 4928 2688 1344 (-8849) (-1276) 1792) (f7 900 (-9105) 1344 (-26940) (-448) (-9105) 448) (f7 196 (-12028) (-26684) (-448) (-26684) (-448) 0) (f7 4356 2116 (-21116) 0 (-448) 0 448) (f7 0 (-1318) (-8892) (-124) 324 (-124) (-1072)) (f7 0 0 772 (-145) 772 324 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-24328) (-10197) (-7253) 1109 (-24018) 0) (f7 85 (-4949) 85 1024 85 (-939) (-24104)) (f7 (-10069) 85 683 2048 683 85 (-10522)) (f7 0 683 (-1365) (-3413) (-1365) 512 (-7578)) (f7 (-981) 43 683 1707 683 43 (-10522)) (f7 0 (-981) 43 640 43 (-4992) 43) (f7 0 0 1024 (-7339) (-981) (-24066) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 2005 981 0 (-1024) 0 0) (f7 (-11491) 981 (-43) (-1109) (-43) 981 2005) (f7 (-2517) (-43) (-683) (-7637) (-683) (-43) 981) (f7 (-1237) (-981) 0 (-11221) (-7637) (-683) 0) (f7 (-2517) (-85) (-1024) (-7637) (-4053) (-85) (-2970)) (f7 0 939 (-85) (-1024) (-85) 939 (-12745)) (f7 0 0 (-1109) (-1323) 939 1963 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-23518) (-2304) (-1152) (-2304) (-23208) 0) (f7 (-1152) (-2304) (-1152) 0 (-1152) (-5419) (-23293)) (f7 (-10027) (-1152) 0 1152 0 (-1152) (-2176)) (f7 (-7467) (-43) (-3627) (-5931) (-3627) (-43) (-1024)) (f7 (-2347) (-1195) (-43) (-3627) (-43) (-1195) (-43)) (f7 0 (-5461) (-1195) (-853) (-1195) (-2347) (-24094)) (f7 0 0 (-10155) (-7552) (-2347) (-23255) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 3499 (-128) 2005 2347 (-8573) 0) (f7 (-8206) 2347 1195 853 1195 1536 (-8658)) (f7 43 1195 (-3584) (-7424) (-3584) 1195 2347) (f7 1024 43 (-7424) 0 (-7424) (-171) 1195) (f7 2176 1152 (-3584) (-1152) 0 1152 2304) (f7 0 2304 1152 0 1152 2304 (-9460)) (f7 0 0 2304 1152 2304 (-8621) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-302) 0 905 (-3297) 4523 0) (f7 302 0 302 603 1508 2140 (-885)) (f7 603 (-302) (-603) (-302) 0 29 (-583)) (f7 (-594) (-1498) (-1800) (-1498) (-1177) (-1478) (-1780)) (f7 (-1498) (-2403) (-2704) (-2403) (-2081) (-2383) (-2684)) (f7 0 (-2704) (-3006) (-2704) (-2383) (-2684) (-2986)) (f7 0 0 (-2704) (-2403) (-2081) (-2383) 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 2383 2081 2383 2704 3006 0) (f7 2986 2684 2383 2684 3006 2101 1800) (f7 603 302 603 1508 1809 905 603) (f7 (-1508) (-1809) (-1508) (-603) 905 0 (-302)) (f7 (-3015) (-3317) (-3015) (-2111) (-603) (-302) (-603)) (f7 0 (-4221) (-3920) (-3015) (-1508) 0 (-302)) (f7 0 0 (-4221) (-3317) (-1809) 302 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 19200 12288 6912 3072 768 0) (f7 28416 19968 13056 7680 3840 1536 768) (f7 30720 22272 15360 9984 6144 3840 3072) (f7 34560 26112 19200 13824 9984 7680 6912) (f7 39936 31488 24576 19200 15360 13056 12288) (f7 0 38400 31488 26112 22272 19968 19200) (f7 0 0 39936 34560 30720 28416 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-1083) (-569) (-514) (-1029) (-4906) 0) (f7 (-54) (-569) (-1083) (-9832) (-514) (-1029) (-514)) (f7 460 (-54) (-16071) (-514) (-16483) (-514) (-1310)) (f7 975 (-9002) (-514) (-26823) (-514) (-1029) (-514)) (f7 460 975 (-15658) (-514) (-1029) (-6767) (-898)) (f7 0 375 514 0 (-514) (-898) (-1412)) (f7 0 0 375 514 0 (-514) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-514) (-1029) (-889) (-375) 0) (f7 898 383 0 (-514) (-1029) (-975) (-460)) (f7 383 898 514 0 (-975) (-1489) (-975)) (f7 0 514 (-33530) 514 (-33776) (-17513) (-1489)) (f7 514 (-13865) (-28023) (-34975) (-28270) (-460) (-975)) (f7 0 514 0 514 569 (-4760) (-460)) (f7 0 0 514 0 54 569 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-6443) (-1707) (-811) (-17960) 0) (f7 (-17593) (-1408) 0 (-299) 0 (-2731) 0) (f7 (-486) 0 1408 2816 (-1707) 0 (-1408)) (f7 (-4267) (-171) (-4523) (-7339) (-4523) (-341) (-1749)) (f7 (-6315) (-43) (-1707) 1195 (-1707) (-43) (-6767)) (f7 0 (-1451) (-43) (-213) (-43) (-2773) (-18846)) (f7 0 0 (-811) (-4352) (-6443) (-43) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-6408) 1451 1451 811 (-6098) 0) (f7 0 1451 43 213 43 1451 0) (f7 1451 43 (-6741) (-11093) (-6741) 43 1451) (f7 1749 341 (-11093) (-15445) 0 171 1579) (f7 1408 0 (-6741) (-2816) (-1408) 0 486) (f7 0 1408 0 (-2176) 0 1408 (-6985)) (f7 0 0 811 1707 1408 (-6146) 0)
private def a0 : Fin 7 → ℤ := f7 0 (-576) 0 (-576) 0 (-576) 0
private def a1 : Fin 7 → ℤ := f7 (-512) (-1088) (-512) (-1088) (-512) (-1088) (-512)
private def a2 : Fin 7 → ℤ := f7 85 (-171) (-427) (-171) (-427) (-171) 0
private def a3 : Fin 7 → ℤ := f7 427 171 (-85) 171 (-85) 171 427
private def b0 : Fin 7 → ℤ := f7 (-3136) 0 320 0 320 0 320
private def b1 : Fin 7 → ℤ := f7 0 (-320) 0 (-320) 0 (-320) 0
private def b2 : Fin 7 → ℤ := f7 5504 5248 4949 5248 4992 5248 5504
private def b3 : Fin 7 → ℤ := f7 (-4992) (-5248) (-5504) (-5248) (-5504) (-5248) (-4992)
private def a4 : Fin 7 → ℤ := f7 405 384 0 (-21) (-43) 341 320
private def a5 : Fin 7 → ℤ := f7 0 (-21) (-405) (-427) (-448) (-64) (-85)
private def a6 : Fin 7 → ℤ := f7 491 469 43 (-341) 43 427 405
private def b4 : Fin 7 → ℤ := f7 405 384 0 (-21) (-43) 384 81
private def b5 : Fin 7 → ℤ := f7 0 (-21) (-405) (-427) (-448) (-21) (-324)
private def b6 : Fin 7 → ℤ := f7 0 (-102) (-405) (-789) (-405) (-21) (-405)
private def a7 : Fin 7 → ℤ := f7 0 46 91 137 1215 1260 1306
private def a8 : Fin 7 → ℤ := f7 (-1050) (-1004) (-959) (-913) (-868) 210 256
private def a9 : Fin 7 → ℤ := f7 (-230) (-256) 0 188 (-43) (-384) (-358)
private def a10 : Fin 7 → ℤ := f7 102 (-48) (-279) (-444) (-256) 0 (-26)
private def b7 : Fin 7 → ℤ := f7 (-990) (-1035) (-1081) (-1126) 91 46 0
private def b8 : Fin 7 → ℤ := f7 (-990) (-1035) (-1081) (-1126) (-1172) 46 0
private def b9 : Fin 7 → ℤ := f7 0 65 230 401 316 60 (-196)
private def b10 : Fin 7 → ℤ := f7 31 (-225) (-481) (-566) (-401) (-230) (-165)
private def a11 : Fin 7 → ℤ := f7 19701 19701 18307 13614 12501 12501 12501
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-4693)
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1112)
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 (-1117) (-1117) (-1117) (-1117) (-558) 0 0
private def b12 : Fin 7 → ℤ := f7 43 43 43 0 43 43 (-5018)
private def b13 : Fin 7 → ℤ := f7 (-1117) (-558) 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 29112 28641 29112 29112 29112 28731 29112
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 245 43 174 171 174 0 103
private def a18 : Fin 7 → ℤ := f7 75 (-128) 4 0 4 (-71) (-1227)
private def a19 : Fin 7 → ℤ := f7 128 128 128 85 85 85 0
private def a20 : Fin 7 → ℤ := f7 (-28) (-114) (-114) (-114) (-156) (-156) (-156)
private def a21 : Fin 7 → ℤ := f7 (-43) (-128) (-128) (-128) (-171) (-171) (-171)
private def a22 : Fin 7 → ℤ := f7 (-43) 43 43 0 0 0 (-256)
private def b17 : Fin 7 → ℤ := f7 (-206) (-209) 0 (-4) 0 (-938) 14
private def b18 : Fin 7 → ℤ := f7 (-1403) (-1407) (-1197) (-1201) (-1197) (-1187) (-1183)
private def b19 : Fin 7 → ℤ := f7 0 248 248 248 248 248 248
private def b20 : Fin 7 → ℤ := f7 (-1093) (-1441) (-1441) (-845) (-597) 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 289 83 0 (-206) (-413) (-619) (-702)
private def a24 : Fin 7 → ℤ := f7 83 (-123) (-330) (-2024) (-619) (-825) (-908)
private def a25 : Fin 7 → ℤ := f7 (-128) (-85) 85 0 43 0 (-332)
private def a26 : Fin 7 → ℤ := f7 332 0 (-43) 0 (-85) (-43) 128
private def b23 : Fin 7 → ℤ := f7 (-453) (-413) (-206) 0 206 247 453
private def b24 : Fin 7 → ℤ := f7 28353 28393 28599 28640 28846 29052 29258
private def b25 : Fin 7 → ℤ := f7 (-76) 341 341 299 341 171 0
private def b26 : Fin 7 → ℤ := f7 0 (-256) (-256) (-213) (-256) (-256) (-324)
private def a27 : Fin 7 → ℤ := f7 2583 1155 577 0 577 1247 2583
private def a28 : Fin 7 → ℤ := f7 1434 0 (-577) (-1155) (-535) 801 1428
private def a29 : Fin 7 → ℤ := f7 3001 2423 (-848) 412 1033 1665 2995
private def a30 : Fin 7 → ℤ := f7 (-188) (-85) (-145) (-43) (-102) 0 (-60)
private def a31 : Fin 7 → ℤ := f7 17 (-43) 60 0 102 43 145
private def a32 : Fin 7 → ℤ := f7 (-222) (-282) (-3174) (-239) (-137) (-196) (-94)
private def a33 : Fin 7 → ℤ := f7 (-6844) (-316) (-444) (-273) (-486) (-230) (-6929)
private def a34 : Fin 7 → ℤ := f7 (-9481) (-9540) (-9438) (-9498) (-9395) (-9455) (-9353)
private def a35 : Fin 7 → ℤ := f7 9327 9267 9011 9267 9412 9353 9455
private def b27 : Fin 7 → ℤ := f7 2133 469 0 (-469) 0 854 1681
private def b28 : Fin 7 → ℤ := f7 47 (-422) (-2086) (-2556) (-2086) (-1232) 0
private def b29 : Fin 7 → ℤ := f7 260 (-913) (-1873) (-2342) (-1873) (-641) 213
private def b30 : Fin 7 → ℤ := f7 (-6613) 43 0 (-43) (-85) (-128) (-171)
private def b31 : Fin 7 → ℤ := f7 0 (-43) (-85) (-128) (-171) (-213) (-256)
private def b32 : Fin 7 → ℤ := f7 341 299 256 213 171 128 85
private def b33 : Fin 7 → ℤ := f7 128 85 43 0 (-213) (-85) (-6895)
private def b34 : Fin 7 → ℤ := f7 (-25856) (-26522) (-25941) (-25984) (-26027) (-26522) (-26249)
private def b35 : Fin 7 → ℤ := f7 25856 25813 25045 24789 25045 25643 25600
private def a36 : Fin 7 → ℤ := f7 (-51) 137 (-128) 0 (-171) 128 (-137)
private def a37 : Fin 7 → ℤ := f7 (-188) 0 (-265) (-171) (-384) (-43) (-273)
private def a38 : Fin 7 → ℤ := f7 162 (-9) (-691) (-179) (-691) (-51) 77
private def b36 : Fin 7 → ℤ := f7 (-6639) 17 0 (-154) (-324) 17 0
private def b37 : Fin 7 → ℤ := f7 (-1408) (-1067) (-1237) (-1391) (-1408) (-1067) (-1237)
private def b38 : Fin 7 → ℤ := f7 (-5248) (-5419) (-5572) (-5589) (-5248) (-5419) (-5572)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => m12 s + a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m13 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m15 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m14 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m16 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then R s == 52 && s.val != 5 && s.val != 13 else true) && (if i.val == 39 then R s == 52 else true) && (if i.val == 19 then decide (40 ≤ R s) else true) && (if i.val == 44 then decide (40 ≤ R s) else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 32 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 2449 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 95 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 11361 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 112 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -124 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 75 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 31 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 192 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -509 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 16 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 64 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -576 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 96 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 385 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 52 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 3 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun _ => 0), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 19701 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 21 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 235 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 31 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -612 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 128 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 4019 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -51 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 16 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 256 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 2, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 96 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -42 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 52 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -1152 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun _ => 0), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 29155 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -921 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 31 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 28897 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 128 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -420 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -6639 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1322177 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2253189 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : 40 ≤ R (q 19)) (hR44 : 40 ≤ R (q 44)) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h29n1 : q 29 ≠ 5) (h29n2 : q 29 ≠ 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then R (q i) == 52 && (q i).val != 5 && (q i).val != 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi
        have hn1 : ((q 29).val != 5) = true := bne_iff_ne.mpr (fun e => h29n1 (Fin.ext e))
        have hn2 : ((q 29).val != 13) = true := bne_iff_ne.mpr (fun e => h29n2 (Fin.ext e))
        simp [hR29, hn1, hn2]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 39
      · subst hi; simp [hR39]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, Bool.and_true]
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
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3575366 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 2449 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 95 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 11361 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 112 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -124 := by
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
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 75 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 31 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 128 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -509 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (16 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ -576 := by
    convert chainVal_zero_le_dpList xq sx0 (-576) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (96 * Sx q 9 ^ 2) ≤ 385 := by
    convert chainVal_zero_le_dpList xq sx1 385 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_43, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (52 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx2 3 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ 19701 := by
    convert chainVal_zero_le_dpList xq sx3 19701 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (21 * Sx q 7 ^ 2) ≤ 235 := by
    convert chainVal_zero_le_dpList xq sx4 235 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (31 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ -612 := by
    convert chainVal_zero_le_dpList xq sx5 (-612) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2) ≤ 4019 := by
    convert chainVal_zero_le_dpList xq sx6 4019 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -51 := by
    convert chainVal_zero_le_dpList xq sx7 (-51) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (16 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 256 := by
    convert chainVal_zero_le_dpList yq sy0 256 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (96 * Sy q 9 ^ 2) ≤ -42 := by
    convert chainVal_zero_le_dpList yq sy1 (-42) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_43, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (52 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2) ≤ -1152 := by
    convert chainVal_zero_le_dpList yq sy2 (-1152) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (0) ≤ 29155 := by
    convert chainVal_zero_le_dpList yq sy3 29155 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ -921 := by
    convert chainVal_zero_le_dpList yq sy4 (-921) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (31 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 28897 := by
    convert chainVal_zero_le_dpList yq sy5 28897 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2) ≤ -420 := by
    convert chainVal_zero_le_dpList yq sy6 (-420) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -6639 := by
    convert chainVal_zero_le_dpList yq sy7 (-6639) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (m12 (q 20) + a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m13 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m15 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m14 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m16 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 95 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 112 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 75 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 128 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 96 * Sx q 9 ^ 2 + 52 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2 + 21 * Sx q 7 ^ 2 + 31 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 16 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 96 * Sy q 9 ^ 2 + 52 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2 + 31 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 640 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-12948) (-9876) (-8852) (-4253) (-7074) 0 1) (f7 1 1 8792 (-7117) 133952 (-8125) 1) (f7 18891 21270 (-11525) 135616 (-9270) 1 0) (f7 1 (-7095) 231552 (-6265) (-6065) 1225 1) (f7 (-12948) 62768 (-12948) 21734 7279 305 28015) (f7 233856 (-12948) 610 11130 1 (-12948) 236160) (f7 (-12948) 29967 40964 4835 (-12948) 259200 (-6271))
private def V : Fin 49 → ℤ := f49 (f7 0 100079 70701 62607 70735 99774 0) (f7 99515 55069 35293 29696 35318 55119 99817) (f7 70587 35293 19220 16084 19220 35343 70859) (f7 62631 29588 16084 12948 16084 29719 62731) (f7 70631 35397 19220 16084 19220 35448 70933) (f7 0 55199 35423 29611 35448 55249 100519) (f7 0 0 70762 62742 70812 100018 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 593 6739 7089 6705 898 0) (f7 1157 6883 3427 1280 3402 6833 855) (f7 6853 3427 (-3732) (-8340) (-3732) 3377 6581) (f7 7065 1388 (-8340) (-12948) (-8340) 1257 6965) (f7 6809 3323 (-3732) (-8340) (-3732) 3272 6507) (f7 0 6753 3297 1365 3272 6703 153) (f7 0 0 6678 6954 6628 654 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 (-896) (-1536) (-1920) (-2300) 0) (f7 1536 384 (-512) (-1152) (-1788) (-1788) (-2300)) (f7 2176 1024 128 (-764) (-1404) (-1788) (-2044)) (f7 3072 1920 772 (-124) (-764) (-1276) (-1660)) (f7 4224 2820 1668 772 4 (-636) (-1020)) (f7 0 3972 2820 1796 900 260 (-124)) (f7 0 0 4100 2948 2052 1412 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-1363) 1152 768 1152 1536 0) (f7 3072 1152 0 (-8838) 0 1152 768) (f7 1349 768 (-15355) (-20719) (-384) 0 1152) (f7 793 1152 (-20731) (-384) (-768) (-384) 768) (f7 1379 2304 (-15282) (-20645) (-384) (-5935) 1152) (f7 0 4224 (-5917) (-8605) 768 1152 2304) (f7 0 0 4224 3072 2688 3072 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 1536 384 0 384 1536 0) (f7 2161 1152 0 (-384) 0 1152 1536) (f7 3456 1536 (-28415) (-33757) (-384) 0 384) (f7 3840 1920 768 (-384) (-35219) (-384) 0) (f7 4992 (-13985) 1152 (-33679) (-384) 0 384) (f7 0 (-3568) 2304 1152 768 1152 1536) (f7 0 0 609 3072 2688 3072 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 7804 5603 4282 3842 3402 0) (f7 2016 5603 (-8064) 2081 1641 1200 1641) (f7 6604 (-6880) 2081 760 (-22219) (-10287) 320) (f7 5283 3082 (-28086) (-33902) (-28036) (-561) (-120)) (f7 3962 (-6910) (-22196) (-28012) (-22146) (-120) 320) (f7 0 1321 0 (-13507) 0 (-440) 0) (f7 0 0 440 0 440 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 (-1149) 5163 3842 3402 2961 0) (f7 (-609) 5163 2961 1641 1200 760 1200) (f7 5163 (-10665) 1641 320 (-22660) (-561) (-120)) (f7 3842 1641 320 (-34342) (-561) (-1001) (-561)) (f7 3402 1200 (-22636) (-28452) (-120) (-10758) (-120)) (f7 0 881 (-440) (-881) (-440) (-120) (-1441)) (f7 0 0 0 (-440) 0 (-440) 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-21162) (-7336) (-4426) 3151 (-20856) 0) (f7 (-20598) (-2072) 2152 2565 2127 (-2122) (-20899)) (f7 1128 2152 3176 625 2673 2102 3126) (f7 (-4449) 2673 625 (-1423) 625 3013 (-4550)) (f7 (-7265) 2048 3022 4046 2673 1998 (-7567)) (f7 0 1024 2023 3022 1998 974 1998) (f7 0 0 (-7397) (-4561) 974 (-50) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 50 (-974) (-1998) (-3840) (-12719) 0) (f7 (-12460) (-974) (-1998) (-3022) (-2023) (-1024) 0) (f7 (-974) (-1998) (-6085) (-9669) (-3022) (-2048) (-3964)) (f7 (-2102) (-3013) (-9669) (-3022) (-9669) (-2673) (-1649)) (f7 (-3736) (-2102) (-6085) (-9669) (-6085) (-2152) (-1128)) (f7 0 (-1103) (-2127) (-2565) (-2152) (-1128) (-13464)) (f7 0 0 (-3151) (-2127) (-3917) (-12963) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 1177 (-7031) 568 0 (-19784) 0) (f7 1177 25 1177 1720 1152 (-2329) (-19827)) (f7 (-6917) 1177 930 (-1374) 930 1127 1480) (f7 (-4401) 1709 (-1374) (-3678) (-1374) 1311 456) (f7 1709 1073 2200 2571 2175 1023 (-129)) (f7 0 (-104) 1048 1419 1023 (-2458) (-20529)) (f7 0 0 (-104) (-4512) (-7142) (-1281) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 1281 129 (-267) 104 1256 0) (f7 1281 129 (-1023) (-1419) (-1048) 79 (-9738)) (f7 129 (-1023) (-2175) (-9718) (-5878) (-1073) (-1709)) (f7 (-456) (-2294) (-1023) (-13558) (-9718) (-2425) (-557)) (f7 (-1480) (-1127) (-5878) (-9718) (-5878) (-1177) (-25)) (f7 0 0 (-1152) (-2317) (-1177) (-25) (-10441)) (f7 0 0 0 (-568) (-25) (-1177) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-279) (-39) 679 (-2991) 3550 0) (f7 200 (-39) 200 439 1157 1397 (-348)) (f7 0 (-718) (-957) (-718) (-39) (-279) (-518)) (f7 (-1675) (-1914) (-2154) (-1914) (-1236) (-1475) (-1714)) (f7 (-4196) (-3111) (-2872) (-2632) (-1954) (-2193) (-2432)) (f7 0 (-3829) (-3589) (-2872) (-2193) (-2432) (-2672)) (f7 0 0 (-3829) (-3111) (-1954) (-2193) 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 48677 48438 48677 49395 50552 0) (f7 49156 48916 48677 48916 49595 48877 48638) (f7 47002 46763 47002 47720 48398 47681 47441) (f7 45327 45088 45327 46045 47241 46963 46723) (f7 44130 43891 44130 44848 46045 46723 46484) (f7 0 43173 43412 44130 45327 46523 46284) (f7 0 0 43173 43891 45088 46763 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 19200 12288 6912 3072 768 0) (f7 28416 19968 13056 7680 3840 1536 768) (f7 30720 22272 15360 9984 6144 3840 3072) (f7 34560 26112 19200 13824 9984 7680 6912) (f7 39936 31488 24576 19200 15360 13056 12288) (f7 0 38400 31488 26112 22272 19968 19200) (f7 0 0 39936 34560 30720 28416 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-1686) (-1143) (-599) (-1143) (-599) 0) (f7 (-1087) (-1143) (-8160) (-56) (-599) (-1143) (-599)) (f7 (-544) (-7983) (-17538) (-22911) (-17626) (-599) (-1258)) (f7 (-1141) (-544) 0 (-56) (-22868) (-964) (-1508)) (f7 (-544) (-1087) (-544) 0 (-544) (-568) (-1112)) (f7 0 (-544) (-7849) (-10547) (-7963) (-1112) (-1655)) (f7 0 0 (-544) 0 (-682) (-1226) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 682 0 (-2393) 0 544 0) (f7 1112 568 (-15139) 0 (-15253) (-4908) 544) (f7 568 (-14962) 0 (-544) 0 544 0) (f7 964 (-19171) (-35902) 0 (-35991) 0 (-2343)) (f7 599 (-14846) 599 (-35814) 0 544 0) (f7 0 599 56 (-488) 56 599 544) (f7 0 0 599 56 599 1143 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 1562 (-4086) 185 717 1537 0) (f7 (-15043) 154 1562 1207 1537 (-408) 1537) (f7 (-3972) 1562 154 (-3037) (-221) 1537 129) (f7 (-1967) 1315 (-93) (-5853) (-3037) 1184 (-2068)) (f7 814 1458 (-221) (-3037) 2816 1408 0) (f7 0 (-487) 1458 1293 1408 0 (-16047)) (f7 0 0 (-4147) (-2079) (-4197) (-15546) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-7570) 0 115 (-50) (-7265) 0) (f7 1408 0 (-1408) (-4579) (-2713) (-50) 0) (f7 0 (-2688) (-9079) (-13431) (-9079) (-2738) (-814)) (f7 224 (-4471) (-1408) (-17783) 93 (-4602) 93) (f7 (-129) (-1537) (-9079) (-13431) (-154) (-1562) (-888)) (f7 0 (-129) (-1537) (-4494) (-1562) (-154) 1254) (f7 0 0 (-717) (-185) (-154) (-1562) 0)
private def a0 : Fin 7 → ℤ := f7 12 (-2365) 74 (-254) 0 (-192) 62
private def a1 : Fin 7 → ℤ := f7 204 12 266 (-62) 192 0 254
private def a2 : Fin 7 → ℤ := f7 7295 7039 6752 6965 6709 6909 7345
private def a3 : Fin 7 → ℤ := f7 (-6783) (-7039) (-7295) (-7112) (-7368) (-7112) (-6732)
private def b0 : Fin 7 → ℤ := f7 204 (-3357) 266 (-62) 216 0 278
private def b1 : Fin 7 → ℤ := f7 (-12) (-228) 50 (-278) 0 (-216) 62
private def b2 : Fin 7 → ℤ := f7 100 (-156) (-556) (-206) (-462) (-206) 0
private def b3 : Fin 7 → ℤ := f7 412 156 (-612) (-868) (-612) 106 485
private def a4 : Fin 7 → ℤ := f7 1354 1379 43 896 0 1249 1219
private def a5 : Fin 7 → ℤ := f7 104 129 31 (-353) (-1249) 0 (-31)
private def a6 : Fin 7 → ℤ := f7 104 488 (-1902) (-1048) (-1988) 0 328
private def b4 : Fin 7 → ℤ := f7 409 384 0 (-25) (-991) 334 309
private def b5 : Fin 7 → ℤ := f7 434 409 25 0 (-25) 359 334
private def b6 : Fin 7 → ℤ := f7 100 75 (-1077) (-1461) (-1077) 25 0
private def a7 : Fin 7 → ℤ := f7 (-393) (-393) (-393) (-393) 1143 1143 1143
private def a8 : Fin 7 → ℤ := f7 (-1536) (-1536) (-1536) (-1536) (-1536) 0 0
private def a9 : Fin 7 → ℤ := f7 0 137 393 500 307 51 (-205)
private def a10 : Fin 7 → ℤ := f7 598 342 86 (-107) 0 256 393
private def b7 : Fin 7 → ℤ := f7 36062 36062 36062 36062 36505 36505 36505
private def b8 : Fin 7 → ℤ := f7 (-443) (-443) (-443) (-443) (-443) 0 0
private def b9 : Fin 7 → ℤ := f7 75 (-65) 479 621 494 16 0
private def b10 : Fin 7 → ℤ := f7 (-256) (-494) (-750) (-877) (-735) (-479) (-331)
private def a11 : Fin 7 → ℤ := f7 21743 21743 20246 16300 16300 16300 16300
private def a12 : Fin 7 → ℤ := f7 (-10305) (-6269) (-6269) (-6314) (-6269) (-6269) (-10215)
private def a13 : Fin 7 → ℤ := f7 6269 6269 6265 6269 6269 6269 6269
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 (-45) 0 0 0
private def b11 : Fin 7 → ℤ := f7 (-5836) (-5836) (-5437) (-5437) (-1502) 0 0
private def b12 : Fin 7 → ℤ := f7 (-3935) 0 0 0 0 0 (-3960)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 (-1901) (-1901) (-1502) (-3060) (-1511) (-1502) (-1502)
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 6998 6933 6894 6890 6817 6786 6712
private def a18 : Fin 7 → ℤ := f7 30884 30811 30780 30706 30703 30629 30599
private def a19 : Fin 7 → ℤ := f7 151 120 108 34 4 (-9) (-74)
private def a20 : Fin 7 → ℤ := f7 (-43) (-74) (-147) (-160) (-225) (-255) (-277)
private def a21 : Fin 7 → ℤ := f7 117 (-487) 21 0 (-65) (-95) (-108)
private def a22 : Fin 7 → ℤ := f7 13 86 74 0 (-31) (-43) (-264)
private def b17 : Fin 7 → ℤ := f7 25 (-1327) 0 (-13) (-25) (-38) (-50)
private def b18 : Fin 7 → ℤ := f7 38 25 13 0 (-13) (-68) (-38)
private def b19 : Fin 7 → ℤ := f7 0 (-13) (-25) (-38) (-50) (-63) (-75)
private def b20 : Fin 7 → ℤ := f7 125 113 75 63 75 63 50
private def b21 : Fin 7 → ℤ := f7 0 (-13) (-25) (-38) (-50) (-63) (-75)
private def b22 : Fin 7 → ℤ := f7 (-13) 25 13 0 (-13) (-25) (-63)
private def a23 : Fin 7 → ℤ := f7 134 0 (-86) (-220) (-306) (-440) (-526)
private def a24 : Fin 7 → ℤ := f7 355 220 134 0 (-86) (-220) (-306)
private def a25 : Fin 7 → ℤ := f7 (-155) 0 155 83 51 85 (-146)
private def a26 : Fin 7 → ℤ := f7 (-85) (-316) (-306) (-314) (-386) (-375) (-220)
private def b23 : Fin 7 → ℤ := f7 15338 15336 15427 15424 15516 15513 15605
private def b24 : Fin 7 → ℤ := f7 (-189) (-192) (-100) (-103) (-11) (-14) 77
private def b25 : Fin 7 → ℤ := f7 100 230 304 205 279 99 0
private def b26 : Fin 7 → ℤ := f7 100 (-80) (-179) (-105) (-431) (-130) 0
private def a27 : Fin 7 → ℤ := f7 2107 (-836) 491 0 447 (-965) 2030
private def a28 : Fin 7 → ℤ := f7 1515 0 (-493) (-984) (-451) 599 1046
private def a29 : Fin 7 → ℤ := f7 0 (-493) (-2008) (-2499) (-1965) (-1127) (-468)
private def a30 : Fin 7 → ℤ := f7 (-5412) 299 320 341 363 384 405
private def a31 : Fin 7 → ℤ := f7 (-21) 0 21 43 64 85 107
private def a32 : Fin 7 → ℤ := f7 2531 2552 0 2595 2616 2638 2659
private def a33 : Fin 7 → ℤ := f7 (-8103) (-2392) (-2534) (-2350) (-2638) (-2307) (-8238)
private def a34 : Fin 7 → ℤ := f7 (-608) (-587) (-566) (-544) (-523) (-656) (-480)
private def a35 : Fin 7 → ℤ := f7 384 406 150 406 470 491 512
private def b27 : Fin 7 → ℤ := f7 272 (-882) (-1443) (-2004) (-1493) (-982) 0
private def b28 : Fin 7 → ℤ := f7 0 (-561) (-1714) (-2275) (-1765) (-1254) 218
private def b29 : Fin 7 → ℤ := f7 1699 1051 0 (-576) (-66) 1406 1917
private def b30 : Fin 7 → ℤ := f7 (-1094) (-1095) (-1159) (-1161) (-1225) (-1226) (-1291)
private def b31 : Fin 7 → ℤ := f7 132 68 67 2 1 (-63) (-64)
private def b32 : Fin 7 → ℤ := f7 (-656) (-721) (-722) (-786) (-787) (-852) (-853)
private def b33 : Fin 7 → ℤ := f7 789 787 565 722 657 656 592
private def b34 : Fin 7 → ℤ := f7 (-16777) (-16841) (-16843) (-16907) (-16908) (-16972) (-16974)
private def b35 : Fin 7 → ℤ := f7 16777 16713 15945 15689 15945 16582 16581
private def a36 : Fin 7 → ℤ := f7 (-5522) 404 0 121 (-5) 275 148
private def a37 : Fin 7 → ℤ := f7 5796 5917 5513 5634 4661 5788 5662
private def a38 : Fin 7 → ℤ := f7 (-5508) (-5634) (-6386) (-5917) (-6429) (-5764) (-5643)
private def b36 : Fin 7 → ℤ := f7 (-5666) 176 (-209) 0 (-209) 45 (-307)
private def b37 : Fin 7 → ℤ := f7 728 887 (-265) 710 582 837 484
private def b38 : Fin 7 → ℤ := f7 (-451) (-660) (-1369) (-837) (-597) (-710) (-551)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => m12 s + a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m13 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m15 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m14 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m16 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then R s == 52 && s.val != 5 && s.val != 13 else true) && (if i.val == 39 then R s == 52 else true) && (if i.val == 19 then decide (40 ≤ R s) else true) && (if i.val == 44 then decide (40 ≤ R s) else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 32 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 4405 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 96 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 768 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 110 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -556 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 59 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 46570 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 192 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 135 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -536 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 17 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 64 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 217 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-2), fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 96 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1354 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 64 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun _ => 0), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 21743 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 18 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 37702 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 24 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -400 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 128 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1582 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 275 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 17 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 64 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 240 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 96 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 409 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 64 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 35806 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun _ => 0), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1502 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun s => 3 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -36 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 24 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 15516 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 128 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -1441 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 177 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1305705 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2192830 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : 40 ≤ R (q 19)) (hR44 : 40 ≤ R (q 44)) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h29n1 : q 29 ≠ 5) (h29n2 : q 29 ≠ 13) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then R (q i) == 52 && (q i).val != 5 && (q i).val != 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi
        have hn1 : ((q 29).val != 5) = true := bne_iff_ne.mpr (fun e => h29n1 (Fin.ext e))
        have hn2 : ((q 29).val != 13) = true := bne_iff_ne.mpr (fun e => h29n2 (Fin.ext e))
        simp [hR29, hn1, hn2]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 39
      · subst hi; simp [hR39]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, Bool.and_true]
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
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3498535 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 4405 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 768 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 110 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -556 := by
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
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 59 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 46570 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 135 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -536 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (17 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2) ≤ 217 := by
    convert chainVal_zero_le_dpList xq sx0 217 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (96 * Sx q 9 ^ 2) ≤ 1354 := by
    convert chainVal_zero_le_dpList xq sx1 1354 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_35, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (64 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ 21743 := by
    convert chainVal_zero_le_dpList xq sx3 21743 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (18 * Sx q 7 ^ 2) ≤ 37702 := by
    convert chainVal_zero_le_dpList xq sx4 37702 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (24 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ -400 := by
    convert chainVal_zero_le_dpList xq sx5 (-400) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2) ≤ 1582 := by
    convert chainVal_zero_le_dpList xq sx6 1582 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 275 := by
    convert chainVal_zero_le_dpList xq sx7 275 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (17 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2) ≤ 240 := by
    convert chainVal_zero_le_dpList yq sy0 240 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (96 * Sy q 9 ^ 2) ≤ 409 := by
    convert chainVal_zero_le_dpList yq sy1 409 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_35, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (64 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2) ≤ 35806 := by
    convert chainVal_zero_le_dpList yq sy2 35806 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (0) ≤ -1502 := by
    convert chainVal_zero_le_dpList yq sy3 (-1502) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (3 * Sy q 7 ^ 2) ≤ -36 := by
    convert chainVal_zero_le_dpList yq sy4 (-36) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq41, Yf_42]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (24 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 15516 := by
    convert chainVal_zero_le_dpList yq sy5 15516 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2) ≤ -1441 := by
    convert chainVal_zero_le_dpList yq sy6 (-1441) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 177 := by
    convert chainVal_zero_le_dpList yq sy7 177 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (m12 (q 20) + a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m13 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m15 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m14 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m16 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 110 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 59 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 135 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 17 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 96 * Sx q 9 ^ 2 + 64 * Sx q 20 ^ 2 + 64 * Sx q 10 ^ 2 + 18 * Sx q 7 ^ 2 + 24 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 17 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 96 * Sy q 9 ^ 2 + 64 * Sy q 20 ^ 2 + 64 * Sy q 10 ^ 2 + 3 * Sy q 7 ^ 2 + 24 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 640 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 5599 6367 6623 7760 5168 0 15567) (f7 14327 8848 0 7134 33488 6827 0) (f7 0 0 6224 33904 6800 0 0) (f7 1 7440 57888 6825 8654 8850 12560) (f7 5599 24797 5599 1 10452 8656 11600) (f7 58464 5599 8720 9941 17833 5599 59040) (f7 5599 0 18664 9459 5599 64800 7280)
private def V : Fin 49 → ℤ := f49 (f7 0 16286 9038 7006 9038 16670 0) (f7 16498 5166 0 (-1436) 0 5166 16670) (f7 9038 0 (-4031) (-4815) (-4031) 0 9038) (f7 6969 (-1439) (-4815) (-5599) (-4815) (-1419) 7006) (f7 9038 0 (-4031) (-4815) (-4031) 0 9038) (f7 0 5166 0 (-1436) 0 5166 16286) (f7 0 0 9166 7006 9040 16462 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 8882 10322 10418 10322 8498 0) (f7 8670 10322 9680 9180 9680 10322 10290) (f7 10322 9680 7903 6751 7903 9680 10322) (f7 10455 9183 6751 5599 6751 9163 10418) (f7 10322 9680 7903 6751 7903 9680 10322) (f7 0 10322 9680 9180 9680 10322 8882) (f7 0 0 10194 10418 10320 8706 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 512 288 128 32 0 0) (f7 832 544 320 160 64 32 0) (f7 928 640 416 256 160 128 32) (f7 1088 800 576 416 320 224 128) (f7 1312 1024 800 640 544 384 288) (f7 0 1312 1088 928 768 608 512) (f7 0 0 1440 1280 1056 896 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 3092 3956 3860 3956 3860 0) (f7 4628 4148 2353 1662 3860 3956 3860) (f7 4532 2353 0 3668 3764 3860 3956) (f7 4628 4148 (-1344) 3764 3668 3764 3860) (f7 4532 4436 0 (-1344) 0 3860 3956) (f7 0 3572 4436 1662 2353 4148 3092) (f7 0 0 3828 3860 4532 2916 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 3810 3522 3426 3522 3618 0) (f7 4194 3714 0 3330 3426 3522 3618) (f7 3522 0 (-3505) (-5233) 3330 192 3522) (f7 4386 3906 (-5233) 3522 (-5233) 3330 3426) (f7 3522 4194 3906 3618 3522 3426 3522) (f7 0 4674 4194 (-1076) 3810 2562 3810) (f7 0 0 3394 3042 4290 3826 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 1227 1293 1007 912 817 0) (f7 1364 1293 817 (-2122) 436 340 373) (f7 1552 1007 (-4577) (-6275) 150 (-2254) 87) (f7 1266 (-2114) (-5920) 150 54 (-41) (-8)) (f7 1171 (-1548) 408 122 (-5083) 0 (-35)) (f7 0 599 313 218 122 95 (-131)) (f7 0 0 286 191 286 (-656) 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 2228 1620 792 858 762 0) (f7 2037 1108 (-1068) (-2174) 381 286 381) (f7 1560 (-1257) 798 (-6326) 95 (-2080) 95) (f7 1274 (-1946) 512 (-7670) 0 (-95) 0) (f7 1179 703 (-4691) (-6449) 95 0 (-27)) (f7 0 607 321 226 191 163 (-122)) (f7 0 0 294 199 232 136 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-5662) (-2302) (-1566) 500 (-6046) 0) (f7 638 (-1022) 256 500 256 (-1022) 256) (f7 512 256 512 (-113) 512 256 (-2302)) (f7 (-1529) 512 768 (-625) 256 379 (-1566)) (f7 (-2302) 256 399 (-113) 512 256 (-2302)) (f7 0 0 256 396 256 (-1022) (-5662)) (f7 0 0 (-2430) (-1566) (-2304) (-5838) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 256 0 (-542) 0 (-3486) 0) (f7 0 (-382) (-256) (-396) (-256) 0 (-3486)) (f7 0 (-256) (-512) (-256) (-512) (-256) 0) (f7 (-505) (-379) (-256) (-512) (-768) (-512) (-256)) (f7 0 (-256) (-512) (-256) (-512) (-256) (-512)) (f7 0 0 (-256) (-500) (-256) (-382) (-638)) (f7 0 0 (-500) (-244) 0 (-126) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-5406) (-288) (-1566) (-288) 0 0) (f7 0 (-1086) 0 288 0 (-1086) 0) (f7 (-2238) 0 (-49) 576 (-49) 0 281) (f7 (-209) 79 576 (-1201) 569 281 (-7)) (f7 (-66) 0 (-49) 576 (-49) 0 (-2238)) (f7 0 (-66) 0 76 0 (-1086) (-576)) (f7 0 0 (-2366) 30 (-288) (-576) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 576 258 (-30) 258 (-2718) 0) (f7 576 66 0 (-288) 0 66 354) (f7 288 0 (-288) (-2161) (-288) 0 66) (f7 7 (-281) (-569) (-3121) (-2161) (-288) 209) (f7 (-318) 0 (-1201) (-576) (-1201) 0 288) (f7 0 288 0 (-288) 0 288 (-2334)) (f7 0 0 288 0 288 576 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-877) (-1087) 0) (f7 0 0 0 0 0 0 (-1070)) (f7 0 0 0 0 0 0 (-899)) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 (-899)) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 4800 3072 1728 768 192 0) (f7 7104 4992 3264 1920 960 384 192) (f7 7680 5568 3840 2496 1536 960 768) (f7 8640 6528 4800 3456 2496 1920 1728) (f7 9984 7872 6144 4800 3840 3264 3072) (f7 0 9600 7872 6528 5568 4992 4800) (f7 0 0 9984 8640 7680 7104 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-34) 125 319 300 319 0) (f7 (-55) 104 0 159 319 159 319) (f7 104 (-1474) 159 (-5169) (-3819) (-1456) 159) (f7 319 478 319 (-6511) 319 159 319) (f7 159 319 478 319 (-3818) (-1454) 159) (f7 0 159 319 194 294 134 0) (f7 0 0 159 35 134 (-893) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 129 (-148) 69 (-55) 104 0) (f7 104 (-30) (-189) (-90) (-214) (-1277) 104) (f7 (-55) 104 (-7101) (-214) (-7086) (-214) (-55)) (f7 (-214) (-4361) (-214) (-55) (-214) (-373) (-216)) (f7 (-55) (-3681) (-7175) (-8893) (-7160) (-3647) (-55)) (f7 0 (-55) (-214) (-55) 104 0 159) (f7 0 0 (-196) (-214) (-55) 138 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-4382) (-222) (-404) (-96) (-4766) 0) (f7 0 (-352) 0 (-52) 0 (-702) 0) (f7 (-352) 0 (-52) (-1137) (-433) 0 (-352)) (f7 (-384) (-32) (-1137) (-1841) 0 (-69) (-1054)) (f7 (-1598) 0 (-433) 802 (-433) 0 (-352)) (f7 0 (-702) 0 (-52) 0 (-352) 0) (f7 0 0 (-1726) (-404) (-224) (-4558) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-1408) 224 404 352 704 0) (f7 0 352 (-98) (-534) (-98) 352 (-1792)) (f7 352 0 (-450) (-802) (-450) 0 352) (f7 421 69 (-98) (-3860) (-98) 32 384) (f7 352 0 352 404 (-1684) 0 352) (f7 0 352 0 52 (-98) 352 0) (f7 0 0 96 404 222 574 0)
private def a0 : Fin 7 → ℤ := f7 13253 13060 13632 13439 13754 13561 14133
private def a1 : Fin 7 → ℤ := f7 (-308) (-501) 70 (-122) 193 0 571
private def a2 : Fin 7 → ℤ := f7 (-929) (-609) (-289) (-156) (-97) (-39) 25
private def a3 : Fin 7 → ℤ := f7 (-511) (-575) (-511) (-319) (-64) 256 576
private def b0 : Fin 7 → ℤ := f7 (-762) (-606) (-384) (-222) 0 222 444
private def b1 : Fin 7 → ℤ := f7 12791 12787 13169 13391 13613 13609 13997
private def b2 : Fin 7 → ℤ := f7 (-3716) (-3396) (-3076) (-2756) (-2436) (-3396) (-1665)
private def b3 : Fin 7 → ℤ := f7 (-704) 0 832 1792 2880 4096 4416
private def a4 : Fin 7 → ℤ := f7 162 162 0 66 0 162 162
private def a5 : Fin 7 → ℤ := f7 96 96 0 0 0 96 96
private def a6 : Fin 7 → ℤ := f7 0 0 (-594) (-384) (-288) 0 0
private def b4 : Fin 7 → ℤ := f7 101 32 (-130) (-32) 0 32 64
private def b5 : Fin 7 → ℤ := f7 165 96 0 32 64 96 128
private def b6 : Fin 7 → ℤ := f7 (-32) (-128) (-224) (-293) (-197) (-101) (-96)
private def a7 : Fin 7 → ℤ := f7 (-11915) (-12011) (-12470) (-12697) (-12470) (-12697) (-12794)
private def a8 : Fin 7 → ℤ := f7 879 652 193 97 0 97 0
private def a9 : Fin 7 → ℤ := f7 11587 11915 11851 11721 11653 11523 11459
private def a10 : Fin 7 → ℤ := f7 455 326 (-890) (-1978) (-2938) (-3770) (-4474)
private def b7 : Fin 7 → ℤ := f7 29929 30028 30127 30226 31008 30974 31073
private def b8 : Fin 7 → ℤ := f7 (-1045) (-1079) (-980) (-881) (-782) 0 99
private def b9 : Fin 7 → ℤ := f7 (-262) (-241) (-177) 0 192 (-21) (-3)
private def b10 : Fin 7 → ℤ := f7 (-4538) (-3834) (-3002) (-2042) (-954) 262 283
private def a11 : Fin 7 → ℤ := f7 13714 13714 13714 12553 12553 12553 12553
private def a12 : Fin 7 → ℤ := f7 (-8287) (-8287) (-8287) (-8304) (-8287) (-8287) (-9449)
private def a13 : Fin 7 → ℤ := f7 8287 8287 8287 8287 8287 8287 8287
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 (-1127) (-1127) (-1127) (-1127) 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-1127) 0 0 (-20) 0 0 (-1164)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 (-192) 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 (-1145) 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-1182) 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 (-576) 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 12094 12094 12096 12095 12094 12094 12096
private def a24 : Fin 7 → ℤ := f7 1 1 (-73) (-392) 1 1 (-79)
private def a25 : Fin 7 → ℤ := f7 (-2) (-1) (-5) (-5) (-3) (-1) (-2)
private def a26 : Fin 7 → ℤ := f7 0 (-1) 1 3 0 (-1) 0
private def b23 : Fin 7 → ℤ := f7 43 19 23 16 10 0 (-11)
private def b24 : Fin 7 → ℤ := f7 16246 16240 16229 16219 16214 16207 16211
private def b25 : Fin 7 → ℤ := f7 3 7 3 0 (-12) (-9) (-34)
private def b26 : Fin 7 → ℤ := f7 0 (-129) (-21) (-34) (-130) (-129) (-37)
private def a27 : Fin 7 → ℤ := f7 306 153 0 (-187) 0 (-153) (-306)
private def a28 : Fin 7 → ℤ := f7 (-1208) (-1361) (-1745) (-1898) (-2051) (-2179) (-2051)
private def a29 : Fin 7 → ℤ := f7 537 153 0 (-153) (-306) (-434) (-306)
private def a30 : Fin 7 → ℤ := f7 106 1642 1583 1642 1583 1642 0
private def a31 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a32 : Fin 7 → ℤ := f7 (-59) (-59) (-59) (-59) (-59) (-59) (-59)
private def a33 : Fin 7 → ℤ := f7 (-1612) 30 0 30 (-30) 30 (-1612)
private def a34 : Fin 7 → ℤ := f7 (-226) (-286) (-226) (-226) (-226) (-286) (-226)
private def a35 : Fin 7 → ℤ := f7 256 192 64 0 64 256 256
private def b27 : Fin 7 → ℤ := f7 13522 13035 13701 13605 13826 14087 14405
private def b28 : Fin 7 → ℤ := f7 (-621) (-673) (-496) (-539) (-318) 0 261
private def b29 : Fin 7 → ℤ := f7 285 233 411 411 160 850 1168
private def b30 : Fin 7 → ℤ := f7 66 69 49 66 0 49 (-329)
private def b31 : Fin 7 → ℤ := f7 (-428) (-448) (-448) (-465) (-650) (-668) (-687)
private def b32 : Fin 7 → ℤ := f7 (-37) (-20) (-39) (-74) (-795) (-262) (-282)
private def b33 : Fin 7 → ℤ := f7 22 25 5 22 2 5 (-15)
private def b34 : Fin 7 → ℤ := f7 (-54) (-74) (-71) (-91) (-89) (-224) (-91)
private def b35 : Fin 7 → ℤ := f7 (-14311) (-11687) (-8935) (-6055) (-3047) 89 69
private def a36 : Fin 7 → ℤ := f7 7 49 0 42 0 49 7
private def a37 : Fin 7 → ℤ := f7 25 66 17 59 0 66 25
private def a38 : Fin 7 → ℤ := f7 0 (-42) (-209) (-49) (-209) (-42) 0
private def b36 : Fin 7 → ℤ := f7 (-22) 10 (-76) 0 (-76) (-10) (-59)
private def b37 : Fin 7 → ℤ := f7 15 66 17 49 0 66 (-10)
private def b38 : Fin 7 → ℤ := f7 (-12) (-89) (-258) (-98) (-66) (-89) (-49)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => m12 s + a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m13 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m15 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m14 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m16 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then R s == 52 && s.val != 1 && s.val != 7 else true) && (if i.val == 19 then decide (40 ≤ R s) else true) && (if i.val == 44 then decide (40 ≤ R s) else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 10290 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 24 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 7286 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 23 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 257 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 48 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 39 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 111 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 8 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 13568 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 24 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 162 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 8 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun _ => 0), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 13714 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun _ => 0), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 40 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 12098 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 32 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 16 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 48 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 67 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 8 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 14031 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 2, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 24 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 32 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 19 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 30068 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun _ => 0), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun _ => 0), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 40 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 16237 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 32 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 16 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 13867 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 48 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -22 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 610155 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 173244 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : 40 ≤ R (q 19)) (hR44 : 40 ≤ R (q 44)) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h29 : q 29 = 5 ∨ q 29 = 13) (h39n1 : q 39 ≠ 1) (h39n2 : q 39 ≠ 7) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then R (q i) == 52 && (q i).val != 1 && (q i).val != 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi
        have hn1 : ((q 39).val != 1) = true := bne_iff_ne.mpr (fun e => h39n1 (Fin.ext e))
        have hn2 : ((q 39).val != 7) = true := bne_iff_ne.mpr (fun e => h39n2 (Fin.ext e))
        simp [hR39, hn1, hn2]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 783399 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 10290 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 7286 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 23 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 257 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 39 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 111 := by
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
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (8 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 13568 := by
    convert chainVal_zero_le_dpList xq sx0 13568 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (24 * Sx q 9 ^ 2) ≤ 162 := by
    convert chainVal_zero_le_dpList xq sx1 162 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_43, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (8 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx2 2 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ 13714 := by
    convert chainVal_zero_le_dpList xq sx3 13714 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (40 * Sx q 11 ^ 2) ≤ 12098 := by
    convert chainVal_zero_le_dpList xq sx5 12098 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 67 := by
    convert chainVal_zero_le_dpList xq sx7 67 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (8 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 14031 := by
    convert chainVal_zero_le_dpList yq sy0 14031 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (24 * Sy q 9 ^ 2) ≤ 32 := by
    convert chainVal_zero_le_dpList yq sy1 32 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_43, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (19 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ 30068 := by
    convert chainVal_zero_le_dpList yq sy2 30068 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (40 * Sy q 11 ^ 2) ≤ 16237 := by
    convert chainVal_zero_le_dpList yq sy5 16237 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ 13867 := by
    convert chainVal_zero_le_dpList yq sy6 13867 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -22 := by
    convert chainVal_zero_le_dpList yq sy7 (-22) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (m12 (q 20) + a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m13 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m15 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m14 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m16 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 23 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 39 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 24 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 40 * Sx q 11 ^ 2 + 32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 24 * Sy q 9 ^ 2 + 19 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 40 * Sy q 11 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 160 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-10817) (-9281) (-8769) (-6529) (-18787) 0 (-7489)) (f7 1247 (-4305) 0 (-7691) 66976 (-8383) 1560) (f7 4565 4167 (-10817) 67808 (-9025) 25102 0) (f7 1612 (-7169) 115776 169 (-4439) (-2725) 2) (f7 (-10817) 25993 (-10817) 1 (-1239) (-3521) 0) (f7 116928 (-10817) (-4033) (-2495) 13526 (-10817) 118080) (f7 (-10817) 1 12582 (-3199) (-10817) 129600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 54687 40191 36153 40191 55455 0) (f7 54909 32447 22049 19199 22049 32447 55495) (f7 40191 22049 13953 12385 13953 22049 40313) (f7 36043 19137 12385 10817 12385 19261 36229) (f7 40191 22049 13953 12385 13953 22049 40293) (f7 0 32447 22049 19199 22049 32447 54829) (f7 0 0 40472 36153 40319 55017 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-4351) (-1471) (-1305) (-1471) (-5119) 0) (f7 (-4573) (-1471) (-2689) (-3711) (-2689) (-1471) (-1535)) (f7 (-1471) (-2689) (-6209) (-8513) (-6209) (-2689) (-1593)) (f7 (-1195) (-3649) (-8513) (-10817) (-8513) (-3773) (-1381)) (f7 (-1471) (-2689) (-6209) (-8513) (-6209) (-2689) (-1573)) (f7 0 (-1471) (-2689) (-3711) (-2689) (-1471) (-4493)) (f7 0 0 (-1752) (-1305) (-1599) (-4681) 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 1024 576 256 64 0 0) (f7 1664 1088 640 320 128 64 0) (f7 1856 1280 832 512 320 256 64) (f7 2176 1600 1152 832 640 448 256) (f7 2624 2048 1600 1280 1088 768 576) (f7 0 2624 2176 1856 1536 1216 1024) (f7 0 0 2880 2560 2112 1792 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 (-234) 761 571 761 (-1736) 0) (f7 (-428) 761 190 0 (-2342) 669 860) (f7 1523 571 0 (-9682) 0 479 669) (f7 1713 761 190 0 190 289 479) (f7 1499 1332 761 571 (-7035) (-2365) 669) (f7 0 2284 1713 (-3707) (-2328) 1050 (-1064)) (f7 0 0 1750 1841 1903 (-28) 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 473 (-98) (-289) (-98) 0 0) (f7 1234 282 (-289) (-479) (-289) (-2077) 381) (f7 878 92 (-479) (-16679) (-14019) (-6753) (-190)) (f7 (-7) 282 (-17483) (-20144) (-381) (-571) (-381)) (f7 858 853 (-14039) (-16699) (-190) (-381) (-190)) (f7 0 1805 1234 952 381 (-2064) 381) (f7 0 0 324 415 477 1142 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 3582 2639 1300 1389 1196 0) (f7 2431 2639 1697 1131 (-3597) 253 65) (f7 3394 2074 (-9206) (-12792) 0 (-4082) (-501)) (f7 2292 (-4305) (-11911) (-15496) (-189) (-501) (-689)) (f7 2143 (-3218) (-9479) (-189) (-377) (-4355) (-754)) (f7 0 1012 446 0 (-189) (-377) (-943)) (f7 0 0 381 189 0 (-943) 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 9675 8732 7782 7224 7035 0) (f7 9675 8732 7789 1466 6281 6093 5900) (f7 8732 7789 7224 (-6311) 5715 912 5334) (f7 8166 1093 (-6512) 6093 5527 5338 5146) (f7 7978 7035 (-3644) 5904 5715 5527 5081) (f7 0 6847 2110 6093 5904 5715 4396) (f7 0 0 6216 6028 5715 5150 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 1728 1986 1474 0 0 0) (f7 (-10395) (-894) 1728 1986 1728 (-894) 2558) (f7 1216 1728 2240 1024 2240 1728 2046) (f7 1536 2048 1728 0 1024 1924 (-2084)) (f7 2048 1728 2240 1024 2240 1728 (-3556)) (f7 0 2046 1728 1986 1728 1216 (-10316)) (f7 0 0 2240 (-2008) 2240 (-10503) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-7486) (-2240) (-1728) (-3070) (-8254) 0) (f7 (-704) (-1216) (-1728) (-1986) (-1728) (-2046) (-8294)) (f7 (-3070) (-1728) (-2240) (-1728) (-3712) (-1728) (-3192)) (f7 (-2282) (-1924) (-5504) (-7296) (-1728) (-2300) (-1536)) (f7 (-2046) (-1728) (-3712) (-5504) (-3712) (-1728) (-1216)) (f7 0 (-2046) (-1728) (-2238) (-1728) (-1216) (-704)) (f7 0 0 (-3351) (-1474) (-1986) (-7815) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-10302) 0 (-2648) (-3966) 576 0) (f7 (-10523) 0 576 1152 576 (-1662) 576) (f7 (-3966) 576 1152 (-640) 1152 576 0) (f7 (-2538) 1152 (-640) (-1792) (-640) 644 576) (f7 (-3966) 576 512 (-640) 1152 576 (-4068)) (f7 0 (-1662) 576 1152 576 (-1662) 576) (f7 0 0 0 (-2648) 0 576 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-5310) 0 (-576) 0 (-6078) 0) (f7 (-5531) 0 (-576) (-1214) (-576) (-510) (-6118)) (f7 (-1278) (-576) (-1152) (-4864) (-2944) (-576) 0) (f7 (-618) (-1152) (-576) 0 (-4864) (-1276) (-804)) (f7 0 (-576) (-2944) (-4864) (-2944) (-576) 0) (f7 0 0 (-576) (-1214) (-576) 0 576) (f7 0 0 0 (-576) 0 576 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 337 375 187 (-972) (-1276) 0) (f7 412 375 262 150 37 0 (-4770)) (f7 450 262 150 112 0 (-37) (-4268)) (f7 262 225 112 150 37 0 (-37)) (f7 150 112 150 112 150 112 (-4548)) (f7 0 0 37 150 262 300 (-3005)) (f7 0 0 0 112 300 562 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-562) (-525) (-412) (-225) 37 0) (f7 (-487) (-525) (-487) (-375) (-187) (-75) (-112)) (f7 (-375) (-412) (-375) (-262) (-150) (-262) (-300)) (f7 (-187) (-225) (-187) (-75) (-262) (-375) (-412)) (f7 75 37 (-75) (-187) (-300) (-412) (-450)) (f7 0 0 (-187) (-300) (-337) (-375) (-412)) (f7 0 0 (-225) (-337) (-375) (-337) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 9600 6144 3456 1536 384 0) (f7 14208 9984 6528 3840 1920 768 384) (f7 15360 11136 7680 4992 3072 1920 1536) (f7 17280 13056 9600 6912 4992 3840 3456) (f7 19968 15744 12288 9600 7680 6528 6144) (f7 0 19200 15744 13056 11136 9984 9600) (f7 0 0 19968 17280 15360 14208 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 672 980 672 980 672 0) (f7 523 830 672 980 672 0 (-1672)) (f7 830 672 980 1287 980 672 708) (f7 1287 980 800 1107 800 (-3904) 800) (f7 980 800 492 800 (-7124) 800 662) (f7 0 492 800 1107 800 492 (-1074)) (f7 0 0 492 800 492 (-1455) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 615 308 (-869) 308 615 0) (f7 445 308 0 (-9003) (-6864) 308 128) (f7 137 0 308 (-17294) 308 0 (-180)) (f7 (-186) 308 0 (-180) 0 (-180) (-487)) (f7 91 128 (-180) (-17361) (-13940) 128 (-180)) (f7 0 435 128 (-180) 128 (-30) 277) (f7 0 0 (-280) 128 (-180) 128 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-8830) (-704) (-742) (-3262) (-9598) 0) (f7 (-9051) (-1470) 0 (-38) 0 (-1470) 0) (f7 (-704) 0 (-832) (-2240) (-832) 0 (-3384)) (f7 (-768) (-64) (-2240) (-3648) (-2240) (-188) (-2276)) (f7 (-704) 0 (-832) (-2240) 0 0 (-3364)) (f7 0 (-1470) 0 (-126) 0 (-704) 0) (f7 0 0 (-448) (-830) (-448) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-2816) 448 830 448 0 0) (f7 (-3037) 704 (-130) 126 0 704 (-3624)) (f7 704 0 0 (-5442) (-3266) 0 704) (f7 892 (-962) 0 0 768 (-1086) 768) (f7 704 0 704 (-5442) 704 (-130) 346) (f7 0 704 (-130) (-1024) (-130) 704 1408) (f7 0 0 167 742 704 0 0)
private def a0 : Fin 7 → ℤ := f7 (-373) (-445) 367 0 641 710 1381
private def a1 : Fin 7 → ℤ := f7 (-1083) (-1013) (-342) (-273) (-69) 0 671
private def a2 : Fin 7 → ℤ := f7 (-1556) (-916) (-276) 0 137 273 (-1837)
private def a3 : Fin 7 → ℤ := f7 128 265 401 677 1061 1701 2341
private def b0 : Fin 7 → ℤ := f7 (-740) (-438) 0 514 1027 699 2055
private def b1 : Fin 7 → ℤ := f7 (-1700) (-1397) (-960) (-1092) 67 581 1095
private def b2 : Fin 7 → ℤ := f7 (-2442) (-1802) (-1162) (-581) 0 (-1802) 1280
private def b3 : Fin 7 → ℤ := f7 (-6258) (-4850) (-3186) (-1266) 910 3342 3982
private def a4 : Fin 7 → ℤ := f7 27 82 0 (-55) (-110) 82 27
private def a5 : Fin 7 → ℤ := f7 (-1361) (-1306) (-1388) (-1443) (-1498) (-1306) (-1361)
private def a6 : Fin 7 → ℤ := f7 1251 1443 1388 1196 0 1306 1388
private def b4 : Fin 7 → ℤ := f7 285 192 186 93 0 192 99
private def b5 : Fin 7 → ℤ := f7 93 0 (-93) (-99) (-192) 0 (-93)
private def b6 : Fin 7 → ℤ := f7 192 99 (-93) (-285) (-93) 99 6
private def a7 : Fin 7 → ℤ := f7 0 (-150) (-1310) (-1583) (-1010) (-1249) (-1400)
private def a8 : Fin 7 → ℤ := f7 1400 1127 (-33) (-183) (-300) 150 0
private def a9 : Fin 7 → ℤ := f7 281 451 621 448 300 128 0
private def a10 : Fin 7 → ℤ := f7 128 (-44) (-1964) (-3628) (-5036) (-6188) (-7084)
private def b7 : Fin 7 → ℤ := f7 (-160) 0 160 320 75 1003 4622
private def b8 : Fin 7 → ℤ := f7 (-4622) (-4462) (-4301) (-2384) (-3619) 0 160
private def b9 : Fin 7 → ℤ := f7 (-448) (-484) (-367) 0 384 740 (-364)
private def b10 : Fin 7 → ℤ := f7 (-9116) (-7708) (-6044) (-4124) (-1948) 484 448
private def a11 : Fin 7 → ℤ := f7 5313 5313 5313 4083 4083 4083 4083
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1230)
private def a14 : Fin 7 → ℤ := f7 2657 2657 2657 2657 2657 2657 2657
private def a15 : Fin 7 → ℤ := f7 (-2657) (-2657) (-2657) (-2657) (-2657) (-2657) (-2657)
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 (-2346) (-2284) (-2346) (-2346) 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-2346) 0 0 (-62) 0 0 0
private def b13 : Fin 7 → ℤ := f7 (-738) (-738) 0 (-26) 0 0 0
private def b14 : Fin 7 → ℤ := f7 6533 7489 7489 6695 7489 7197 7489
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 (-7489) (-7489) (-7489) (-7489) (-7489) (-7489) (-10021)
private def a17 : Fin 7 → ℤ := f7 48 13 22 33 35 0 8
private def a18 : Fin 7 → ℤ := f7 0 (-35) (-33) (-25) (-13) (-48) (-703)
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-40)
private def a20 : Fin 7 → ℤ := f7 0 (-40) (-122) (-120) (-40) (-80) (-80)
private def a21 : Fin 7 → ℤ := f7 40 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-120) 0 0 0 0 0 (-120)
private def b17 : Fin 7 → ℤ := f7 13 5 0 (-2) 0 2 3
private def b18 : Fin 7 → ℤ := f7 13 5 0 (-2) 0 2 3
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-10)
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-132) (-99) (-66) (-33) 0 (-32) 66
private def a24 : Fin 7 → ℤ := f7 32 0 33 (-599) 99 132 165
private def a25 : Fin 7 → ℤ := f7 (-116) (-6) (-10) (-54) (-1) (-6) (-50)
private def a26 : Fin 7 → ℤ := f7 (-66) (-122) (-115) (-62) (-106) (-122) 0
private def b23 : Fin 7 → ℤ := f7 (-6) (-102) (-82) 0 71 89 (-7)
private def b24 : Fin 7 → ℤ := f7 9958 9978 9882 9900 9935 10002 10073
private def b25 : Fin 7 → ℤ := f7 (-30) 0 (-94) (-110) (-112) (-108) (-216)
private def b26 : Fin 7 → ℤ := f7 106 (-110) (-5) 0 (-83) (-110) (-80)
private def a27 : Fin 7 → ℤ := f7 1016 620 364 0 364 108 736
private def a28 : Fin 7 → ℤ := f7 (-108) (-364) (-1132) (-1388) (-1132) (-1016) (-760)
private def a29 : Fin 7 → ℤ := f7 1024 256 0 (-256) 0 116 372
private def a30 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a31 : Fin 7 → ℤ := f7 (-105) (-105) (-105) (-105) (-105) (-105) (-105)
private def a32 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a33 : Fin 7 → ℤ := f7 (-3354) 0 (-68) 0 0 0 0
private def a34 : Fin 7 → ℤ := f7 (-394) (-690) (-414) (-394) (-394) (-394) (-394)
private def a35 : Fin 7 → ℤ := f7 128 0 (-256) (-384) (-256) 128 128
private def b27 : Fin 7 → ℤ := f7 0 (-382) (-652) (-742) (-500) (-526) (-102)
private def b28 : Fin 7 → ℤ := f7 (-220) (-310) (-692) (-962) (-720) 0 424
private def b29 : Fin 7 → ℤ := f7 1755 1666 0 717 959 1679 2399
private def b30 : Fin 7 → ℤ := f7 10544 10530 10482 10468 10420 10406 7038
private def b31 : Fin 7 → ℤ := f7 62 14 0 (-48) (-62) (-110) (-124)
private def b32 : Fin 7 → ℤ := f7 (-11472) (-11486) (-11534) (-11616) (-11596) (-11644) (-11658)
private def b33 : Fin 7 → ℤ := f7 (-8412) (-8426) (-8474) (-8488) (-8536) (-8550) (-8598)
private def b34 : Fin 7 → ℤ := f7 3584 3536 3460 3474 3460 3412 3398
private def b35 : Fin 7 → ℤ := f7 (-24192) (-18944) (-13440) (-7680) (-1664) 4608 4560
private def a36 : Fin 7 → ℤ := f7 18 64 0 82 0 64 (-18)
private def a37 : Fin 7 → ℤ := f7 (-164) (-82) (-148) (-100) (-148) (-82) (-164)
private def a38 : Fin 7 → ℤ := f7 82 0 (-322) 18 (-302) 0 82
private def b36 : Fin 7 → ℤ := f7 (-22) 44 22 0 (-130) (-66) (-86)
private def b37 : Fin 7 → ℤ := f7 (-112) (-22) (-44) (-66) (-88) (-22) (-298)
private def b38 : Fin 7 → ℤ := f7 130 0 (-338) (-44) 22 0 (-56)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => m12 s + a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m13 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m15 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m14 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m16 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then R s == 52 && s.val != 1 && s.val != 7 else true) && (if i.val == 19 then decide (40 ≤ R s) else true) && (if i.val == 44 then decide (40 ≤ R s) else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -1535 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 47 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 221 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 47 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 5349 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 9 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 25 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 96 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 76 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 807 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 16 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1276 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-2), fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 48 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 27 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 5 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 138 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun _ => 0), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 5313 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 10 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 62 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 3 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -16 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 64 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 16 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 2087 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 48 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 192 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 48 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 34 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun _ => 0), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 26 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 3 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 9968 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 64 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -22 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 510080 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1296276 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : 40 ≤ R (q 19)) (hR44 : 40 ≤ R (q 44)) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h29 : q 29 = 5 ∨ q 29 = 13) (h39n1 : q 39 ≠ 1) (h39n2 : q 39 ≠ 7) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then R (q i) == 52 && (q i).val != 1 && (q i).val != 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi
        have hn1 : ((q 39).val != 1) = true := bne_iff_ne.mpr (fun e => h39n1 (Fin.ext e))
        have hn2 : ((q 39).val != 7) = true := bne_iff_ne.mpr (fun e => h39n2 (Fin.ext e))
        simp [hR39, hn1, hn2]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1806356 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -1535 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 221 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 47 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 5349 := by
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
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 9 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 25 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 76 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 807 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (16 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 1276 := by
    convert chainVal_zero_le_dpList xq sx0 1276 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (48 * Sx q 9 ^ 2) ≤ 27 := by
    convert chainVal_zero_le_dpList xq sx1 27 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_35, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (5 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2) ≤ 138 := by
    convert chainVal_zero_le_dpList xq sx2 138 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ 5313 := by
    convert chainVal_zero_le_dpList xq sx3 5313 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (10 * Sx q 7 ^ 2) ≤ 62 := by
    convert chainVal_zero_le_dpList xq sx4 62 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (3 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList xq sx5 (-16) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (16 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 2087 := by
    convert chainVal_zero_le_dpList yq sy0 2087 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (48 * Sy q 9 ^ 2) ≤ 192 := by
    convert chainVal_zero_le_dpList yq sy1 192 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_35, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (48 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2) ≤ 34 := by
    convert chainVal_zero_le_dpList yq sy2 34 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 26 := by
    convert chainVal_zero_le_dpList yq sy4 26 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (3 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 9968 := by
    convert chainVal_zero_le_dpList yq sy5 9968 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -22 := by
    convert chainVal_zero_le_dpList yq sy7 (-22) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (m12 (q 20) + a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m13 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m15 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m14 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m16 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 47 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 9 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 76 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 48 * Sx q 9 ^ 2 + 5 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2 + 10 * Sx q 7 ^ 2 + 3 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 48 * Sy q 9 ^ 2 + 48 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2 + 3 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 5343 5535 5599 5884 5278 0 5928) (f7 6591 0 0 5726 8372 1 6924) (f7 7372 6641 5627 8476 4368 0 0) (f7 6994 5790 14472 5666 6145 6196 8212) (f7 5343 10208 5343 1 6556 5982 6787) (f7 14616 5343 7401 6412 26979 5343 14760) (f7 5343 1 6875 6339 5343 16200 5764)
private def V : Fin 49 → ℤ := f49 (f7 0 (-8) (-1700) (-2200) (-1700) 52 0) (f7 (-8) (-2668) (-3944) (-4303) (-3944) (-2668) 52) (f7 (-1701) (-3944) (-4951) (-5147) (-4951) (-3944) (-1692)) (f7 (-2200) (-4303) (-5147) (-5343) (-5147) (-4301) (-2200)) (f7 (-1700) (-3944) (-4951) (-5147) (-4951) (-3944) (-1691)) (f7 0 (-2668) (-3944) (-4301) (-3944) (-2668) 1) (f7 0 0 (-1676) (-2200) (-1675) 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 6300 6540 6556 6540 6240 0) (f7 6300 6540 6364 6239 6364 6540 6532) (f7 6541 6364 5919 5631 5919 6364 6532) (f7 6556 6239 5631 5343 5631 6237 6556) (f7 6540 6364 5919 5631 5919 6364 6531) (f7 0 6540 6364 6237 6364 6540 6291) (f7 0 0 6516 6556 6515 6292 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 128 72 32 8 0 0) (f7 208 136 80 40 16 8 0) (f7 232 160 104 64 40 32 8) (f7 272 200 144 104 80 56 32) (f7 328 256 200 160 136 96 72) (f7 0 328 272 232 192 152 128) (f7 0 0 360 320 264 224 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 80 8 (-16) 8 24 0) (f7 168 48 (-408) (-48) (-24) 0 24) (f7 144 24 (-48) (-72) (-48) (-320) 0) (f7 (-24) 48 (-1333) (-48) (-1333) (-495) (-24)) (f7 240 120 (-997) (-24) (-997) (-24) 0) (f7 0 240 120 (-574) 24 48 72) (f7 0 0 240 146 144 168 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 48 (-24) (-272) (-24) 0 0) (f7 144 24 (-48) (-72) (-48) (-24) 0) (f7 120 0 (-1917) (-96) (-72) (-56) (-32)) (f7 144 (-1309) (-48) (-72) (-96) (-1299) (-56)) (f7 216 96 24 (-48) (-72) (-56) (-32)) (f7 0 (-432) 96 24 0 (-420) 40) (f7 0 0 216 (-188) 120 136 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 995 1056 972 944 972 0) (f7 906 1056 202 1 804 832 847) (f7 1056 188 (-550) (-914) 720 748 832) (f7 972 11 748 (-1254) (-889) 24 804) (f7 944 189 720 692 (-548) 204 832) (f7 0 671 748 0 748 832 900) (f7 0 0 816 788 816 900 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 7686 7475 7415 7579 7607 0) (f7 7644 7465 6837 7467 6838 7467 7482) (f7 7691 7551 7467 5721 7355 7383 7467) (f7 7607 7467 7383 7355 5722 7355 7439) (f7 7579 7439 7355 5722 7355 7383 7467) (f7 0 7467 6839 6636 6840 7467 7534) (f7 0 0 7450 7422 7450 7534 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-1407) 1 (-511) 1 0 0) (f7 (-63) (-367) (-63) (-28) (-63) (-47) 0) (f7 1 (-63) (-28) 64 (-28) (-63) (-2)) (f7 (-63) 0 64 (-284) 62 (-2) (-511)) (f7 (-127) (-63) 1 (-156) (-28) (-63) (-696)) (f7 0 (-367) (-63) (-2) (-63) (-367) 17) (f7 0 0 (-711) (-511) (-712) (-63) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-514) 127 66 (-81) (-573) 0) (f7 (-514) 47 63 2 63 47 191) (f7 47 63 (-190) (-414) (-190) 63 127) (f7 66 2 (-414) (-638) (-414) 0 (-1)) (f7 2 63 (-190) (-414) 0 63 (-1)) (f7 0 47 63 0 63 127 (-522)) (f7 0 0 (-106) (-1) (-1) (-521) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 60 1348 1276 1204 0 0) (f7 60 1204 1276 1348 1276 1020 0) (f7 733 1276 1263 1119 1263 1276 724) (f7 892 1348 1119 975 1119 1293 892) (f7 733 1276 1263 1420 1348 1276 1339) (f7 0 1020 1276 1348 1276 1204 51) (f7 0 0 708 892 707 52 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-1132) (-1340) (-1276) (-1204) (-1784) 0) (f7 (-1267) (-1204) (-1276) (-1348) (-1276) (-1244) (-1784)) (f7 (-1339) (-1276) (-1348) (-1420) (-1578) (-1276) (-1204)) (f7 (-1276) (-1354) (-1818) (-2058) (-1276) (-1348) (-1276)) (f7 (-1204) (-1276) (-1263) (-1818) (-1578) (-1276) (-1349)) (f7 0 (-1244) (-1276) (-1348) (-1276) (-1204) (-1132)) (f7 0 0 (-1204) (-1276) (-1348) (-1732) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 10686 9927 10686 10053 10686 0) (f7 10686 10686 10686 10686 10686 10686 10686) (f7 9986 10686 10686 10686 10686 10686 10686) (f7 10686 10686 10686 10686 10686 10686 10686) (f7 9986 10686 10686 10686 10686 10686 10686) (f7 0 10686 10686 10686 10686 10686 10686) (f7 0 0 10561 10686 10686 10686 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-10686) (-10686) (-10686) (-10686) (-10686) 0) (f7 (-10686) (-10686) (-10686) (-10686) (-10686) (-10686) (-10686)) (f7 (-10686) (-10686) (-10686) (-10686) (-10686) (-10686) (-10686)) (f7 (-10686) (-10686) (-10686) (-10686) (-10686) (-10686) (-10686)) (f7 (-10686) (-10686) (-10686) (-10686) (-10686) (-10686) (-10686)) (f7 0 (-10686) (-10686) (-10686) (-10686) (-10686) (-10686)) (f7 0 0 (-10686) (-10686) (-10686) (-10686) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-8) 32 71 111 150 0) (f7 (-7) (-47) (-7) 111 150 111 150) (f7 32 (-7) (-976) 119 (-977) 150 19) (f7 119 (-560) 119 158 119 96 56) (f7 81 119 79 (-1314) (-979) 40 16) (f7 0 79 (-389) 0 40 0 (-23)) (f7 0 0 79 40 0 (-80) 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 2418 2378 2339 2299 2339 0) (f7 2402 2378 1312 2378 2339 2299 2337) (f7 2362 2322 434 2 433 1309 2197) (f7 2307 2267 2 2299 0 2299 2259) (f7 2267 1311 2267 0 431 1308 2299) (f7 0 2267 1309 1038 2307 2425 2386) (f7 0 0 2267 2307 2347 2386 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-946) (-73) (-241) (-17) 15 0) (f7 15 (-145) 15 2 15 (-145) (-1005)) (f7 (-368) 15 (-94) (-270) 103 15 (-73)) (f7 (-241) 15 (-270) (-446) (-270) 0 (-73)) (f7 (-369) 15 103 (-270) (-94) 15 (-378)) (f7 0 (-73) 15 0 15 (-73) (-954)) (f7 0 0 (-394) (-241) (-73) (-953) 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-247) 73 88 73 0 0) (f7 161 73 (-55) 0 (-55) 73 161) (f7 73 (-55) (-452) (-724) (-452) (-55) 73) (f7 73 0 (-724) (-996) (-724) (-15) 73) (f7 73 (-15) (-452) (-724) (-452) (-55) 32) (f7 0 73 (-55) (-166) (-15) 73 (-256)) (f7 0 0 17 86 73 0 0)
private def a0 : Fin 7 → ℤ := f7 (-102) (-18) 1 (-43) 0 (-18) 0
private def a1 : Fin 7 → ℤ := f7 20 2 20 1 20 0 20
private def a2 : Fin 7 → ℤ := f7 (-18) (-34) (-50) (-35) (-51) (-35) (-18)
private def a3 : Fin 7 → ℤ := f7 16 0 (-304) (-576) (-816) (-1024) (-1200)
private def b0 : Fin 7 → ℤ := f7 19 15 20 0 19 0 19
private def b1 : Fin 7 → ℤ := f7 (-98) (-159) 5 (-15) 4 (-14) 5
private def b2 : Fin 7 → ℤ := f7 0 (-16) (-32) (-17) (-32) (-16) 0
private def b3 : Fin 7 → ℤ := f7 32 16 (-256) (-496) (-704) (-880) (-1024)
private def a4 : Fin 7 → ℤ := f7 0 0 (-24) (-24) (-24) 0 0
private def a5 : Fin 7 → ℤ := f7 24 24 0 0 (-32) 24 24
private def a6 : Fin 7 → ℤ := f7 0 0 (-72) (-96) (-186) 0 0
private def b4 : Fin 7 → ℤ := f7 6220 6220 6164 6196 6164 6220 6220
private def b5 : Fin 7 → ℤ := f7 0 0 (-24) (-24) (-56) 0 0
private def b6 : Fin 7 → ℤ := f7 72 48 24 0 (-216) 72 48
private def a7 : Fin 7 → ℤ := f7 1039 67 0 (-67) (-3) (-70) (-118)
private def a8 : Fin 7 → ℤ := f7 (-6977) (-7044) (-8016) (-8083) (-7956) (-8086) (-8134)
private def a9 : Fin 7 → ℤ := f7 7484 7372 7273 7151 7145 7111 7095
private def a10 : Fin 7 → ℤ := f7 0 (-34) (-306) (-546) (-754) (-930) (-1074)
private def b7 : Fin 7 → ℤ := f7 608 205 125 45 0 (-80) (-99)
private def b8 : Fin 7 → ℤ := f7 544 464 61 (-19) (-64) (-144) (-163)
private def b9 : Fin 7 → ℤ := f7 (-445) (-432) (-416) (-400) (-415) (-441) (-256)
private def b10 : Fin 7 → ℤ := f7 (-1376) (-1168) (-928) (-656) (-352) (-16) 0
private def a11 : Fin 7 → ℤ := f7 0 48 28 268 604 1036 1564
private def a12 : Fin 7 → ℤ := f7 (-446) (-164) (-164) (-169) (-164) (-164) (-164)
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 (-5) 0 0 0
private def b11 : Fin 7 → ℤ := f7 8989 8466 8029 7693 7736 7592 7544
private def b12 : Fin 7 → ℤ := f7 (-283) 0 0 (-5) 0 0 0
private def b13 : Fin 7 → ℤ := f7 88 88 88 88 88 0 88
private def b14 : Fin 7 → ℤ := f7 (-88) (-88) (-88) (-88) (-207) (-100) (-88)
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-161)
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-83)
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-283)
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 (-8) 0 0 0
private def b18 : Fin 7 → ℤ := f7 (-96) 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 (-5) 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-2) (-19) (-1) 0 1 2 2
private def a24 : Fin 7 → ℤ := f7 5772 5773 5774 5775 5775 5776 5777
private def a25 : Fin 7 → ℤ := f7 0 2 1 2 0 0 0
private def a26 : Fin 7 → ℤ := f7 0 (-16) (-16) (-1) (-2) (-16) 0
private def b23 : Fin 7 → ℤ := f7 (-4) (-3) (-2) (-2) (-1) 0 1
private def b24 : Fin 7 → ℤ := f7 (-3) (-2) (-2) (-1) 0 1 2
private def b25 : Fin 7 → ℤ := f7 (-2) 0 (-1) 0 (-2) (-2) (-2)
private def b26 : Fin 7 → ℤ := f7 2 0 0 0 (-15) 0 2
private def a27 : Fin 7 → ℤ := f7 90 0 (-45) (-90) (-46) (-23) (-95)
private def a28 : Fin 7 → ℤ := f7 0 (-45) (-135) (-180) (-219) (-196) (-158)
private def a29 : Fin 7 → ℤ := f7 278 215 143 80 41 79 120
private def a30 : Fin 7 → ℤ := f7 (-6) 0 (-7) (-1) (-18) (-2) (-8)
private def a31 : Fin 7 → ℤ := f7 (-362) (-12) (-6) 0 6 (-1) 5
private def a32 : Fin 7 → ℤ := f7 (-638) (-867) (-141) (-145) (-139) (-146) (-139)
private def a33 : Fin 7 → ℤ := f7 (-400) 3 (-15) 2 (-5) 2 (-5)
private def a34 : Fin 7 → ℤ := f7 (-6) (-13) (-7) (-14) (-8) (-14) (-8)
private def a35 : Fin 7 → ℤ := f7 13 6 (-746) (-1466) (-2154) (-2810) (-3434)
private def b27 : Fin 7 → ℤ := f7 14 (-25) 39 0 38 102 165
private def b28 : Fin 7 → ℤ := f7 (-88) (-126) (-88) (-102) (-64) 0 64
private def b29 : Fin 7 → ℤ := f7 1738 1699 1738 1699 1737 1826 1890
private def b30 : Fin 7 → ℤ := f7 380 386 379 385 378 384 0
private def b31 : Fin 7 → ℤ := f7 (-5) 1 (-6) 0 (-7) (-1) (-195)
private def b32 : Fin 7 → ℤ := f7 (-2152) (-2159) (-2153) (-2160) (-2154) (-2160) (-2154)
private def b33 : Fin 7 → ℤ := f7 (-11) (-5) (-12) (-6) (-13) (-7) (-14)
private def b34 : Fin 7 → ℤ := f7 2 (-5) 1 (-6) 0 (-40) (-1)
private def b35 : Fin 7 → ℤ := f7 5 11 (-805) (-1589) (-2341) (-3061) (-3749)
private def a36 : Fin 7 → ℤ := f7 0 11 (-11) 0 (-11) 11 0
private def a37 : Fin 7 → ℤ := f7 (-11) 0 (-32) (-11) (-21) 0 (-11)
private def a38 : Fin 7 → ℤ := f7 21 11 (-31) 0 11 11 21
private def b36 : Fin 7 → ℤ := f7 5652 5663 5641 5652 5641 5663 5652
private def b37 : Fin 7 → ℤ := f7 0 11 (-11) 0 (-11) 11 0
private def b38 : Fin 7 → ℤ := f7 0 (-11) (-11) (-21) (-11) (-11) 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m12 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m14 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m13 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m15 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (if i.val == 19 then decide (40 ≤ R s) && R s != 52 else true) && (if i.val == 44 then decide (40 ≤ R s) else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 2 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 6532 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -72 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 7 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 8227 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 9 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 2392 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 1 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -17 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 8 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun s => 12 * s ^ 2), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -164 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun _ => 0), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 10 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 5781 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 8 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 4 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -89 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 12 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 11 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 1 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 21 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 2, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 6 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 6268 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 8 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun s => 12 * s ^ 2), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 7544 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun _ => 0), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 10 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 4 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 8 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 4 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 40 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 12 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 5653 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 314079 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -127413 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : 40 ≤ R (q 19)) (hR44 : 40 ≤ R (q 44)) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h29 : q 29 = 5 ∨ q 29 = 13) (h39 : q 39 = 1 ∨ q 39 = 7) (h19ne : R (q 19) ≠ 52) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases h39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then decide (40 ≤ R (q i)) && R (q i) != 52 else true) = true := by
      by_cases hi : i = 19
      · subst hi
        have hn : (R (q 19) != 52) = true := bne_iff_ne.mpr h19ne
        simp [hR19, hn]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 186666 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 6532 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -72 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 8227 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 9 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 2392 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2) ≤ -17 := by
    convert chainVal_zero_le_dpList xq sx0 (-17) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (6 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_43, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (12 * Sx q 21 ^ 2) ≤ -164 := by
    convert chainVal_zero_le_dpList xq sx3 (-164) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (10 * Sx q 11 ^ 2) ≤ 5781 := by
    convert chainVal_zero_le_dpList xq sx5 5781 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2) ≤ -89 := by
    convert chainVal_zero_le_dpList xq sx6 (-89) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList xq sx7 11 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2) ≤ 21 := by
    convert chainVal_zero_le_dpList yq sy0 21 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (6 * Sy q 9 ^ 2) ≤ 6268 := by
    convert chainVal_zero_le_dpList yq sy1 6268 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_43, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (12 * Sy q 21 ^ 2) ≤ 7544 := by
    convert chainVal_zero_le_dpList yq sy3 7544 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (10 * Sy q 11 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy5 4 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2) ≤ 40 := by
    convert chainVal_zero_le_dpList yq sy6 40 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ 5653 := by
    convert chainVal_zero_le_dpList yq sy7 5653 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m12 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m14 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m13 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m15 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 9 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 16 ^ 2 + 4 * Sx q 8 ^ 2 + 6 * Sx q 9 ^ 2 + 8 * Sx q 20 ^ 2 + 4 * Sx q 10 ^ 2 + 12 * Sx q 21 ^ 2 + 10 * Sx q 11 ^ 2 + 8 * Sx q 15 ^ 2 + 4 * Sx q 5 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 16 ^ 2 + 4 * Sy q 8 ^ 2 + 6 * Sy q 9 ^ 2 + 8 * Sy q 20 ^ 2 + 4 * Sy q 10 ^ 2 + 12 * Sy q 21 ^ 2 + 10 * Sy q 11 ^ 2 + 8 * Sy q 15 ^ 2 + 4 * Sy q 5 ^ 2 + 12 * Sy q 13 ^ 2) + 40 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-8185) (-7417) (-7161) (-6020) (-6992) 0 (-6521)) (f7 1 0 1 (-4345) 33488 0 1) (f7 289 28 (-7068) 33904 (-7053) 1 0) (f7 (-1404) (-6641) 57888 (-7070) (-4859) 0 2557) (f7 (-8185) 8936 (-8185) 1 (-3114) (-5636) 1) (f7 58464 (-8185) (-4859) (-3828) 9630 (-8185) 59040) (f7 (-8185) 1 1 (-3859) (-8185) 64800 (-6547))
private def V : Fin 49 → ℤ := f49 (f7 0 29785 22632 20683 22660 30142 0) (f7 29770 18761 13780 12362 13780 18811 30142) (f7 22640 13780 9753 8969 9753 13780 22719) (f7 20657 12345 8969 8185 8969 12403 20707) (f7 22657 13804 9753 8969 9753 13804 22766) (f7 0 18785 13804 12386 13804 18835 29896) (f7 0 0 22757 20707 22831 29913 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-4617) (-3272) (-3259) (-3300) (-4974) 0) (f7 (-4602) (-3273) (-4100) (-4618) (-4100) (-3323) (-3355)) (f7 (-3280) (-4100) (-5881) (-7033) (-5881) (-4100) (-3359)) (f7 (-3233) (-4601) (-7033) (-8185) (-7033) (-4659) (-3283)) (f7 (-3297) (-4124) (-5881) (-7033) (-5881) (-4124) (-3406)) (f7 0 (-3297) (-4124) (-4642) (-4124) (-3347) (-4728)) (f7 0 0 (-3397) (-3283) (-3471) (-4745) 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 512 288 128 32 0 0) (f7 832 544 320 160 64 32 (-23)) (f7 928 640 416 256 160 105 9) (f7 1088 800 576 416 320 201 105) (f7 1312 1024 800 640 521 361 265) (f7 0 1312 1088 928 745 585 489) (f7 0 0 1440 1257 1033 873 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 478 192 97 192 288 0) (f7 927 452 166 71 (-1160) 192 (-93)) (f7 200 (-1582) (-3939) (-24) (-3936) 0 121) (f7 76 452 (-5262) (-6521) 0 (-2309) 26) (f7 1213 (-1563) 452 (-5156) (-3893) 26 121) (f7 0 1213 761 (-2167) (-1538) (-186) (-607)) (f7 0 0 1237 932 856 787 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 354 69 (-26) 69 0 0) (f7 735 259 (-3618) (-4243) (-97) 95 24) (f7 830 (-3694) 69 (-8365) (-7077) (-97) (-71)) (f7 1044 (-4296) (-8359) (-9619) (-8330) (-4352) (-97)) (f7 1330 (-3675) 188 (-97) (-7034) (-97) (-2)) (f7 0 (-1167) 474 (-4251) 93 188 283) (f7 0 0 379 664 569 664 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 325 1548 1216 1106 995 0) (f7 160 (-227) (-2445) (-3227) (-2371) 442 553) (f7 1106 (-2241) (-5412) (-6828) 221 (-2394) 221) (f7 774 (-2928) (-111) (-8166) (-6677) 0 111) (f7 663 (-2218) (-221) (-6781) (-5292) 111 221) (f7 0 221 (-111) (-2779) (-111) 179 511) (f7 0 0 179 69 179 290 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 4023 3978 4134 4024 4134 0) (f7 3637 4245 3913 (-88) 768 3581 3692) (f7 4245 3692 (-2273) (-3689) 3139 745 3360) (f7 3913 3360 3029 2918 3029 0 3250) (f7 3802 3250 2918 2807 (-2153) 3250 3360) (f7 0 3360 3029 360 3029 3318 3650) (f7 0 0 3318 3208 3318 3208 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 (-232) 24 (-1951) 24 (-36) 0) (f7 (-5853) (-488) (-232) 24 (-232) (-292) (-36)) (f7 (-488) (-232) 24 280 24 (-232) 24) (f7 (-256) 0 (-605) (-1117) 245 (-11) (-256)) (f7 (-512) (-256) 0 0 (-93) (-256) (-512)) (f7 0 (-512) (-256) 0 (-256) (-512) (-256)) (f7 0 0 (-512) (-256) 0 (-256) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-2309) 0 256 512 (-2665) 0) (f7 (-2293) 512 256 0 256 265 768) (f7 512 256 11 (-1653) (-757) 256 (-282)) (f7 232 11 (-1653) (-2549) (-1653) (-47) 256) (f7 (-24) 232 (-24) (-280) (-757) 232 488) (f7 0 292 232 (-30) 232 488 (-2419)) (f7 0 0 (-320) 49 (-24) 232 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 73 288 (-1390) (-215) (-5408) 0) (f7 73 (-827) 73 288 73 (-215) 73) (f7 (-1986) 73 20 (-556) 20 73 (-2065)) (f7 0 148 (-556) (-1132) (-556) 237 (-1414)) (f7 (-2003) 49 20 625 20 49 (-2112)) (f7 0 (-851) 49 264 49 (-902) (-5162)) (f7 0 0 (-2103) (-1414) (-2177) (-5179) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-2254) (-333) (-128) 87 (-2610) 0) (f7 375 87 (-201) (-489) (-201) 0 (-2610)) (f7 87 (-201) (-489) (-2366) (-1406) (-201) (-419)) (f7 (-101) (-389) (-2366) (-3326) (-2366) (-300) (-152)) (f7 63 (-225) (-172) (-2366) (-1406) (-225) (-466)) (f7 0 63 (-225) (-440) (-225) 63 (-2364)) (f7 0 0 63 (-152) (-531) (-225) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-4716) 0 (-3815) 0 0) (f7 0 0 0 0 0 0 0) (f7 (-3222) 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 (-3192) 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-856) 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-717) 16 148 132 265 0) (f7 (-116) 16 148 (-2434) 148 (-379) 265) (f7 16 (-116) (-4129) (-5444) 132 (-1751) 132) (f7 148 (-2409) 148 16 (-5461) 132 0) (f7 262 148 16 (-5444) (-132) 0 (-132)) (f7 0 16 148 16 0 (-132) (-265)) (f7 0 0 16 (-158) (-132) (-265) 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 397 265 248 116 248 0) (f7 397 265 132 116 (-16) (-1191) 3) (f7 265 132 265 248 116 (-3715) (-130)) (f7 132 0 132 (-10653) (-8961) 116 (-16)) (f7 0 132 (-7245) (-8944) (-7253) 248 116) (f7 0 0 (-16) 116 (-16) 116 248) (f7 0 0 0 (-16) 116 248 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-3800) (-1111) (-650) (-1139) (-4156) 0) (f7 (-3784) (-215) 352 231 301 (-51) (-4156)) (f7 (-1118) 352 (-135) (-839) 190 301 77) (f7 (-623) 249 (-839) (-1543) (-839) 190 (-674)) (f7 (-24) 328 352 0 (-135) 277 (-1244)) (f7 0 (-24) 277 208 277 (-290) (-3910)) (f7 0 0 (-1235) (-674) (-1309) (-3927) 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 427 (-53) 24 75 376 0) (f7 427 75 (-561) (-1015) (-277) 24 376) (f7 75 (-277) 0 0 (-352) (-328) 24) (f7 51 (-190) 162 0 0 (-249) 0) (f7 (-77) (-301) (-2150) 0 0 (-352) (-186)) (f7 0 51 (-585) (-231) (-352) 0 0) (f7 0 0 51 0 0 (-1718) 0)
private def a0 : Fin 7 → ℤ := f7 187 163 198 0 151 (-309) 163
private def a1 : Fin 7 → ℤ := f7 (-64) 472 507 309 460 0 471
private def a2 : Fin 7 → ℤ := f7 (-1362) (-1426) (-1490) (-1473) (-1537) (-1473) (-1386)
private def a3 : Fin 7 → ℤ := f7 576 512 (-704) (-1792) (-2752) (-3584) (-4288)
private def b0 : Fin 7 → ℤ := f7 39 (-165) 74 (-46) 0 (-12) 35
private def b1 : Fin 7 → ℤ := f7 (-3719) (-3585) (-3346) (-3466) (-3420) (-3432) (-3386)
private def b2 : Fin 7 → ℤ := f7 (-1760) (-1824) (-1865) (-1898) (-1939) (-1875) (-1811)
private def b3 : Fin 7 → ℤ := f7 1865 1824 608 (-480) (-1440) (-2272) (-2976)
private def a4 : Fin 7 → ℤ := f7 120 120 0 0 0 96 96
private def a5 : Fin 7 → ℤ := f7 (-4699) (-4699) (-4819) (-4819) (-5020) (-4723) (-4723)
private def a6 : Fin 7 → ℤ := f7 4723 4819 4531 4435 4531 4699 4795
private def b4 : Fin 7 → ℤ := f7 (-4673) (-4673) (-4992) (-4819) (-5020) (-4723) (-4723)
private def b5 : Fin 7 → ℤ := f7 147 147 0 0 (-201) 96 96
private def b6 : Fin 7 → ℤ := f7 51 0 (-288) (-384) (-833) 0 (-51)
private def a7 : Fin 7 → ℤ := f7 3444 279 0 (-279) (-35) (-314) (-506)
private def a8 : Fin 7 → ℤ := f7 3625 3347 182 (-97) 366 (-132) (-324)
private def a9 : Fin 7 → ℤ := f7 (-2535) (-3056) (-2713) (-2827) (-2942) (-3056) (-3120)
private def a10 : Fin 7 → ℤ := f7 0 (-114) (-1330) (-2418) (-3378) (-4210) (-4914)
private def b7 : Fin 7 → ℤ := f7 8383 6778 6458 5878 5558 5238 5169
private def b8 : Fin 7 → ℤ := f7 (-6070) (-6390) (-7994) (-8314) (-8895) (-9215) (-9283)
private def b9 : Fin 7 → ℤ := f7 (-183) (-123) (-64) 0 59 123 (-146)
private def b10 : Fin 7 → ℤ := f7 (-4416) (-3584) (-2624) (-1536) (-320) 1024 1083
private def a11 : Fin 7 → ℤ := f7 0 192 579 1539 2883 4611 6723
private def a12 : Fin 7 → ℤ := f7 0 (-7) 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 5303 3191 1463 119 (-841) (-1417) (-1609)
private def b12 : Fin 7 → ℤ := f7 0 0 0 (-34) 0 0 (-1082)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 (-98) (-562) (-123) 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 433 0 419 398 376 355 (-426)
private def a18 : Fin 7 → ℤ := f7 (-42) (-63) (-85) (-559) (-128) (-80) (-477)
private def a19 : Fin 7 → ℤ := f7 30 27 24 3 0 (-3) (-24)
private def a20 : Fin 7 → ℤ := f7 (-44) (-48) (-68) (-72) (-92) (-96) (-116)
private def a21 : Fin 7 → ℤ := f7 54 34 30 27 24 (-132) 0
private def a22 : Fin 7 → ℤ := f7 (-17) 44 48 27 24 21 (-1021)
private def b17 : Fin 7 → ℤ := f7 (-1979) (-1978) (-1977) (-2061) (-1981) (-1980) (-1979)
private def b18 : Fin 7 → ℤ := f7 (-341) 2 3 (-1) (-1) 0 1
private def b19 : Fin 7 → ℤ := f7 (-6) (-3) 1 (-3) 1 (-3) (-3)
private def b20 : Fin 7 → ℤ := f7 1886 1889 1886 1889 1893 1896 1899
private def b21 : Fin 7 → ℤ := f7 (-1902) (-1906) (-1902) (-1906) (-1902) (-1899) (-1896)
private def b22 : Fin 7 → ℤ := f7 (-10) 0 3 (-34) 3 0 3
private def a23 : Fin 7 → ℤ := f7 0 (-19) 0 (-19) 0 (-19) 0
private def a24 : Fin 7 → ℤ := f7 19 0 19 0 19 0 19
private def a25 : Fin 7 → ℤ := f7 (-14) 32 79 32 55 9 (-38)
private def a26 : Fin 7 → ℤ := f7 0 (-47) (-118) (-71) (-118) (-71) (-24)
private def b23 : Fin 7 → ℤ := f7 29 0 36 7 44 15 51
private def b24 : Fin 7 → ℤ := f7 2490 2461 2497 2468 2504 2476 2512
private def b25 : Fin 7 → ℤ := f7 (-2399) (-2335) (-2344) (-2353) (-2347) (-2394) (-2450)
private def b26 : Fin 7 → ℤ := f7 (-47) (-111) (-150) (-144) (-185) (-162) (-98)
private def a27 : Fin 7 → ℤ := f7 576 303 157 12 140 145 0
private def a28 : Fin 7 → ℤ := f7 0 (-145) (-419) (-564) (-710) (-705) (-576)
private def a29 : Fin 7 → ℤ := f7 1728 1455 1309 1036 890 1024 1152
private def a30 : Fin 7 → ℤ := f7 36 41 24 29 (-12) 17 0
private def a31 : Fin 7 → ℤ := f7 138 121 126 0 114 97 102
private def a32 : Fin 7 → ℤ := f7 (-1384) (-1402) (-1396) (-1414) (-1408) (-1426) (-1420)
private def a33 : Fin 7 → ℤ := f7 114 119 102 107 66 96 (-1426)
private def a34 : Fin 7 → ℤ := f7 17 0 5 (-12) (-7) (-24) (-19)
private def a35 : Fin 7 → ℤ := f7 0 (-17) (-3153) (-6161) (-9041) (-11793) (-14417)
private def b27 : Fin 7 → ℤ := f7 (-526) (-600) (-486) (-629) (-515) (-292) 0
private def b28 : Fin 7 → ℤ := f7 571 428 541 468 582 874 1097
private def b29 : Fin 7 → ℤ := f7 (-526) (-669) (-555) (-698) (-585) (-292) 0
private def b30 : Fin 7 → ℤ := f7 73 58 44 29 15 0 (-1039)
private def b31 : Fin 7 → ℤ := f7 354 339 325 310 127 0 266
private def b32 : Fin 7 → ℤ := f7 (-4) (-19) (-34) (-48) (-63) (-77) (-92)
private def b33 : Fin 7 → ℤ := f7 73 58 44 29 15 0 (-15)
private def b34 : Fin 7 → ℤ := f7 (-451) (-466) (-480) (-495) (-510) (-524) (-539)
private def b35 : Fin 7 → ℤ := f7 277 262 (-3002) (-6138) (-9146) (-12026) (-14778)
private def a36 : Fin 7 → ℤ := f7 34 56 (-22) 0 (-22) 32 10
private def a37 : Fin 7 → ℤ := f7 (-22) 0 (-79) (-56) (-79) (-24) (-46)
private def a38 : Fin 7 → ℤ := f7 79 56 22 0 22 32 55
private def b36 : Fin 7 → ℤ := f7 (-6939) (-6905) (-7010) (-6978) (-7010) (-6958) (-8467)
private def b37 : Fin 7 → ℤ := f7 19 51 (-55) (-22) (-53) 0 (-32)
private def b38 : Fin 7 → ℤ := f7 20 (-12) (-53) (-85) (-51) (-63) (-30)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m12 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m14 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m13 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m15 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (if i.val == 19 then decide (40 ≤ R s) && R s != 52 else true) && (if i.val == 44 then decide (40 ≤ R s) else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -3355 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 23 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 54 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 27 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3362 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -152 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 33 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 133 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 4 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -296 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-2), fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 24 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 96 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 32 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun s => 48 * s ^ 2), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 5 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 391 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 6 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 40 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -15 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 32 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 16 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 48 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 33 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 4 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -3390 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 24 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -4672 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 32 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun s => 48 * s ^ 2), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1609 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -1967 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 6 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 40 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 58 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 32 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 16 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 3 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 48 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -6989 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 171343 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 762161 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : 40 ≤ R (q 19)) (hR44 : 40 ≤ R (q 44)) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h29 : q 29 = 5 ∨ q 29 = 13) (h39 : q 39 = 1 ∨ q 39 = 7) (h19ne : R (q 19) ≠ 52) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases h39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then decide (40 ≤ R (q i)) && R (q i) != 52 else true) = true := by
      by_cases hi : i = 19
      · subst hi
        have hn : (R (q 19) != 52) = true := bne_iff_ne.mpr h19ne
        simp [hR19, hn]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 933504 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -3355 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 23 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 54 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 27 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 3362 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -152 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 33 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 133 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (4 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ -296 := by
    convert chainVal_zero_le_dpList xq sx0 (-296) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (24 * Sx q 9 ^ 2) ≤ 96 := by
    convert chainVal_zero_le_dpList xq sx1 96 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_35, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (32 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (48 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (5 * Sx q 7 ^ 2) ≤ 391 := by
    convert chainVal_zero_le_dpList xq sx4 391 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (6 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ -15 := by
    convert chainVal_zero_le_dpList xq sx5 (-15) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 33 := by
    convert chainVal_zero_le_dpList xq sx7 33 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (4 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ -3390 := by
    convert chainVal_zero_le_dpList yq sy0 (-3390) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (24 * Sy q 9 ^ 2) ≤ -4672 := by
    convert chainVal_zero_le_dpList yq sy1 (-4672) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_35, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (32 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (48 * Sy q 21 ^ 2) ≤ -1609 := by
    convert chainVal_zero_le_dpList yq sy3 (-1609) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ -1967 := by
    convert chainVal_zero_le_dpList yq sy4 (-1967) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (6 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ 58 := by
    convert chainVal_zero_le_dpList yq sy5 58 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy6 3 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -6989 := by
    convert chainVal_zero_le_dpList yq sy7 (-6989) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m12 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m14 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m13 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m15 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 23 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 27 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 33 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 24 * Sx q 9 ^ 2 + 32 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 48 * Sx q 21 ^ 2 + 5 * Sx q 7 ^ 2 + 6 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 4 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 24 * Sy q 9 ^ 2 + 32 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 48 * Sy q 21 ^ 2 + 6 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 160 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-15657) (-14121) (-13609) (-11369) 1 0 1) (f7 0 1 (-15030) (-14930) 66976 (-13194) (-4160)) (f7 0 (-12353) (-14121) 67808 (-12521) 1 0) (f7 1 (-12464) 115776 (-13082) 0 0 1) (f7 (-15657) 22285 (-15657) 1 (-6091) (-9897) 1) (f7 116928 (-15657) (-10217) 1 16232 (-15657) 118080) (f7 (-15657) 1 10598 (-7337) (-15657) 129600 (-12216))
private def V : Fin 49 → ℤ := f49 (f7 0 58877 44766 40713 44777 59445 0) (f7 58670 37060 26889 24038 26889 37086 59475) (f7 44819 26889 18793 17225 18793 26889 44845) (f7 40785 23977 17225 15657 17225 24053 40811) (f7 44969 26889 18793 17225 18793 26889 44917) (f7 0 37041 26916 23992 26889 37041 59054) (f7 0 0 45097 40841 45097 58862 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-8541) (-6046) (-5865) (-6057) (-9109) 0) (f7 (-8334) (-6084) (-7529) (-8550) (-7529) (-6110) (-6174)) (f7 (-6099) (-7529) (-11049) (-13353) (-11049) (-7529) (-6125)) (f7 (-5937) (-8489) (-13353) (-15657) (-13353) (-8565) (-5963)) (f7 (-6249) (-7529) (-11049) (-13353) (-11049) (-7529) (-6197)) (f7 0 (-6065) (-7556) (-8504) (-7529) (-6065) (-8718)) (f7 0 0 (-6377) (-5993) (-6377) (-8526) 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 1024 576 256 64 0 0) (f7 1664 1088 640 320 128 64 (-53)) (f7 1856 1280 832 512 320 203 11) (f7 2176 1600 1152 832 640 395 203) (f7 2624 2048 1600 1280 1035 715 523) (f7 0 2624 2176 1856 1483 1163 971) (f7 0 0 2880 2507 2059 1739 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 614 44 (-146) 15 (-175) 0) (f7 1374 424 (-146) (-335) (-2556) 15 205) (f7 63 234 (-7973) (-10670) (-7991) (-525) 0) (f7 1374 424 (-10629) (-335) (-525) (-4707) (-190)) (f7 (-16) (-3221) (-7901) (-146) (-7919) (-190) 0) (f7 0 1944 994 (-3586) (-2236) 380 570) (f7 0 0 (-91) (-100) 1184 1330 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 614 44 (-146) 44 190 0) (f7 878 (-2637) (-7147) (-350) (-161) 380 190) (f7 (-321) 219 (-14100) (-540) (-14089) (-7372) 0) (f7 (-1279) 409 (-17524) (-350) (-161) (-350) (-1342)) (f7 1929 (-7453) 409 (-17886) (-14026) (-161) 0) (f7 0 (-2505) 1359 (-9554) 599 (-2361) 570) (f7 0 0 2309 (-1251) 1549 1359 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 17088 15968 15296 15072 13332 0) (f7 15309 12663 8753 14176 13952 14176 13287) (f7 15968 14848 2840 (-72) 2840 13504 13909) (f7 15296 14176 (-72) 13280 13056 13280 13685) (f7 15072 8896 13280 0 2912 13504 13909) (f7 0 12753 13504 7241 8824 14176 14400) (f7 0 0 13728 13504 13728 14400 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 1112 2912 715 2016 632 0) (f7 4032 2912 (-4036) (-5664) (-4036) 1120 1792) (f7 2912 1792 (-9948) (-12860) (-9948) (-3875) 1120) (f7 2240 (-5310) 448 224 (-12638) 224 896) (f7 2016 (-3893) 224 0 (-9877) (-3804) 1120) (f7 0 1120 448 (-5547) 448 1120 1344) (f7 0 0 939 715 939 1344 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 192 (-320) 0 (-320) 192 0) (f7 (-10852) (-320) 192 655 192 (-2229) 192) (f7 (-4777) 192 512 (-512) 512 192 (-320)) (f7 0 512 (-512) 512 0 437 (-3362)) (f7 (-4928) 192 512 0 512 192 (-4875)) (f7 0 (-320) 192 497 192 (-2184) (-11236)) (f7 0 0 (-5056) (-3392) (-320) (-832) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 832 320 (-576) (-1280) 832 0) (f7 (-5092) (-282) (-192) (-700) (-192) 320 832) (f7 (-1321) (-192) (-2176) 0 (-2176) (-192) (-1348)) (f7 (-648) (-640) (-3968) 512 0 (-512) 0) (f7 320 (-192) (-2176) (-3968) (-2176) (-192) (-1419)) (f7 0 (-264) (-218) (-655) (-192) 320 (-5476)) (f7 0 0 320 (-143) 320 (-5284) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-768) (-1344) (-768) (-192) (-742) 0) (f7 (-1920) (-2778) (-768) (-192) (-742) (-2805) (-11594)) (f7 (-5097) (-768) (-192) (-1984) (-192) (-768) (-248)) (f7 (-798) (-222) (-1984) 576 (-1984) (-651) (-3810)) (f7 (-5248) (-768) (-192) (-768) (-192) (-768) (-5195)) (f7 0 (-2760) (-794) (-320) (-768) (-2760) (-11172)) (f7 0 0 (-5376) (-896) (-5376) (-10980) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 1920 1344 896 1370 0 0) (f7 1920 1344 768 320 768 1035 1920) (f7 1344 768 0 (-3520) 192 768 1344) (f7 824 192 0 1344 (-3520) 117 798) (f7 128 768 (-1600) (-3520) (-1600) 768 181) (f7 0 1318 742 177 768 1344 1920) (f7 0 0 0 768 1344 768 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-3720) 0 (-3731) (-4634) 0) (f7 0 0 0 0 0 0 (-5120)) (f7 (-4274) 0 0 0 0 0 (-4354)) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 9600 6144 3456 1536 384 0) (f7 14208 9984 6528 3840 1920 768 384) (f7 15360 11136 7680 4992 3072 1920 1536) (f7 17280 13056 9600 6912 4992 3840 3456) (f7 19968 15744 12288 9600 7680 6528 6144) (f7 0 19200 15744 13056 11136 9984 9600) (f7 0 0 19968 17280 15360 14208 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 11981 13320 14266 13950 11464 0) (f7 12413 13320 10097 8702 13635 13320 13635) (f7 13467 10051 13950 14266 13950 13635 13330) (f7 13782 13950 13635 0 13645 13330 13645) (f7 13950 13635 13950 13645 5324 10044 13200) (f7 0 13950 9957 13340 9990 13200 12885) (f7 0 0 13950 13635 13340 12293 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 926 611 315 0 315 0) (f7 1066 751 926 (-8697) (-7295) 0 315) (f7 620 (-7119) 620 (-16777) (-14091) 315 0) (f7 (-972) 620 305 0 315 0 (-997)) (f7 620 315 0 (-16832) (-14146) (-7216) 483) (f7 0 630 315 0 315 630 798) (f7 0 0 0 (-315) 0 945 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-952) (-248) (-373) (-248) 456 0) (f7 (-7517) (-248) 456 331 456 (-813) (-8322)) (f7 (-248) 456 (-376) (-1784) (-376) 456 (-248)) (f7 (-1536) 392 (-1784) (-3192) 1864 316 (-248)) (f7 68 501 0 (-1784) 1178 474 (-2692)) (f7 0 (-203) 501 376 474 (-768) (-7901)) (f7 0 0 0 (-328) (-2872) (-7709) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 934 230 328 0 0 0) (f7 934 230 (-832) (-1724) (-832) 203 636) (f7 230 (-474) (-3968) (-6144) 0 (-832) (-68)) (f7 248 (-1664) (-6144) (-8320) 312 (-1739) 312) (f7 248 (-456) (-3968) (-6144) (-3968) (-832) 248) (f7 0 248 (-858) (-331) (-456) 248 0) (f7 0 0 248 373 248 952 0)
private def a0 : Fin 7 → ℤ := f7 56 (-88) 0 (-160) (-72) (-160) (-72)
private def a1 : Fin 7 → ℤ := f7 216 72 160 (-222) 88 0 88
private def a2 : Fin 7 → ℤ := f7 (-5865) (-5993) (-6121) (-6065) (-6193) (-6065) (-5993)
private def a3 : Fin 7 → ℤ := f7 6121 5993 3561 1385 (-535) (-2199) (-3607)
private def b0 : Fin 7 → ℤ := f7 (-1216) (-160) 0 (-160) 0 (-160) 0
private def b1 : Fin 7 → ℤ := f7 (-674) 115 275 115 275 26 275
private def b2 : Fin 7 → ℤ := f7 128 0 (-128) 0 (-128) 0 102
private def b3 : Fin 7 → ℤ := f7 128 0 (-2432) (-4608) (-6528) (-8192) (-9600)
private def a4 : Fin 7 → ℤ := f7 (-9148) (-9129) (-9321) (-9303) (-9276) (-9084) (-9276)
private def a5 : Fin 7 → ℤ := f7 0 19 (-173) (-154) (-128) 64 (-128)
private def a6 : Fin 7 → ℤ := f7 (-90) (-237) (-45) (-237) (-218) (-192) 0
private def b4 : Fin 7 → ℤ := f7 486 486 403 403 0 459 459
private def b5 : Fin 7 → ℤ := f7 (-8663) (-8663) (-8745) (-8745) (-9148) (-8689) (-8689)
private def b6 : Fin 7 → ℤ := f7 56 (-26) (-26) (-26) 11 30 (-53)
private def a7 : Fin 7 → ℤ := f7 7243 4744 2756 1280 (-1692) 0 60
private def a8 : Fin 7 → ℤ := f7 196 256 (-2244) (-4232) (-5707) (-6603) (-6987)
private def a9 : Fin 7 → ℤ := f7 15 (-102) 392 196 0 (-128) (-256)
private def a10 : Fin 7 → ℤ := f7 0 (-128) (-2560) (-4736) (-6656) (-8320) (-9728)
private def b7 : Fin 7 → ℤ := f7 7420 3467 5476 5367 7631 7522 7413
private def b8 : Fin 7 → ℤ := f7 (-7048) (-7157) (-7266) (-9101) (-6588) (-6946) (-7055)
private def b9 : Fin 7 → ℤ := f7 (-644) (-572) (-373) (-218) (-346) (-497) (-478)
private def b10 : Fin 7 → ℤ := f7 (-10752) (-9088) (-7168) (-4992) (-2560) 128 279
private def a11 : Fin 7 → ℤ := f7 (-11172) (-11172) (-11765) (-11765) (-11765) (-11765) (-11765)
private def a12 : Fin 7 → ℤ := f7 0 (-87) (-30) 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 770 0 770 770 770 770 770
private def a14 : Fin 7 → ℤ := f7 (-770) (-770) (-770) (-770) (-770) (-770) (-770)
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 (-83) (-68) (-56) (-41) (-26) (-11) 0
private def b12 : Fin 7 → ℤ := f7 (-15) 0 15 26 41 0 72
private def b13 : Fin 7 → ℤ := f7 (-30) (-15) 0 11 26 41 56
private def b14 : Fin 7 → ℤ := f7 6487 6502 6124 6528 6130 6395 6573
private def b15 : Fin 7 → ℤ := f7 (-72) (-56) (-41) (-26) (-15) 0 15
private def b16 : Fin 7 → ℤ := f7 (-87) (-41) (-26) (-15) 0 15 (-151)
private def a17 : Fin 7 → ℤ := f7 1141 1089 1083 1051 1011 0 945
private def a18 : Fin 7 → ℤ := f7 52 0 (-23) (-55) (-86) (-113) (-145)
private def a19 : Fin 7 → ℤ := f7 267 226 184 154 154 113 72
private def a20 : Fin 7 → ℤ := f7 41 0 (-41) (-83) (-124) (-166) (-166)
private def a21 : Fin 7 → ℤ := f7 72 30 (-11) (-53) (-94) (-124) (-124)
private def a22 : Fin 7 → ℤ := f7 (-211) (-87) (-72) (-72) (-72) (-113) (-237)
private def b17 : Fin 7 → ℤ := f7 17 6 0 (-2) (-8) (-23) (-33)
private def b18 : Fin 7 → ℤ := f7 48 37 23 12 6 0 (-2)
private def b19 : Fin 7 → ℤ := f7 (-12484) (-12484) (-12484) (-12484) (-12484) (-12484) (-12484)
private def b20 : Fin 7 → ℤ := f7 11859 11884 11859 11884 11884 12465 12465
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-15581) (-15761) (-15712) (-15702) (-15653) (-15647) (-15826)
private def a24 : Fin 7 → ℤ := f7 5513 5532 5353 5359 5408 5418 5466
private def a25 : Fin 7 → ℤ := f7 2552 2564 2575 2564 2575 2609 0
private def a26 : Fin 7 → ℤ := f7 34 (-151) (-139) (-105) (-117) (-105) (-94)
private def b23 : Fin 7 → ℤ := f7 6 51 55 44 48 0 97
private def b24 : Fin 7 → ℤ := f7 44 (-3) 0 (-777) (-7) 39 42
private def b25 : Fin 7 → ℤ := f7 (-2786) (-218) (-251) (-279) (-282) (-294) (-2812)
private def b26 : Fin 7 → ℤ := f7 260 158 196 192 0 132 233
private def a27 : Fin 7 → ℤ := f7 1152 395 151 (-94) 0 (-245) 23
private def a28 : Fin 7 → ℤ := f7 94 (-151) (-907) (-1152) (-1058) (-1303) (-1035)
private def a29 : Fin 7 → ℤ := f7 1129 200 128 (-117) 151 (-94) 0
private def a30 : Fin 7 → ℤ := f7 (-16196) (-13120) (-13109) (-13097) (-13086) (-13075) (-13064)
private def a31 : Fin 7 → ℤ := f7 13109 13120 13131 13143 13154 13165 13176
private def a32 : Fin 7 → ℤ := f7 (-3121) (-45) (-34) (-23) (-11) 0 11
private def a33 : Fin 7 → ℤ := f7 (-3189) (-113) (-102) (-90) (-79) (-68) (-56)
private def a34 : Fin 7 → ℤ := f7 (-4145) (-4134) (-4122) (-4111) (-4111) (-4088) (-4077)
private def a35 : Fin 7 → ℤ := f7 4145 4156 (-2116) (-8132) (-13892) (-19396) (-24644)
private def b27 : Fin 7 → ℤ := f7 151 (-700) 38 (-256) 0 245 489
private def b28 : Fin 7 → ℤ := f7 (-591) (-873) (-704) (-986) (-742) 0 245
private def b29 : Fin 7 → ℤ := f7 (-836) (-1118) (-949) (-1231) (-986) (-1766) 0
private def b30 : Fin 7 → ℤ := f7 (-3208) 0 (-26) (-38) (-169) (-75) (-102)
private def b31 : Fin 7 → ℤ := f7 (-2449) (-2475) (-2486) (-2513) (-2524) (-2550) (-2562)
private def b32 : Fin 7 → ℤ := f7 2114 2174 2155 2136 0 2185 2174
private def b33 : Fin 7 → ℤ := f7 (-3132) 75 (-26) 38 (-26) 0 (-26)
private def b34 : Fin 7 → ℤ := f7 26 0 (-11) (-38) (-49) (-75) (-87)
private def b35 : Fin 7 → ℤ := f7 237 211 (-6317) (-12589) (-18605) (-24365) (-29869)
private def a36 : Fin 7 → ℤ := f7 (-88) 9 (-97) 0 (-159) 54 (-105)
private def a37 : Fin 7 → ℤ := f7 (-9375) (-9279) (-9384) (-9288) (-9447) (-9234) (-9393)
private def a38 : Fin 7 → ℤ := f7 402 242 339 233 (-128) 287 384
private def b36 : Fin 7 → ℤ := f7 33 97 0 28 0 64 (-26)
private def b37 : Fin 7 → ℤ := f7 65 123 26 54 33 97 0
private def b38 : Fin 7 → ℤ := f7 (-7322) (-7350) (-7322) (-7419) (-7355) (-7376) (-7349)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => m12 s + a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m13 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m15 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m14 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m16 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (if i.val == 19 then decide (40 ≤ R s) else true) && (if i.val == 44 then decide (40 ≤ R s) && R s != 52 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -6174 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 47 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -310 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 56 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 14400 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 96 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 78 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 13963 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 8 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -16 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 48 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -9302 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 64 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun _ => 0), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -11172 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 10 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1165 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 1 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -7634 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 64 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 2 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -8991 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 8 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 243 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 2, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 48 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -8229 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 64 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun _ => 0), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun s => 3 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 6540 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 46 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 1 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 78 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 64 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -958 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -7225 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 357982 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1495976 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : 40 ≤ R (q 19)) (hR44 : 40 ≤ R (q 44)) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h29 : q 29 = 5 ∨ q 29 = 13) (h39 : q 39 = 1 ∨ q 39 = 7) (h44ne : R (q 44) ≠ 52) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases h39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then decide (40 ≤ R (q i)) && R (q i) != 52 else true) = true := by
      by_cases hi : i = 44
      · subst hi
        have hn : (R (q 44) != 52) = true := bne_iff_ne.mpr h44ne
        simp [hR44, hn]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1853958 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -6174 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -310 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 56 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 14400 := by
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
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 78 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 13963 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (8 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList xq sx0 (-16) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (48 * Sx q 9 ^ 2) ≤ -9302 := by
    convert chainVal_zero_le_dpList xq sx1 (-9302) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_43, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (64 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ -11172 := by
    convert chainVal_zero_le_dpList xq sx3 (-11172) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (10 * Sx q 7 ^ 2) ≤ 1165 := by
    convert chainVal_zero_le_dpList xq sx4 1165 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (1 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ -7634 := by
    convert chainVal_zero_le_dpList xq sx5 (-7634) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx6 2 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -8991 := by
    convert chainVal_zero_le_dpList xq sx7 (-8991) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (8 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 243 := by
    convert chainVal_zero_le_dpList yq sy0 243 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (48 * Sy q 9 ^ 2) ≤ -8229 := by
    convert chainVal_zero_le_dpList yq sy1 (-8229) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_43, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (64 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (3 * Sy q 7 ^ 2) ≤ 6540 := by
    convert chainVal_zero_le_dpList yq sy3 6540 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq41, Yf_42]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 46 := by
    convert chainVal_zero_le_dpList yq sy4 46 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (1 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 78 := by
    convert chainVal_zero_le_dpList yq sy5 78 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ -958 := by
    convert chainVal_zero_le_dpList yq sy6 (-958) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -7225 := by
    convert chainVal_zero_le_dpList yq sy7 (-7225) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (m12 (q 20) + a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m13 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m15 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m14 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m16 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 56 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 78 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 48 * Sx q 9 ^ 2 + 64 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2 + 10 * Sx q 7 ^ 2 + 1 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 8 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 48 * Sy q 9 ^ 2 + 64 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2 + 3 * Sy q 7 ^ 2 + 1 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-8917) (-7381) (-6869) (-4619) (-6715) 0 0) (f7 0 (-2383) 1 1 66976 (-6405) 1) (f7 0 1 (-7233) 67808 0 19333 0) (f7 1 (-5963) 115776 (-4687) 1 (-2106) 1) (f7 (-8917) 35386 (-8917) 1 0 (-3284) 1) (f7 116928 (-8917) (-2699) (-404) 37015 (-8917) 118080) (f7 (-8917) 1 0 (-483) (-8917) 129600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 52559 38126 34100 38164 52959 0) (f7 52354 30436 20139 17324 20139 30436 52997) (f7 38211 20139 12053 10485 12053 20139 38194) (f7 34188 17237 10485 8917 10485 17333 34140) (f7 38180 20139 12053 10485 12053 20139 38281) (f7 0 30436 20149 17246 20139 30436 52675) (f7 0 0 38347 34100 38347 52412 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-2223) 594 748 556 (-2623) 0) (f7 (-2018) 540 (-779) (-1836) (-779) 540 476) (f7 509 (-779) (-4309) (-6613) (-4309) (-779) 526) (f7 660 (-1749) (-6613) (-8917) (-6613) (-1845) 708) (f7 540 (-779) (-4309) (-6613) (-4309) (-779) 439) (f7 0 540 (-789) (-1758) (-779) 540 (-2339)) (f7 0 0 373 748 373 (-2076) 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 1039 591 271 79 15 0) (f7 1679 1103 655 335 143 79 0) (f7 1871 1295 847 527 335 256 64) (f7 2191 1615 1167 847 655 448 256) (f7 2639 2063 1615 1295 1088 768 576) (f7 0 2639 2191 1871 1536 1216 1024) (f7 0 0 2895 2560 2112 1792 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 1140 570 380 570 760 0) (f7 1901 950 380 190 380 885 380) (f7 580 760 190 0 (-7372) 315 505) (f7 1901 (-3998) (-10046) 125 (-10048) (-3087) 315) (f7 698 1520 885 315 (-7284) 315 505) (f7 0 2405 1455 (-3978) 695 885 1075) (f7 0 0 470 1835 1645 212 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 826 255 65 255 446 0) (f7 1586 636 (-6838) (-8239) (-315) 190 380) (f7 668 760 (-13813) (-315) (-13774) (-315) 190) (f7 514 950 380 (-19070) (-16383) (-190) 0) (f7 734 (-6861) 570 0 (-13739) 0 190) (f7 0 (-2074) 1140 (-8103) (-6742) 570 760) (f7 0 0 2091 1520 1330 1520 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 8509 5128 6753 6533 4344 0) (f7 8200 7102 6314 5655 5435 5420 4196) (f7 7102 6004 (-5962) 4996 4777 0 4981) (f7 6443 (-1614) (-8849) (-11747) 4557 4542 4761) (f7 6224 5126 4468 4248 (-5875) 4761 4981) (f7 0 5346 3 (-1561) 4687 5111 4761) (f7 0 0 4907 4687 4907 4891 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 6237 7324 4591 6446 6430 0) (f7 8551 5215 (-118) (-1779) 5348 5332 5552) (f7 7454 6356 (-6050) (-8957) (-6050) 4674 4893) (f7 6795 5697 (-8756) 4689 (-8756) 4454 4674) (f7 5066 5478 4819 4470 (-5962) 0 4893) (f7 0 5258 (-85) (-1657) 4470 3678 5113) (f7 0 0 4819 4600 4819 4804 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 783 (-4973) (-3539) (-5011) (-12029) 0) (f7 (-11424) (-2467) 54 521 54 (-2467) (-12068)) (f7 (-5057) 54 566 (-659) 365 54 (-5041)) (f7 (-147) 365 (-659) (-1683) 54 512 (-3578)) (f7 (-458) 54 365 (-659) 365 54 (-5128)) (f7 0 271 54 355 54 (-2467) (-11746)) (f7 0 0 (-5194) (-3539) (-5194) (-11482) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-5594) 458 157 458 (-5994) 0) (f7 (-5389) (-271) (-54) (-599) (-54) (-271) 241) (f7 458 (-54) (-2048) 147 (-2048) (-54) 458) (f7 0 (-512) (-3840) 458 (-3840) (-365) 147) (f7 458 (-54) (-2048) (-3840) (-2048) (-54) (-1397)) (f7 0 458 (-64) (-521) (-54) (-271) (-5710)) (f7 0 0 (-1463) (-576) (-1463) (-5447) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-17199) (-10926) (-9620) (-10964) (-6539) 0) (f7 (-16994) (-8676) (-6539) (-5963) (-6539) (-8676) (-17637)) (f7 (-11011) (-6539) (-5963) (-7765) (-6613) (-6539) (-10994)) (f7 (-9708) (-5963) (-7765) (-5963) (-7765) (-5963) (-6539)) (f7 (-10980) (-6539) (-6613) (-7765) (-5963) (-6539) (-11081)) (f7 0 (-7115) (-6549) (-6366) (-6539) (-8676) (-17315)) (f7 0 0 (-11147) (-9620) (-11147) (-17052) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 1152 576 403 586 (-4916) 0) (f7 (-4310) 576 0 (-173) 10 167 1152) (f7 576 0 (-2378) 0 (-2378) 0 576) (f7 0 (-586) (-4298) (-6218) (-4298) (-682) 0) (f7 (-601) 0 (-2378) (-4298) (-2378) 0 (-702)) (f7 0 576 (-10) (-576) 0 167 (-4632)) (f7 0 0 576 0 576 (-4369) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-38) (-768) 0) (f7 0 0 0 0 0 0 (-542)) (f7 (-118) 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 9600 6144 3456 1536 384 0) (f7 14208 9984 6528 3840 1920 768 384) (f7 15360 11136 7680 4992 3072 1920 1536) (f7 17280 13056 9600 6912 4992 3840 3456) (f7 19968 15744 12288 9600 7680 6528 6144) (f7 0 19200 15744 13056 11136 9984 9600) (f7 0 0 19968 17280 15360 14208 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-235) 45 326 606 887 0) (f7 (-74) 45 326 606 (-2904) 606 (-1767)) (f7 207 (-3140) (-7828) (-10470) 45 326 606) (f7 (-74) 207 488 606 (-10388) 606 326) (f7 207 (-74) (-7942) 488 (-7766) 281 0) (f7 0 207 (-3281) 207 345 0 (-281)) (f7 0 0 207 (-74) 65 (-216) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 18005 17724 17863 17582 17863 0) (f7 18070 17724 10307 17582 10476 14983 17863) (f7 17744 17463 3410 0 3579 17863 17582) (f7 17463 9424 17463 17582 1358 9314 17863) (f7 17183 17463 17744 17463 3502 10219 17582) (f7 0 14984 17463 8209 10464 17744 17863) (f7 0 0 17183 17463 17744 18025 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-7908) 0 (-79) 424 (-8308) 0) (f7 0 0 704 543 704 (-665) (-8346)) (f7 0 704 (-138) (-1546) 621 704 (-2471)) (f7 (-1441) 630 (-1546) 621 (-1546) 621 (-1393)) (f7 270 704 0 (-1546) 621 704 (-2558)) (f7 0 (-665) 694 621 704 (-665) (-8024)) (f7 0 0 (-10) (-1353) (-2624) (-7761) 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 704 0 83 10 (-3803) 0) (f7 704 0 (-935) (-621) (-935) 0 434) (f7 0 (-935) (-4081) 83 0 (-935) (-270)) (f7 83 (-621) 83 (-8433) 74 (-1873) 40) (f7 0 (-704) (-621) 0 0 (-935) 0) (f7 0 0 (-704) (-543) (-704) 0 0) (f7 0 0 (-424) 79 0 704 0)
private def a0 : Fin 7 → ℤ := f7 142 87 185 0 98 44 142
private def a1 : Fin 7 → ℤ := f7 (-18) (-72) 26 (-340) (-62) (-116) (-18)
private def a2 : Fin 7 → ℤ := f7 748 599 500 532 412 540 748
private def a3 : Fin 7 → ℤ := f7 (-500) (-620) (-2540) (-4204) (-5612) (-6764) (-7660)
private def b0 : Fin 7 → ℤ := f7 1898 2937 3004 2831 3004 2875 3040
private def b1 : Fin 7 → ℤ := f7 3216 1542 3251 3087 3251 3123 3287
private def b2 : Fin 7 → ℤ := f7 128 0 (-128) 0 (-128) 0 176
private def b3 : Fin 7 → ℤ := f7 128 0 (-2176) (-4096) (-5760) (-7168) (-8320)
private def a4 : Fin 7 → ℤ := f7 (-30) 4 (-38) (-34) 0 4 38
private def a5 : Fin 7 → ℤ := f7 4 38 (-4) 0 34 38 72
private def a6 : Fin 7 → ℤ := f7 (-68) (-34) (-30) (-222) (-38) (-192) 0
private def b4 : Fin 7 → ℤ := f7 197 359 167 281 0 359 246
private def b5 : Fin 7 → ℤ := f7 (-114) 48 (-311) (-30) (-144) 48 (-65)
private def b6 : Fin 7 → ℤ := f7 30 (-162) (-48) (-162) 0 (-83) 30
private def a7 : Fin 7 → ℤ := f7 466 298 (-1300) 1094 384 0 128
private def a8 : Fin 7 → ℤ := f7 (-18005) (-17877) (-18587) (-18971) (-18843) (-18203) (-18343)
private def a9 : Fin 7 → ℤ := f7 18215 18083 18141 18145 18133 18005 17877
private def a10 : Fin 7 → ℤ := f7 0 (-128) (-2048) (-3712) (-5120) (-6272) (-7168)
private def b7 : Fin 7 → ℤ := f7 0 (-296) (-1647) (-2799) (-5008) (-3241) (-3300)
private def b8 : Fin 7 → ℤ := f7 3233 3174 1824 672 288 (-8) (-67)
private def b9 : Fin 7 → ℤ := f7 (-138) (-228) 0 264 648 (-118) 531
private def b10 : Fin 7 → ℤ := f7 (-10752) (-9088) (-7168) (-4992) (-2560) 128 205
private def a11 : Fin 7 → ℤ := f7 3342 3342 2910 2910 2910 2910 2910
private def a12 : Fin 7 → ℤ := f7 0 (-48) 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 (-58) 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 5646 5646 5646 5646 5646 5646 5646
private def a16 : Fin 7 → ℤ := f7 (-5646) (-5646) (-5646) (-5646) (-5646) (-5646) (-5646)
private def b11 : Fin 7 → ℤ := f7 (-565) (-528) (-491) (-453) (-28) 9 0
private def b12 : Fin 7 → ℤ := f7 (-45) (-8) 11 2 21 0 (-9)
private def b13 : Fin 7 → ℤ := f7 (-85) (-47) (-10) (-19) 0 19 38
private def b14 : Fin 7 → ℤ := f7 11392 11918 11854 11048 11824 11966 11985
private def b15 : Fin 7 → ℤ := f7 (-38) (-19) 0 19 10 29 48
private def b16 : Fin 7 → ℤ := f7 (-38) 19 38 29 48 67 48
private def a17 : Fin 7 → ℤ := f7 3872 3833 3837 3825 3749 3775 3751
private def a18 : Fin 7 → ℤ := f7 (-10) (-49) (-60) (-907) (-95) (-107) (-130)
private def a19 : Fin 7 → ℤ := f7 10 0 (-29) (-39) (-29) (-58) (-87)
private def a20 : Fin 7 → ℤ := f7 (-19) (-48) (-77) (-107) (-136) (-145) (-136)
private def a21 : Fin 7 → ℤ := f7 126 97 68 39 10 0 10
private def a22 : Fin 7 → ℤ := f7 0 29 48 39 48 19 (-185)
private def b17 : Fin 7 → ℤ := f7 17 8 2 0 (-6) (-1066) (-14)
private def b18 : Fin 7 → ℤ := f7 29 19 14 12 6 0 (-2)
private def b19 : Fin 7 → ℤ := f7 (-5542) (-5542) (-5542) (-5542) (-5542) (-5550) (-5542)
private def b20 : Fin 7 → ℤ := f7 4045 4045 4045 4045 4045 4478 4478
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 4382 4214 4280 4328 4394 4406 4317
private def a24 : Fin 7 → ℤ := f7 78 89 0 (-1235) 78 101 192
private def a25 : Fin 7 → ℤ := f7 (-6062) (-5932) (-5803) (-5845) (-5803) (-5854) (-6062)
private def a26 : Fin 7 → ℤ := f7 748 540 489 531 489 540 748
private def b23 : Fin 7 → ℤ := f7 (-138) 0 7 (-40) (-169) (-254) (-116)
private def b24 : Fin 7 → ℤ := f7 (-5200) (-5329) (-5415) (-5461) (-5584) (-5316) (-5327)
private def b25 : Fin 7 → ℤ := f7 (-178) 0 33 0 33 (-97) (-2663)
private def b26 : Fin 7 → ℤ := f7 129 0 (-33) 0 (-33) 0 178
private def a27 : Fin 7 → ℤ := f7 7316 6568 6331 6094 6362 5395 6773
private def a28 : Fin 7 → ℤ := f7 (-6536) (-6773) (-7723) (-7758) (-7482) (-7355) (-7281)
private def a29 : Fin 7 → ℤ := f7 946 198 (-39) (-625) 0 127 403
private def a30 : Fin 7 → ℤ := f7 194 214 167 253 272 292 311
private def a31 : Fin 7 → ℤ := f7 (-78) (-58) (-39) (-19) 0 19 39
private def a32 : Fin 7 → ℤ := f7 (-117) (-97) (-78) (-58) (-1850) (-19) 0
private def a33 : Fin 7 → ℤ := f7 (-136) (-117) (-97) (-78) (-58) (-39) (-3293)
private def a34 : Fin 7 → ℤ := f7 (-3355) (-3355) (-3317) (-3297) (-3278) (-3258) (-3239)
private def a35 : Fin 7 → ℤ := f7 3181 3200 (-3072) (-9088) (-14848) (-20352) (-25600)
private def b27 : Fin 7 → ℤ := f7 578 265 48 (-265) 0 265 595
private def b28 : Fin 7 → ℤ := f7 (-132) (-446) (-662) (-976) (-711) 0 265
private def b29 : Fin 7 → ℤ := f7 16548 16235 16018 15705 15970 15723 16946
private def b30 : Fin 7 → ℤ := f7 (-1951) 106 (-38) 57 0 9 (-48)
private def b31 : Fin 7 → ℤ := f7 (-16175) (-16233) (-16264) (-16281) (-16312) (-16343) (-16373)
private def b32 : Fin 7 → ℤ := f7 (-3247) (-3304) (-3361) (-3418) 0 9 (-48)
private def b33 : Fin 7 → ℤ := f7 (-1600) (-1591) (-1648) (-1639) (-1735) (-1688) (-1745)
private def b34 : Fin 7 → ℤ := f7 120 72 97 39 48 (-341) 0
private def b35 : Fin 7 → ℤ := f7 1191 1200 (-5328) (-11600) (-17616) (-23376) (-28880)
private def a36 : Fin 7 → ℤ := f7 (-89) 39 (-128) 0 (-128) 39 (-3215)
private def a37 : Fin 7 → ℤ := f7 39 167 0 128 0 167 39
private def a38 : Fin 7 → ℤ := f7 0 (-128) (-39) (-167) (-39) (-128) 0
private def b36 : Fin 7 → ℤ := f7 (-3303) 49 (-79) 0 (-79) (-6) (-79)
private def b37 : Fin 7 → ℤ := f7 (-2924) (-2699) (-2827) (-2748) (-2866) (-2699) (-2876)
private def b38 : Fin 7 → ℤ := f7 80 49 128 0 (-320) 49 128
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s
  | 6 => a12 (xIdx s) + a19 (xIdx s) + b12 (yIdx s) + b19 (yIdx s)
  | 7 => a2 (xIdx s) + b2 (yIdx s)
  | 8 => a4 (xIdx s) + b4 (yIdx s)
  | 9 => a9 (xIdx s) + a31 (xIdx s) + b9 (yIdx s) + b31 (yIdx s)
  | 10 => a25 (xIdx s) + b25 (yIdx s)
  | 12 => a36 (xIdx s) + b36 (yIdx s)
  | 13 => m2 s + a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b17 (yIdx s)
  | 14 => a27 (xIdx s) + b27 (yIdx s)
  | 15 => m4 s + a0 (xIdx s) + b0 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 19 => m10 s + a7 (xIdx s) + a32 (xIdx s) + b7 (yIdx s) + b32 (yIdx s)
  | 20 => m12 s + a11 (xIdx s) + a20 (xIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 21 => m13 s + a23 (xIdx s) + b23 (yIdx s)
  | 22 => m15 s
  | 24 => a33 (xIdx s) + b33 (yIdx s)
  | 25 => a37 (xIdx s) + b37 (yIdx s)
  | 26 => a5 (xIdx s) + b5 (yIdx s)
  | 27 => m3 s + a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 29 => m1 s + a10 (xIdx s) + a28 (xIdx s) + b10 (yIdx s) + b28 (yIdx s)
  | 31 => m5 s + a1 (xIdx s) + b1 (yIdx s)
  | 32 => a26 (xIdx s) + b26 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a21 (xIdx s) + a34 (xIdx s) + b15 (yIdx s) + b21 (yIdx s) + b34 (yIdx s)
  | 37 => m9 s
  | 38 => a38 (xIdx s) + b38 (yIdx s)
  | 39 => m11 s + a3 (xIdx s) + a8 (xIdx s) + a35 (xIdx s) + b3 (yIdx s) + b8 (yIdx s) + b35 (yIdx s)
  | 43 => m14 s + a24 (xIdx s) + b24 (yIdx s)
  | 44 => a6 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b29 (yIdx s)
  | 45 => m16 s
  | 48 => a16 (xIdx s) + a22 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 35 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then s.val == 5 || s.val == 13 else true) && (if i.val == 39 then s.val == 1 || s.val == 7 else true) && (if i.val == 19 then decide (40 ≤ R s) else true) && (if i.val == 44 then decide (40 ≤ R s) && R s != 52 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 || s.val == 12 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((10 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 492 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 47 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 407 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 54 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 9425 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -6539 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 96 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 70 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 17791 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a0, (-6), fun _ => 0), (31, a1, 0, fun s => 9 * s ^ 2), (7, a2, 6, fun _ => 0), (39, a3, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 48 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-2), fun _ => 0), (26, a5, 0, fun _ => 0), (44, a6, 0, fun s => 48 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 4 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a7, 0, fun _ => 0), (39, a8, 0, fun s => 64 * s ^ 2), (9, a9, 0, fun _ => 0), (29, a10, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a11, 6, fun _ => 0), (6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (27, a14, 0, fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3342 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 6, fun _ => 0), (27, a18, 0, fun _ => 0), (6, a19, 0, fun _ => 0), (20, a20, 0, fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 7 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3856 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a23, 0, fun _ => 0), (43, a24, 0, fun s => 9 * s ^ 2), (10, a25, 0, fun _ => 0), (32, a26, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -727 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a27, 0, fun _ => 0), (29, a28, 0, fun _ => 0), (44, a29, 0, fun s => 64 * s ^ 2), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (19, a32, 0, fun _ => 0), (24, a33, 0, fun _ => 0), (34, a34, 0, fun _ => 0), (39, a35, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 3 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a36, 0, fun _ => 0), (25, a37, 0, fun _ => 0), (38, a38, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 39 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b0, (-6), fun _ => 0), (31, b1, 0, fun s => 9 * s ^ 2), (7, b2, 6, fun _ => 0), (39, b3, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 6259 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (44, b6, 0, fun s => 48 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 246 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b7, 0, fun _ => 0), (39, b8, 0, fun s => 64 * s ^ 2), (9, b9, 0, fun _ => 0), (29, b10, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b11, (-6), fun _ => 0), (6, b12, 0, fun _ => 0), (13, b13, 0, fun _ => 0), (27, b14, 0, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun s => 4 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 12046 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-6), fun _ => 0), (27, b18, 0, fun _ => 0), (6, b19, 0, fun _ => 0), (20, b20, 0, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -1018 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b23, 0, fun _ => 0), (43, b24, 0, fun s => 9 * s ^ 2), (10, b25, 0, fun _ => 0), (32, b26, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -5302 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b27, 0, fun _ => 0), (29, b28, 0, fun _ => 0), (44, b29, 0, fun s => 64 * s ^ 2), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (19, b32, 0, fun _ => 0), (24, b33, 0, fun _ => 0), (34, b34, 0, fun _ => 0), (39, b35, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 2 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b36, 0, fun _ => 0), (25, b37, 0, fun _ => 0), (38, b38, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -2650 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 583262 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1209409 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq17 : q 17 = 35) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : 40 ≤ R (q 19)) (hR44 : 40 ≤ R (q 44)) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12) (h29 : q 29 = 5 ∨ q 29 = 13) (h39 : q 39 = 1 ∨ q 39 = 7) (h44ne : R (q 44) ≠ 52) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then (q i).val == 5 || (q i).val == 13 else true) = true := by
      by_cases hi : i = 29
      · subst hi; rcases h29 with h | h <;> simp [h]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then (q i).val == 1 || (q i).val == 7 else true) = true := by
      by_cases hi : i = 39
      · subst hi; rcases h39 with h | h <;> simp [h]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then decide (40 ≤ R (q i)) else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then decide (40 ≤ R (q i)) && R (q i) != 52 else true) = true := by
      by_cases hi : i = 44
      · subst hi
        have hn : (R (q 44) != 52) = true := bne_iff_ne.mpr h44ne
        simp [hR44, hn]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 || (q i).val == 12 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1792671 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : (m0 (q 5) + m1 (q 29)) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 492 := by
    have hne : q 5 ≠ q 29 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_6_ok (q 5) (q 29) hne (hokS 5 (by decide)) (hokS 29 (by decide))
    have heq : (Sx q 6 ^ 2 + Sy q 6 ^ 2) = (10 + X (q 5) + X (q 29)) ^ 2 + (-10 + Y (q 5) + Y (q 29)) ^ 2 := by
      rw [Sx_6, Sy_6, hq11, hq17, hq23, hq35, hq41, hq47, Xf_43, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0, Yf_43, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 407 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 54 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 9425 := by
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
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -6539 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 70 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 17791 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) - (9 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 48 := by
    convert chainVal_zero_le_dpList xq sx0 48 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) - (48 * Sx q 9 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx1 4 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, Xf_35, Xf_6]; ring
  have hcx_2 : (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) - (64 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_3 : (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ 3342 := by
    convert chainVal_zero_le_dpList xq sx3 3342 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) - (7 * Sx q 7 ^ 2) ≤ 3856 := by
    convert chainVal_zero_le_dpList xq sx4 3856 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) - (9 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ -727 := by
    convert chainVal_zero_le_dpList xq sx5 (-727) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx6 3 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_7 : (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 39 := by
    convert chainVal_zero_le_dpList xq sx7 39 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) - (9 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 6259 := by
    convert chainVal_zero_le_dpList yq sy0 6259 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) - (48 * Sy q 9 ^ 2) ≤ 246 := by
    convert chainVal_zero_le_dpList yq sy1 246 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, Yf_35, Yf_6]; ring
  have hcy_2 : (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) - (64 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_3 : (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) - (4 * Sy q 7 ^ 2) ≤ 12046 := by
    convert chainVal_zero_le_dpList yq sy3 12046 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq41, Yf_42]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ -1018 := by
    convert chainVal_zero_le_dpList yq sy4 (-1018) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) - (9 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ -5302 := by
    convert chainVal_zero_le_dpList yq sy5 (-5302) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy6 2 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_7 : (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -2650 := by
    convert chainVal_zero_le_dpList yq sy7 (-2650) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_35, Xf_6, Yf_35, Yf_6]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5) + m1 (q 29)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 15) + a1 (xq 31) + a2 (xq 7) + a3 (xq 39)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 44)) + (a7 (xq 19) + a8 (xq 39) + a9 (xq 9) + a10 (xq 29)) + (a11 (xq 20) + a12 (xq 6) + a13 (xq 13) + a14 (xq 27) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 27) + a19 (xq 6) + a20 (xq 20) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 21) + a24 (xq 43) + a25 (xq 10) + a26 (xq 32)) + (a27 (xq 14) + a28 (xq 29) + a29 (xq 44) + a30 (xq 4) + a31 (xq 9) + a32 (xq 19) + a33 (xq 24) + a34 (xq 34) + a35 (xq 39)) + (a36 (xq 12) + a37 (xq 25) + a38 (xq 38)) + (b0 (yq 15) + b1 (yq 31) + b2 (yq 7) + b3 (yq 39)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 44)) + (b7 (yq 19) + b8 (yq 39) + b9 (yq 9) + b10 (yq 29)) + (b11 (yq 20) + b12 (yq 6) + b13 (yq 13) + b14 (yq 27) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 27) + b19 (yq 6) + b20 (yq 20) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 21) + b24 (yq 43) + b25 (yq 10) + b26 (yq 32)) + (b27 (yq 14) + b28 (yq 29) + b29 (yq 44) + b30 (yq 4) + b31 (yq 9) + b32 (yq 19) + b33 (yq 24) + b34 (yq 34) + b35 (yq 39)) + (b36 (yq 12) + b37 (yq 25) + b38 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5)) + (a12 (xq 6) + a19 (xq 6) + b12 (yq 6) + b19 (yq 6)) + (a2 (xq 7) + b2 (yq 7)) + (a4 (xq 8) + b4 (yq 8)) + (a9 (xq 9) + a31 (xq 9) + b9 (yq 9) + b31 (yq 9)) + (a25 (xq 10) + b25 (yq 10)) + 0 + (a36 (xq 12) + b36 (yq 12)) + (m2 (q 13) + a13 (xq 13) + a17 (xq 13) + b13 (yq 13) + b17 (yq 13)) + (a27 (xq 14) + b27 (yq 14)) + (m4 (q 15) + a0 (xq 15) + b0 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + (m10 (q 19) + a7 (xq 19) + a32 (xq 19) + b7 (yq 19) + b32 (yq 19)) + (m12 (q 20) + a11 (xq 20) + a20 (xq 20) + b11 (yq 20) + b20 (yq 20)) + (m13 (q 21) + a23 (xq 21) + b23 (yq 21)) + (m15 (q 22)) + 0 + (a33 (xq 24) + b33 (yq 24)) + (a37 (xq 25) + b37 (yq 25)) + (a5 (xq 26) + b5 (yq 26)) + (m3 (q 27) + a14 (xq 27) + a18 (xq 27) + b14 (yq 27) + b18 (yq 27)) + 0 + (m1 (q 29) + a10 (xq 29) + a28 (xq 29) + b10 (yq 29) + b28 (yq 29)) + 0 + (m5 (q 31) + a1 (xq 31) + b1 (yq 31)) + (a26 (xq 32) + b26 (yq 32)) + (m7 (q 33)) + (a15 (xq 34) + a21 (xq 34) + a34 (xq 34) + b15 (yq 34) + b21 (yq 34) + b34 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a38 (xq 38) + b38 (yq 38)) + (m11 (q 39) + a3 (xq 39) + a8 (xq 39) + a35 (xq 39) + b3 (yq 39) + b8 (yq 39) + b35 (yq 39)) + 0 + 0 + 0 + (m14 (q 43) + a24 (xq 43) + b24 (yq 43)) + (a6 (xq 44) + a29 (xq 44) + b6 (yq 44) + b29 (yq 44)) + (m16 (q 45)) + 0 + 0 + (a16 (xq 48) + a22 (xq 48) + b16 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 54 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 70 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 9 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 48 * Sx q 9 ^ 2 + 64 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2 + 7 * Sx q 7 ^ 2 + 9 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 9 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 48 * Sy q 9 ^ 2 + 64 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2 + 4 * Sy q 7 ^ 2 + 9 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L7


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> (try simp) <;> omega))

private lemma R_toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) (i : Fin 49) :
    R (toPerm g hinj i) = (2 * ((g i).1.val : ℤ) - 6) ^ 2 + (2 * ((g i).2.val : ℤ) - 6) ^ 2 := by
  unfold R X Y
  have h2 := (g i).2.isLt
  have hdiv : (toPerm g hinj i).val / 7 = (g i).1.val := by
    have : (toPerm g hinj i).val = 7 * (g i).1.val + (g i).2.val := rfl; omega
  have hmod : (toPerm g hinj i).val % 7 = (g i).2.val := by
    have : (toPerm g hinj i).val = 7 * (g i).1.val + (g i).2.val := rfl; omega
  rw [hdiv, hmod]

/-- Tightened branch with g 11 = (5, 0), g 17 = (6, 1), g 29 in {(0,5),(1,6)}, g 39 in {(0,1),(1,0)}, R(g 19)=52, R(g 44)=52. -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  (g 29 = (0, 5) ∨ g 29 = (1, 6)) →
  (g 39 = (0, 1) ∨ g 39 = (1, 0)) →
  (2 * ((g 19).1.val : ℤ) - 6) ^ 2 + (2 * ((g 19).2.val : ℤ) - 6) ^ 2 = 52 →
  (2 * ((g 44).1.val : ℤ) - 6) ^ 2 + (2 * ((g 44).2.val : ℤ) - 6) ^ 2 = 52 →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Tightened branch with g 11 = (6, 1), g 17 = (5, 0), g 29 in {(0,5),(1,6)}, g 39 in {(0,1),(1,0)}, R(g 19)=52, R(g 44)=52. -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (6, 1) → g 17 = (5, 0) →
  (g 29 = (0, 5) ∨ g 29 = (1, 6)) →
  (g 39 = (0, 1) ∨ g 39 = (1, 0)) →
  (2 * ((g 19).1.val : ℤ) - 6) ^ 2 + (2 * ((g 19).2.val : ℤ) - 6) ^ 2 = 52 →
  (2 * ((g 44).1.val : ℤ) - 6) ^ 2 + (2 * ((g 44).2.val : ℤ) - 6) ^ 2 = 52 →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 g hinj h47 h23 h35 h41 hR29 hR39 hR19 hR44 h20 h1117
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hqR29 : R (q 29) = 52 := by rw [R_toPerm]; exact hR29
  have hqR39 : R (q 39) = 52 := by rw [R_toPerm]; exact hR39
  have hqR19 : 40 ≤ R (q 19) := by rw [R_toPerm]; exact hR19
  have hqR44 : 40 ≤ R (q 44) := by rw [R_toPerm]; exact hR44
  have hq20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 ∨ q 20 = 12 := by
    rcases h20 with h | h | h | h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h])))))
  rcases h1117 with ⟨h11, h17⟩ | ⟨h11, h17⟩
  · have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
    have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
    by_cases h29 : g 29 = (0, 5) ∨ g 29 = (1, 6)
    · have hq29 : q 29 = 5 ∨ q 29 = 13 := by
        rcases h29 with h | h
        · exact Or.inl (Fin.ext (by simp [hq, h]))
        · exact Or.inr (Fin.ext (by simp [hq, h]))
      by_cases h39 : g 39 = (0, 1) ∨ g 39 = (1, 0)
      · have hq39 : q 39 = 1 ∨ q 39 = 7 := by
          rcases h39 with h | h
          · exact Or.inl (Fin.ext (by simp [hq, h]))
          · exact Or.inr (Fin.ext (by simp [hq, h]))
        by_cases h19 : (2 * ((g 19).1.val : ℤ) - 6) ^ 2 + (2 * ((g 19).2.val : ℤ) - 6) ^ 2 = 52
        · by_cases h44 : (2 * ((g 44).1.val : ℤ) - 6) ^ 2 + (2 * ((g 44).2.val : ℤ) - 6) ^ 2 = 52
          · exact h1 g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 h44 h20
          · dsimp only; rw [obj_eq_grid g q hq]
            have h44ne : R (q 44) ≠ 52 := by rw [R_toPerm]; exact h44
            exact L6.bound q hq11 hq17 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq20 hq29 hq39 h44ne
        · dsimp only; rw [obj_eq_grid g q hq]
          have h19ne : R (q 19) ≠ 52 := by rw [R_toPerm]; exact h19
          exact L4.bound q hq11 hq17 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq20 hq29 hq39 h19ne
      · dsimp only; rw [obj_eq_grid g q hq]
        have h39n1 : q 39 ≠ 1 := fun e => h39 (Or.inl (by
          have hv : 7 * (g 39).1.val + (g 39).2.val = 1 := congrArg Fin.val e
          have hlt := (g 39).2.isLt; ext <;> (try simp) <;> omega))
        have h39n2 : q 39 ≠ 7 := fun e => h39 (Or.inr (by
          have hv : 7 * (g 39).1.val + (g 39).2.val = 7 := congrArg Fin.val e
          have hlt := (g 39).2.isLt; ext <;> (try simp) <;> omega))
        exact L2.bound q hq11 hq17 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq20 hq29 h39n1 h39n2
    · dsimp only; rw [obj_eq_grid g q hq]
      have h29n1 : q 29 ≠ 5 := fun e => h29 (Or.inl (by
        have hv : 7 * (g 29).1.val + (g 29).2.val = 5 := congrArg Fin.val e
        have hlt := (g 29).2.isLt; ext <;> (try simp) <;> omega))
      have h29n2 : q 29 ≠ 13 := fun e => h29 (Or.inr (by
        have hv : 7 * (g 29).1.val + (g 29).2.val = 13 := congrArg Fin.val e
        have hlt := (g 29).2.isLt; ext <;> (try simp) <;> omega))
      exact L0.bound q hq11 hq17 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq20 h29n1 h29n2
  · have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11])
    have hq17 : q 17 = 35 := Fin.ext (by simp [hq, h17])
    by_cases h29 : g 29 = (0, 5) ∨ g 29 = (1, 6)
    · have hq29 : q 29 = 5 ∨ q 29 = 13 := by
        rcases h29 with h | h
        · exact Or.inl (Fin.ext (by simp [hq, h]))
        · exact Or.inr (Fin.ext (by simp [hq, h]))
      by_cases h39 : g 39 = (0, 1) ∨ g 39 = (1, 0)
      · have hq39 : q 39 = 1 ∨ q 39 = 7 := by
          rcases h39 with h | h
          · exact Or.inl (Fin.ext (by simp [hq, h]))
          · exact Or.inr (Fin.ext (by simp [hq, h]))
        by_cases h19 : (2 * ((g 19).1.val : ℤ) - 6) ^ 2 + (2 * ((g 19).2.val : ℤ) - 6) ^ 2 = 52
        · by_cases h44 : (2 * ((g 44).1.val : ℤ) - 6) ^ 2 + (2 * ((g 44).2.val : ℤ) - 6) ^ 2 = 52
          · exact h2 g hinj h47 h23 h35 h41 h11 h17 h29 h39 h19 h44 h20
          · dsimp only; rw [obj_eq_grid g q hq]
            have h44ne : R (q 44) ≠ 52 := by rw [R_toPerm]; exact h44
            exact L7.bound q hq11 hq17 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq20 hq29 hq39 h44ne
        · dsimp only; rw [obj_eq_grid g q hq]
          have h19ne : R (q 19) ≠ 52 := by rw [R_toPerm]; exact h19
          exact L5.bound q hq11 hq17 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq20 hq29 hq39 h19ne
      · dsimp only; rw [obj_eq_grid g q hq]
        have h39n1 : q 39 ≠ 1 := fun e => h39 (Or.inl (by
          have hv : 7 * (g 39).1.val + (g 39).2.val = 1 := congrArg Fin.val e
          have hlt := (g 39).2.isLt; ext <;> (try simp) <;> omega))
        have h39n2 : q 39 ≠ 7 := fun e => h39 (Or.inr (by
          have hv : 7 * (g 39).1.val + (g 39).2.val = 7 := congrArg Fin.val e
          have hlt := (g 39).2.isLt; ext <;> (try simp) <;> omega))
        exact L3.bound q hq11 hq17 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq20 hq29 h39n1 h39n2
    · dsimp only; rw [obj_eq_grid g q hq]
      have h29n1 : q 29 ≠ 5 := fun e => h29 (Or.inl (by
        have hv : 7 * (g 29).1.val + (g 29).2.val = 5 := congrArg Fin.val e
        have hlt := (g 29).2.isLt; ext <;> (try simp) <;> omega))
      have h29n2 : q 29 ≠ 13 := fun e => h29 (Or.inr (by
        have hv : 7 * (g 29).1.val + (g 29).2.val = 13 := congrArg Fin.val e
        have hlt := (g 29).2.isLt; ext <;> (try simp) <;> omega))
      exact L1.bound q hq11 hq17 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq20 h29n1 h29n2

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
