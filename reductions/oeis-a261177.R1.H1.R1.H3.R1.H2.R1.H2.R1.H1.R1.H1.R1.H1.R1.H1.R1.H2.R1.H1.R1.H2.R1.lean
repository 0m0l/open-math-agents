import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1: pins g 7=(3,0), g 14=(6,2), splits g 5=(1,5) vs (0,4). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-12405) (-9333) 0 (-3972) 0 1 1) (f7 9241 (-669) 80000 (-7563) 133952 0 0) (f7 0 1 (-8000) 135616 (-8634) 137280 122304) (f7 85120 (-4648) 231552 (-19792) 845 0 130624) (f7 (-12405) 163904 (-12405) 1 6999 (-1955) 10181) (f7 233856 (-12405) 1240 5500 157248 (-12405) 236160) (f7 (-12405) 100480 142272 3654 (-12405) 259200 (-5235))
private def V : Fin 49 → ℤ := f49 (f7 0 0 69592 61544 69592 0 0) (f7 0 54368 34592 28768 34408 54433 0) (f7 0 34592 18677 15541 18677 34531 70415) (f7 61677 28830 15541 12405 15541 29187 62490) (f7 0 34944 18677 15541 18677 34883 0) (f7 0 55340 35067 29243 34883 54908 0) (f7 0 0 71130 63196 71969 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 620 516 413 0 0) (f7 0 413 103 0 103 0 0) (f7 0 103 (-207) (-310) (-4378) (-103) 0) (f7 516 (-1947) (-310) (-13520) (-310) (-207) (-103)) (f7 0 (-103) (-207) (-310) (-207) (-103) 0) (f7 0 (-207) (-310) (-207) (-103) 0 0) (f7 0 0 (-207) (-310) (-207) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 826 516 413 0 0) (f7 0 620 310 207 103 207 0) (f7 0 310 (-5818) (-9577) 0 103 0) (f7 723 207 (-103) (-207) (-103) 0 103) (f7 0 103 0 (-9114) 0 103 0) (f7 0 0 (-103) 0 103 207 0) (f7 0 0 (-207) (-103) (-207) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 811 0 (-5069) 0 0) (f7 0 811 1451 1920 1635 (-1302) 0) (f7 0 1451 640 (-2282) 640 1635 1161) (f7 877 1517 0 0 0 1161 0) (f7 0 1280 640 (-2282) 640 1280 0) (f7 0 640 1280 1104 1161 (-1777) 0) (f7 0 0 0 0 696 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 584 816 640 0 0) (f7 0 640 119 (-5001) 0 640 0) (f7 0 0 640 816 640 0 640) (f7 759 (-4985) 759 1920 403 (-237) 403) (f7 0 (-355) (-10069) 0 (-10013) (-171) 0) (f7 0 285 (-355) (-5091) (-2859) 469 0) (f7 0 0 285 0 469 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 25978 25978 25978 0 0) (f7 0 25978 25978 25978 25978 25978 0) (f7 0 25978 25978 25978 25978 25978 25978) (f7 25978 25978 25978 25978 25978 25978 25978) (f7 0 25978 25978 25978 25978 25978 0) (f7 0 25978 25978 25978 25978 25978 0) (f7 0 0 25978 25978 25978 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 24238 22428 21342 0 0) (f7 0 24962 8854 6382 19532 17101 0) (f7 0 8803 (-3713) 19532 18446 8521 18446) (f7 20424 6279 20980 (-14023) 18084 5578 18084) (f7 0 11556 20618 0 18446 18084 0) (f7 0 18358 20256 7727 19532 18446 0) (f7 0 0 19894 19532 19894 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 25124 20418 21506 0 0) (f7 0 18396 23314 21504 20418 20056 0) (f7 0 24762 22228 (-7986) 19332 18970 19332) (f7 26210 23676 21866 (-13136) (-7137) 6465 18970) (f7 0 23314 278 (-4882) 1117 12160 0) (f7 0 22228 21142 20780 20418 19332 0) (f7 0 0 20780 20418 20780 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 352 (-6888) 536 0 0) (f7 0 (-4896) (-672) 352 (-488) (-4961) 0) (f7 0 (-672) 352 1376 352 (-611) 266) (f7 55 0 1024 0 (-2357) (-451) (-7834)) (f7 0 (-1024) (-123) (-1024) 0 (-963) 0) (f7 0 (-1282) (-1147) (-123) (-963) (-1987) 0) (f7 0 0 (-11290) (-8540) (-12129) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 1987 891 2171 0 0) (f7 0 1987 963 123 1147 1282 0) (f7 0 963 0 1024 0 1024 (-1260)) (f7 758 451 0 (-352) (-6866) (-352) (-55)) (f7 0 611 (-352) (-6866) (-352) 672 0) (f7 0 1512 488 (-352) 672 1696 0) (f7 0 0 (-536) 488 (-2814) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-6557) (-3949) (-6557) 0 0) (f7 0 90 1242 1626 1427 (-2278) 0) (f7 0 1242 2394 (-1466) 838 1304 (-7380)) (f7 891 2043 (-1466) (-3770) (-1466) 1208 (-4895)) (f7 0 891 1920 (-1466) 2104 952 0) (f7 0 (-135) 768 1152 952 (-200) 0) (f7 0 0 (-8095) 0 (-200) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 200 0 384 0 0) (f7 0 200 (-952) (-2104) (-768) 135 0) (f7 0 (-952) (-2104) (-9805) (-1920) (-891) 261) (f7 (-56) (-1208) (-9805) (-13645) (-1242) (-2043) (-891)) (f7 0 (-1304) (-838) (-9805) (-2394) (-1242) 0) (f7 0 (-275) (-1427) (-1626) (-1242) (-90) 0) (f7 0 0 (-2609) (-1652) (-90) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-312) (-1720) (-5424) 0 0) (f7 0 (-1408) 0 (-312) 0 (-1408) 0) (f7 0 0 (-1408) 0 1408 0 (-654)) (f7 (-1249) 159 0 (-7757) 0 (-730) (-2062)) (f7 0 (-410) 998 0 934 (-474) 0) (f7 0 (-1818) (-410) (-787) (-474) (-2644) 0) (f7 0 0 (-1818) (-2195) (-7801) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 1882 2195 1818 0 0) (f7 0 1882 474 787 (-621) 1818 0) (f7 0 474 (-934) (-11706) (-7354) 410 1818) (f7 2062 (-2531) (-11706) 1408 (-11706) (-2888) 1249) (f7 0 0 (-1408) (-11706) 1408 0 0) (f7 0 1408 0 312 (-1096) 1408 0) (f7 0 0 1408 1720 (-742) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 106 (-118) 333 1693 2645 3809
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 898 898 0 898 275 898 898
private def a3 : Fin 7 → ℤ := f7 (-2918) (-2918) (-2918) (-2918) (-2918) (-2918) (-2918)
private def a4 : Fin 7 → ℤ := f7 2021 2021 2021 2021 2021 2021 2021
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 3200 2048 128 503 128 0 128
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 727 727 0 727 396 727 727
private def b3 : Fin 7 → ℤ := f7 0 (-4799) 0 0 0 (-3604) 0
private def b4 : Fin 7 → ℤ := f7 (-727) (-727) (-727) (-727) (-1058) (-727) (-727)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 1545 1218 809 578 346 743 512
private def a8 : Fin 7 → ℤ := f7 736 409 0 (-231) (-463) (-66) (-297)
private def a9 : Fin 7 → ℤ := f7 (-7926) (-7976) (-8181) (-8094) (-8181) (-8451) (-8720)
private def a10 : Fin 7 → ℤ := f7 7464 7285 7015 6746 6618 6438 6169
private def a11 : Fin 7 → ℤ := f7 410 461 333 205 77 (-51) 0
private def a12 : Fin 7 → ℤ := f7 666 538 410 461 282 154 26
private def a13 : Fin 7 → ℤ := f7 51 (-128) (-256) (-384) (-512) (-461) (-750)
private def b7 : Fin 7 → ℤ := f7 209 0 (-209) (-418) (-627) 225 16
private def b8 : Fin 7 → ℤ := f7 474 265 55 (-154) (-363) 490 281
private def b9 : Fin 7 → ℤ := f7 72 0 (-128) (-56) (-128) (-256) (-4139)
private def b10 : Fin 7 → ℤ := f7 384 384 256 184 256 128 0
private def b11 : Fin 7 → ℤ := f7 (-12066) (-72) 0 (-128) (-200) (-328) (-4523)
private def b12 : Fin 7 → ℤ := f7 (-200) (-328) (-399) (-328) (-456) (-527) (-655)
private def b13 : Fin 7 → ℤ := f7 456 328 200 128 0 128 0
private def a14 : Fin 7 → ℤ := f7 1722 1969 2611 1618 (-492) 150 792
private def a15 : Fin 7 → ℤ := f7 2294 1819 2461 1468 (-642) 0 642
private def a16 : Fin 7 → ℤ := f7 (-85) (-1493) (-2336) (-2996) (-3104) (-2464) (-1737)
private def a17 : Fin 7 → ℤ := f7 (-256) 128 256 128 256 (-346) (-3260)
private def b14 : Fin 7 → ℤ := f7 (-199) 393 985 0 145 737 1329
private def b15 : Fin 7 → ℤ := f7 (-936) (-344) 248 (-737) (-592) 0 592
private def b16 : Fin 7 → ℤ := f7 (-1505) (-164) (-998) (-1003) (-619) 422 1464
private def b17 : Fin 7 → ℤ := f7 (-732) 164 292 (-92) 476 860 (-292)
private def a18 : Fin 7 → ℤ := f7 (-5815) (-5930) (-5815) (-5701) (-5815) (-5701) (-5587)
private def a19 : Fin 7 → ℤ := f7 0 (-114) (-8335) 114 0 114 229
private def a20 : Fin 7 → ℤ := f7 (-114) (-229) (-114) 0 (-114) 0 114
private def a21 : Fin 7 → ℤ := f7 0 (-114) 0 114 0 114 (-457)
private def b18 : Fin 7 → ℤ := f7 61 61 61 0 61 61 (-4663)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 1536 (-1179) 5792 (-2063) (-7279) 17937 23521
private def a23 : Fin 7 → ℤ := f7 879 703 527 352 176 0 (-176)
private def a24 : Fin 7 → ℤ := f7 703 527 352 176 0 (-176) (-352)
private def a25 : Fin 7 → ℤ := f7 (-527) 0 (-176) (-352) (-527) (-703) (-5026)
private def b22 : Fin 7 → ℤ := f7 16880 15021 13992 13528 13992 14956 17248
private def b23 : Fin 7 → ℤ := f7 (-369) (-246) (-307) (-246) (-123) (-184) (-61)
private def b24 : Fin 7 → ℤ := f7 61 61 123 184 246 369 307
private def b25 : Fin 7 → ℤ := f7 (-184) (-61) (-123) (-61) 61 123 (-61)
private def a26 : Fin 7 → ℤ := f7 20698 13901 8173 3424 (-10247) (-3072) (-4589)
private def a27 : Fin 7 → ℤ := f7 0 5576 5434 5338 5082 5101 4845
private def a28 : Fin 7 → ℤ := f7 96 0 (-142) (-237) (-493) (-474) (-730)
private def a29 : Fin 7 → ℤ := f7 493 237 142 0 (-96) (-237) (-333)
private def b26 : Fin 7 → ℤ := f7 4917 2157 640 (-323) 0 1280 3859
private def b27 : Fin 7 → ℤ := f7 (-12366) (-12408) (-12603) (-12584) (-12784) (-12765) (-13021)
private def b28 : Fin 7 → ℤ := f7 7312 13021 12765 12784 12584 12603 6500
private def b29 : Fin 7 → ℤ := f7 1058 (-121) 418 162 181 (-19) 0
private def a30 : Fin 7 → ℤ := f7 164 0 (-212) (-425) (-589) (-474) (-687)
private def a31 : Fin 7 → ℤ := f7 851 687 474 262 98 212 0
private def a32 : Fin 7 → ℤ := f7 376 212 0 (-212) (-376) (-262) (-474)
private def b30 : Fin 7 → ℤ := f7 (-6553) (-6645) (-7208) (-7008) (-7208) (-6710) (-6981)
private def b31 : Fin 7 → ℤ := f7 0 (-92) (-364) (-456) (-655) (-157) (-428)
private def b32 : Fin 7 → ℤ := f7 357 157 65 (-207) (-638) 92 0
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
  | 13 => a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m4 s + a3 (xIdx s) + a11 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b26 (yIdx s)
  | 15 => m5 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a28 (xIdx s) + b28 (yIdx s)
  | 25 => a31 (xIdx s) + b31 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m6 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m3 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m8 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a29 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b29 (yIdx s)
  | 37 => m10 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a32 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b32 (yIdx s)
  | 45 => m12 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 25 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -173 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 160 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1280 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 0 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 25978 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 90 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 38542 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 26 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 66 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 70 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 37 * s ^ 2), (7, a16, 0, fun s => 64 * s ^ 2), (3, a17, 6, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 17 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 4, fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 28 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -5698 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 10, fun s => 96 * s ^ 2), (6, a23, (-6), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 43 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 5 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a26, (-8), fun s => 128 * s ^ 2), (4, a27, 2, fun _ => 0), (24, a28, 0, fun _ => 0), (34, a29, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a30, 0, fun _ => 0), (25, a31, 0, fun _ => 0), (38, a32, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 70 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 37 * s ^ 2), (7, b16, 2, fun s => 64 * s ^ 2), (3, b17, 4, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 595 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 4, fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 61 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, 0, fun s => 96 * s ^ 2), (6, b23, 4, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 15 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 13610 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b26, 0, fun s => 128 * s ^ 2), (4, b27, (-6), fun _ => 0), (24, b28, 0, fun _ => 0), (34, b29, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 128 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -7008 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2230596 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1363859 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) : obj q ≤ 228768 := by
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
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3594455 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 25 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -173 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m2 (q 10) + m3 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 1280 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_15 : m4 (q 14) - 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 25978 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 90 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 38542 := by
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
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (26 * Sx q 6 ^ 2) ≤ 66 := by
    convert chainVal_zero_le_dpList xq sx0 66 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (70 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (37 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx2 17 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (28 * Sx q 7 ^ 2) ≤ -5698 := by
    convert chainVal_zero_le_dpList xq sx3 (-5698) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (96 * Sx q 14 ^ 2 + 43 * Sx q 7 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx4 5 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_5 : (a26 (xq 14) + a27 (xq 4) + a28 (xq 24) + a29 (xq 34)) - (128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (70 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (37 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 595 := by
    convert chainVal_zero_le_dpList yq sy2 595 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 61 := by
    convert chainVal_zero_le_dpList yq sy3 61 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (96 * Sy q 14 ^ 2 + 15 * Sy q 7 ^ 2) ≤ 13610 := by
    convert chainVal_zero_le_dpList yq sy4 13610 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_5 : (b26 (yq 14) + b27 (yq 4) + b28 (yq 24) + b29 (yq 34)) - (128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2) ≤ 128 := by
    convert chainVal_zero_le_dpList yq sy5 128 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -7008 := by
    convert chainVal_zero_le_dpList yq sy6 (-7008) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10) + m3 (q 32)) + (m4 (q 14)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 14) + a27 (xq 4) + a28 (xq 24) + a29 (xq 34)) + (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 14) + b27 (yq 4) + b28 (yq 24) + b29 (yq 34)) + (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a27 (xq 4) + b27 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a30 (xq 12) + b30 (yq 12)) + (a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m4 (q 14) + a3 (xq 14) + a11 (xq 14) + a26 (xq 14) + b3 (yq 14) + b11 (yq 14) + b26 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a28 (xq 24) + b28 (yq 24)) + (a31 (xq 25) + b31 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m3 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m8 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a29 (xq 34) + b20 (yq 34) + b24 (yq 34) + b29 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a32 (xq 38) + b6 (yq 38) + b13 (yq 38) + b32 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (25 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 0 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 90 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 26 * Sx q 6 ^ 2 + 70 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 37 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 28 * Sx q 7 ^ 2 + 96 * Sx q 14 ^ 2 + 43 * Sx q 7 ^ 2 + 128 * Sx q 15 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 70 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 37 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 96 * Sy q 14 ^ 2 + 15 * Sy q 7 ^ 2 + 128 * Sy q 15 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1664 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 6), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-1984) (-1600) (-1889) (-874) (-2326) 0 1) (f7 8712 1 10000 (-1296) 16744 0 1) (f7 1 1 (-1536) 16952 (-1472) 17160 15288) (f7 10640 (-1097) 28944 0 (-438) 1 16328) (f7 (-1984) 20488 (-1984) 1972 0 (-617) (-473)) (f7 29232 (-1984) (-361) 1 19656 (-1984) 29520) (f7 (-1984) 12560 17784 26 (-1984) 32400 (-1158))
private def V : Fin 49 → ℤ := f49 (f7 0 0 9232 8254 9222 0 0) (f7 0 7306 4795 4054 4776 7286 0) (f7 0 4795 2768 2376 2768 4776 9382) (f7 0 4070 2376 1984 2376 4064 8373) (f7 0 4818 2768 2376 2768 4798 0) (f7 0 7338 4818 4096 4798 7318 0) (f7 0 0 9274 8424 9510 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 144 64 16 0 0) (f7 0 272 160 80 32 16 0) (f7 0 320 208 128 80 64 80) (f7 0 400 288 208 160 144 160) (f7 0 512 400 320 272 256 0) (f7 0 656 544 464 416 400 0) (f7 0 0 720 640 592 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 774 550 390 0 0) (f7 0 838 550 326 166 70 0) (f7 0 678 390 166 (-2768) (-90) (-122)) (f7 0 582 (-3590) 70 (-90) (-1629) (-218)) (f7 0 422 198 38 (-122) (-218) 0) (f7 0 320 96 (-64) (-160) (-250) 0) (f7 0 0 0 (-160) (-256) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-515) 1050 832 0 0) (f7 0 1338 (-1542) 826 (-1030) 0 0) (f7 0 1178 890 666 506 410 320) (f7 0 1018 794 570 (-3046) 314 218) (f7 0 858 634 (-3008) 378 282 0) (f7 0 762 (-950) 378 282 250 0) (f7 0 0 442 192 186 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 (-74) 140 120 0 0) (f7 0 21 98 (-168) 60 40 0) (f7 0 98 38 18 0 20 0) (f7 0 78 18 (-1538) (-20) (-178) 20) (f7 0 18 (-2) 18 0 20 0) (f7 0 (-2) (-62) (-2) 18 18 0) (f7 0 0 (-2) (-22) (-42) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 222 182 162 0 0) (f7 0 182 2 102 102 82 0) (f7 0 122 62 (-1046) (-517) 62 42) (f7 0 (-142) 42 22 (-985) 42 62) (f7 0 60 (-518) 20 40 22 0) (f7 0 40 (-28) 40 60 42 0) (f7 0 0 40 20 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 (-19) 61 0 0 0) (f7 0 (-19) 61 141 80 0 0) (f7 0 61 141 221 160 80 (-966)) (f7 0 141 61 (-688) 240 160 240) (f7 0 38 118 198 138 58 0) (f7 0 (-42) 38 48 58 (-326) 0) (f7 0 0 (-32) (-720) (-1094) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 163 173 173 0 0) (f7 0 163 83 (-458) 102 182 0) (f7 0 61 (-19) (-58) 22 80 160) (f7 0 (-19) (-1683) (-2259) 80 0 80) (f7 0 61 (-19) (-80) 0 80 0) (f7 0 141 61 0 80 160 0) (f7 0 0 141 80 160 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 240 192 240 0 0) (f7 0 624 480 432 480 624 0) (f7 0 960 816 768 816 960 1200) (f7 0 1392 1248 1200 1248 1392 1632) (f7 0 1920 1776 1728 1776 1920 0) (f7 0 2544 2400 2352 2400 2544 0) (f7 0 0 3120 3072 3120 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 3200 3136 3200 0 0) (f7 0 2560 2368 2304 2368 2560 0) (f7 0 1856 1664 1600 1664 1856 2176) (f7 0 1280 1088 1024 1088 1280 1600) (f7 0 832 640 576 640 832 0) (f7 0 512 320 256 320 512 0) (f7 0 0 0 64 128 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-643) (-605) 576 0 0) (f7 0 371 (-1254) (-1453) 256 192 0) (f7 0 (-966) 320 128 64 0 64) (f7 0 (-1315) 128 (-4304) (-3392) (-64) 0) (f7 0 (-726) (-2877) (-3488) (-2576) (-128) 0) (f7 0 320 128 (-64) (-128) 64 0) (f7 0 0 64 0 64 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 960 640 (-397) 0 0) (f7 0 (-326) 640 (-2150) 128 64 0) (f7 0 640 (-3261) 128 (-64) (-1331) (-64)) (f7 0 448 128 (-4496) (-128) (-1699) (-128)) (f7 0 384 (-2998) (-128) (-192) (-1219) 0) (f7 0 192 0 (-64) (-128) 64 0) (f7 0 0 (-64) (-128) (-64) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 109 0 (-1206) 0 0) (f7 0 (-586) (-19) 77 0 (-566) 0) (f7 0 (-19) 77 205 128 0 128) (f7 0 77 (-192) (-448) (-192) 93 221) (f7 0 (-42) 77 205 106 (-22) 0) (f7 0 (-170) (-42) 32 (-22) (-598) 0) (f7 0 0 (-170) (-96) 32 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-32) 96 170 0 0) (f7 0 32 22 (-77) 42 170 0) (f7 0 22 (-470) (-205) (-77) 42 0) (f7 0 (-93) (-918) (-77) 51 (-86) 51) (f7 0 0 (-128) (-205) (-470) 19 0) (f7 0 128 0 (-77) 19 147 0) (f7 0 0 128 0 (-109) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 221 (-662) (-48) 0 0) (f7 0 (-67) 77 198 96 0 0) (f7 0 77 198 342 240 96 240) (f7 0 198 342 0 0 218 0) (f7 0 54 198 342 64 74 0) (f7 0 (-426) 54 96 74 (-70) 0) (f7 0 0 96 (-48) (-70) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 70 48 (-96) 0 0) (f7 0 70 (-74) (-205) (-54) 51 0) (f7 0 (-74) (-662) (-1142) (-198) (-54) 90) (f7 0 (-218) (-1142) (-1622) (-1142) (-198) (-54)) (f7 0 (-96) (-662) (-342) (-198) (-77) 0) (f7 0 0 (-96) (-198) (-77) 67 0) (f7 0 0 48 (-77) (-221) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 176 0 (-685) 0 0) (f7 0 (-144) 32 176 51 (-237) 0) (f7 0 32 (-182) (-534) 227 51 227) (f7 0 3 (-173) (-886) (-534) 195 371) (f7 0 0 (-157) 19 (-157) 19 0) (f7 0 (-176) 0 32 19 (-269) 0) (f7 0 0 (-736) (-630) (-157) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 157 144 176 0 0) (f7 0 157 (-19) (-32) (-122) 176 0) (f7 0 (-19) 157 (-19) 157 0 176) (f7 0 (-352) (-51) (-2010) 173 (-346) 173) (f7 0 (-163) (-227) (-1466) 144 (-32) 0) (f7 0 125 (-51) (-378) (-144) 144 0) (f7 0 0 125 0 (-176) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 (-266) (-266) (-266) (-266) (-266) (-266) (-266)
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 266 266 266 266 266 266 266
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 442 166 304 442 442 442 442
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 (-10) 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-278) (-306) (-390) (-418) (-440) (-316) (-382)
private def a8 : Fin 7 → ℤ := f7 48 116 50 22 0 124 40
private def a9 : Fin 7 → ℤ := f7 19 19 10 10 10 0 0
private def a10 : Fin 7 → ℤ := f7 0 0 (-224) (-262) (-19) (-19) (-19)
private def a11 : Fin 7 → ℤ := f7 0 (-10) (-10) (-10) (-19) (-19) (-19)
private def a12 : Fin 7 → ℤ := f7 19 10 10 10 0 0 0
private def a13 : Fin 7 → ℤ := f7 10 0 0 (-3) (-13) (-10) (-10)
private def b7 : Fin 7 → ℤ := f7 (-61) 84 0 (-28) (-61) 84 18
private def b8 : Fin 7 → ℤ := f7 (-525) (-398) (-464) (-492) (-525) (-380) (-464)
private def b9 : Fin 7 → ℤ := f7 123 408 408 408 408 408 408
private def b10 : Fin 7 → ℤ := f7 (-914) 0 0 (-48) 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 2240 1712 2240 2250 2234 2250 2266
private def a15 : Fin 7 → ℤ := f7 (-10) (-26) (-10) 6 (-16) 0 16
private def a16 : Fin 7 → ℤ := f7 (-22) (-6) 10 (-6) 3 19 3
private def b14 : Fin 7 → ℤ := f7 (-1891) (-947) (-3) 0 16 19 35
private def b15 : Fin 7 → ℤ := f7 (-1926) (-982) (-38) (-35) (-19) (-16) 0
private def b16 : Fin 7 → ℤ := f7 (-54) (-38) (-35) (-19) (-16) (-32) 3
private def a17 : Fin 7 → ℤ := f7 19 3 0 (-3) (-22) (-22) (-26)
private def a18 : Fin 7 → ℤ := f7 22 6 (-1107) (-1594) (-16) (-19) (-22)
private def a19 : Fin 7 → ℤ := f7 19 3 0 (-3) (-19) (-22) (-26)
private def a20 : Fin 7 → ℤ := f7 (-42) 6 3 0 (-16) (-19) (-723)
private def b17 : Fin 7 → ℤ := f7 (-19) (-10) (-10) 0 10 10 19
private def b18 : Fin 7 → ℤ := f7 (-19) (-10) 0 (-38) 10 19 19
private def b19 : Fin 7 → ℤ := f7 (-19) 10 19 19 29 38 38
private def b20 : Fin 7 → ℤ := f7 (-144) 0 0 10 19 19 10
private def a21 : Fin 7 → ℤ := f7 1146 586 1146 1146 1146 1146 1146
private def a22 : Fin 7 → ℤ := f7 (-1146) (-1146) (-1146) (-1146) (-1146) (-1146) (-1146)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 (-10) 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 1533 1501 1456 64 275 1459 1491
private def a26 : Fin 7 → ℤ := f7 938 970 973 1005 960 928 0
private def a27 : Fin 7 → ℤ := f7 42 74 77 109 64 32 0
private def a28 : Fin 7 → ℤ := f7 (-45) (-112) (-144) (-154) (-650) (-118) (-86)
private def b25 : Fin 7 → ℤ := f7 461 0 416 458 435 413 390
private def b26 : Fin 7 → ℤ := f7 26 67 (-19) 22 0 (-22) (-45)
private def b27 : Fin 7 → ℤ := f7 (-1341) (-1363) (-1386) (-1408) (-1430) (-1453) (-1475)
private def b28 : Fin 7 → ℤ := f7 1235 1395 1453 1430 1408 1386 1363
private def a29 : Fin 7 → ℤ := f7 128 93 0 0 (-45) 51 (-877)
private def a30 : Fin 7 → ℤ := f7 32 32 (-61) (-96) (-96) 0 (-45)
private def a31 : Fin 7 → ℤ := f7 45 0 (-96) (-93) (-128) (-32) (-32)
private def b29 : Fin 7 → ℤ := f7 (-1382) (-1350) (-1363) (-1427) (-1363) (-1331) (-1344)
private def b30 : Fin 7 → ℤ := f7 13 77 (-19) 0 0 96 32
private def b31 : Fin 7 → ℤ := f7 (-288) 192 128 115 147 211 147
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a26 (xIdx s) + b26 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m5 s
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 13 => m7 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m8 s + a3 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 15 => m1 s + m9 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 22 => m15 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m2 s + m10 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m6 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m12 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | 37 => m14 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b31 (yIdx s)
  | 45 => m16 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 21 && s.val != 28 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 5 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 40 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 20 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 141 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 12 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 16 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -128 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 7 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -291 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, 6, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2250 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, 4, fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 4 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 10, fun _ => 0), (6, a22, (-6), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a25, (-8), fun _ => 0), (4, a26, 2, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 2452 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 442 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 7 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -19 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 4, fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 2 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 31 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, 0, fun _ => 0), (6, b22, 4, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 0, fun _ => 0), (4, b26, (-6), fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 436 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -1139 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 275388 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 178137 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 453525 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 5 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 40 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m5 (q 10) + m6 (q 32)) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 141 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m7 (q 13) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m8 (q 14) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -128 := by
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
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (7 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2) ≤ -291 := by
    convert chainVal_zero_le_dpList xq sx1 (-291) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (4 * Sx q 4 ^ 2) ≤ 2250 := by
    convert chainVal_zero_le_dpList xq sx2 2250 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (4 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 2452 := by
    convert chainVal_zero_le_dpList xq sx5 2452 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 442 := by
    convert chainVal_zero_le_dpList yq sy0 442 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (7 * Sy q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (4 * Sy q 4 ^ 2) ≤ -19 := by
    convert chainVal_zero_le_dpList yq sy2 (-19) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (2 * Sy q 7 ^ 2) ≤ 31 := by
    convert chainVal_zero_le_dpList yq sy3 31 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 436 := by
    convert chainVal_zero_le_dpList yq sy5 436 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -1139 := by
    convert chainVal_zero_le_dpList yq sy6 (-1139) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 10) + m6 (q 32)) + (m7 (q 13)) + (m8 (q 14)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a26 (xq 4) + b26 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m5 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + (m7 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m8 (q 14) + a3 (xq 14) + a11 (xq 14) + a25 (xq 14) + b3 (yq 14) + b11 (yq 14) + b25 (yq 14)) + (m1 (q 15) + m9 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + 0 + (m15 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m10 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m6 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m12 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a28 (xq 34) + b19 (yq 34) + b23 (yq 34) + b28 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 5 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 7 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2 + 4 * Sx q 4 ^ 2 + 4 * Sx q 7 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 7 * Sy q 9 ^ 2 + 4 * Sy q 4 ^ 2 + 2 * Sy q 7 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 208 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 12627 13395 12173 14872 0 0 0) (f7 17424 0 20000 14035 33488 0 0) (f7 22560 0 14035 33904 13427 34320 30576) (f7 21280 14131 57888 32463 15836 0 32656) (f7 12627 40976 12627 0 30054 14803 0) (f7 58464 12627 16051 15167 39312 12627 59040) (f7 12627 25120 35568 16947 12627 64800 14196)
private def V : Fin 49 → ℤ := f49 (f7 0 0 1948 0 1773 0 0) (f7 0 (-1971) (-6915) (-8467) (-7043) (-2099) 0) (f7 0 (-6915) (-11059) (-11843) (-11059) (-7043) 2032) (f7 0 (-8374) (-11843) (-12627) (-11843) (-8467) (-128)) (f7 0 (-6915) (-11059) (-11843) (-11059) (-7043) 0) (f7 0 (-1971) (-6915) (-8467) (-7043) (-2099) 0) (f7 0 0 0 0 2288 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 288 128 0 0 0) (f7 0 544 320 160 64 0 0) (f7 0 640 416 256 160 128 160) (f7 0 800 576 416 320 288 320) (f7 0 1024 800 640 544 512 0) (f7 0 1312 1088 928 832 800 0) (f7 0 0 0 1280 1184 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 1600 1024 576 0 0) (f7 0 (-2373) 1280 704 256 (-64) 0) (f7 0 1536 1088 512 (-5789) (-256) (-448)) (f7 0 1088 640 320 0 (-320) (-512)) (f7 0 768 320 0 (-192) (-256) 0) (f7 0 576 128 (-192) (-384) (-448) 0) (f7 0 0 0 (-256) (-448) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 23128 22680 22232 0 0) (f7 0 19939 22680 22232 21912 21592 0) (f7 0 17595 15275 21912 21592 19008 21208) (f7 0 22744 22168 21720 14427 21208 21144) (f7 0 22424 21976 14752 21208 21144 0) (f7 0 22232 21784 21464 21144 20824 0) (f7 0 0 0 21400 21208 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 544 384 288 0 0) (f7 0 352 64 (-32) 0 96 0) (f7 0 64 (-1024) (-320) (-224) 0 (-3)) (f7 0 (-733) (-320) (-416) (-320) (-96) (-99)) (f7 0 64 (-224) (-2304) (-224) 0 0) (f7 0 (-32) (-128) (-640) (-128) 96 0) (f7 0 0 0 (-227) (-288) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 3889 4125 4029 0 0) (f7 0 4029 3741 3645 3741 3680 0) (f7 0 3741 3453 1280 3453 3584 3581) (f7 0 3645 3357 0 3357 3581 3485) (f7 0 3648 2653 3357 3453 3677 0) (f7 0 3552 3456 3453 3549 3773 0) (f7 0 0 0 3357 3453 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 (-1743) (-32) (-1568) 0 0) (f7 0 (-160) 0 128 128 (-32) 0) (f7 0 0 160 320 160 128 0) (f7 0 35 0 0 0 128 0) (f7 0 0 160 (-768) (-128) 128 0) (f7 0 (-160) 0 160 128 (-544) 0) (f7 0 0 0 0 (-32) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 32 0 160 0 0) (f7 0 32 (-128) (-160) (-704) 160 0) (f7 0 (-128) 32 0 (-2496) (-704) 160) (f7 0 (-1309) (-3648) (-4800) (-3648) (-35) 125) (f7 0 (-128) (-160) (-3648) (-2496) 0 0) (f7 0 32 (-128) (-160) 0 160 0) (f7 0 0 0 32 160 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 480 384 480 0 0) (f7 0 1248 960 864 960 1248 0) (f7 0 1920 1632 1536 1632 1920 2400) (f7 0 2784 2496 2400 2496 2784 3264) (f7 0 3840 3552 3456 3552 3840 0) (f7 0 5088 4800 4704 4800 5088 0) (f7 0 0 0 6144 6240 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 19447 19627 22051 0 0) (f7 0 22771 22171 21811 21451 20334 0) (f7 0 22171 14342 21211 21091 20971 21091) (f7 0 21811 21211 20851 13742 20851 20971) (f7 0 19835 21091 20731 17747 20731 0) (f7 0 21331 20971 20851 20731 20851 0) (f7 0 0 0 20731 20851 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 17 1320 960 0 0) (f7 0 1920 1320 720 (-2173) 240 0) (f7 0 1320 720 (-7477) 0 (-120) 0) (f7 0 (-4714) 360 (-8845) (-120) (-240) (-120)) (f7 0 (-3312) 240 (-120) (-240) (-120) 0) (f7 0 (-1381) (-120) (-240) (-120) 0 0) (f7 0 0 0 (-360) (-240) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-896) (-2371) (-2848) 0 0) (f7 0 (-1696) (-640) (-384) (-512) (-1568) 0) (f7 0 (-640) (-384) (-128) (-256) (-512) (-256)) (f7 0 (-384) (-128) 256 (-896) (-291) (-2243)) (f7 0 (-640) (-384) (-128) (-256) (-512) 0) (f7 0 (-1696) (-640) (-384) (-512) (-768) 0) (f7 0 0 0 (-512) (-768) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 768 512 768 0 0) (f7 0 768 512 384 640 896 0) (f7 0 512 256 0 (-384) 640 (-35)) (f7 0 291 (-1280) 384 0 384 640) (f7 0 512 256 (-1280) 256 640 0) (f7 0 768 512 384 640 896 0) (f7 0 0 0 317 896 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 576 355 643 0 0) (f7 0 0 288 576 416 128 0) (f7 0 288 576 864 352 416 (-1859)) (f7 0 515 (-224) 576 864 701 (-1059)) (f7 0 288 576 864 576 416 0) (f7 0 0 288 576 416 (-448) 0) (f7 0 0 0 288 128 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-128) (-288) 0 0 0) (f7 0 (-128) (-416) (-576) (-288) 0 0) (f7 0 (-416) (-576) (-864) (-1504) (-288) 0) (f7 0 (-701) (-2464) (-576) (-288) (-515) (-227)) (f7 0 (-416) (-1504) (-2464) (-1504) (-288) 0) (f7 0 (-128) (-416) (-576) (-288) 0 0) (f7 0 0 0 (-355) (-576) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-1199) (-739) 451 0 0) (f7 0 (-256) 224 288 352 0 0) (f7 0 224 576 0 0 352 0) (f7 0 195 928 0 0 288 1056) (f7 0 224 (-96) (-800) (-96) 352 0) (f7 0 (-128) 224 451 352 (-128) 0) (f7 0 0 0 99 (-1539) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-99) 0 0 0) (f7 0 0 (-672) (-451) (-544) 128 0) (f7 0 (-672) (-2144) (-3232) (-2144) (-224) (-259)) (f7 0 (-1085) (-3232) (-4320) (-3232) (-992) 29) (f7 0 (-352) 0 (-3232) (-2144) (-224) 0) (f7 0 0 (-352) (-992) (-224) 128 0) (f7 0 0 0 (-99) (-515) 0 0)
private def a0 : Fin 7 → ℤ := f7 17124 16743 16996 17060 17060 17060 17060
private def a1 : Fin 7 → ℤ := f7 (-381) (-381) (-381) (-381) (-381) (-381) (-2368)
private def a2 : Fin 7 → ℤ := f7 288 288 0 288 0 288 288
private def a3 : Fin 7 → ℤ := f7 12339 12339 12339 12339 11958 12339 12339
private def a4 : Fin 7 → ℤ := f7 (-12627) (-12627) (-12627) (-12627) (-12627) (-12627) (-12627)
private def a5 : Fin 7 → ℤ := f7 0 0 (-236) 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 172 172 0 172 172 172 172
private def b1 : Fin 7 → ℤ := f7 1859 1859 1859 1859 1859 1859 0
private def b2 : Fin 7 → ℤ := f7 (-2147) (-2147) (-2435) (-2147) (-2147) (-2147) (-2147)
private def b3 : Fin 7 → ℤ := f7 288 288 0 288 35 288 288
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 (-512) 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-416) 0 (-288) 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 18070 18070 18070 18070 18070 18070 18070
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 (-256) 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 101 133 165 189 (-2088) 0 277
private def a13 : Fin 7 → ℤ := f7 (-1669) (-1000) (-72) (-48) (-269) 8 40
private def a14 : Fin 7 → ℤ := f7 (-936) (-197) (-165) (-109) (-37) (-5) (-936)
private def b12 : Fin 7 → ℤ := f7 (-104) 0 104 128 232 256 360
private def b13 : Fin 7 → ℤ := f7 (-432) (-328) (-224) (-200) (-96) (-173) 32
private def b14 : Fin 7 → ℤ := f7 (-64) (-32) 0 32 128 160 (-64)
private def a15 : Fin 7 → ℤ := f7 14195 14195 14195 14195 14195 14195 14195
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-5754)
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 (-154) 0 79 175 253 128 428
private def b16 : Fin 7 → ℤ := f7 (-154) 0 96 175 271 349 445
private def b17 : Fin 7 → ℤ := f7 (-489) (-393) (-239) (-143) (-64) 32 111
private def b18 : Fin 7 → ℤ := f7 (-943) (-79) 0 96 175 271 175
private def a19 : Fin 7 → ℤ := f7 (-81) (-166) (-2278) (-247) (-4198) (-247) (-250)
private def a20 : Fin 7 → ℤ := f7 0 (-3) 0 3 0 (-79) (-163)
private def a21 : Fin 7 → ℤ := f7 160 0 3 0 (-3) 0 3
private def a22 : Fin 7 → ℤ := f7 (-236) 0 79 81 79 0 (-79)
private def b19 : Fin 7 → ℤ := f7 17913 17913 18838 18838 18838 18838 18838
private def b20 : Fin 7 → ℤ := f7 (-925) 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 (-925) 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1219)
private def a23 : Fin 7 → ℤ := f7 13779 13843 13820 13884 13820 13843 13779
private def a24 : Fin 7 → ℤ := f7 (-18660) (-18596) (-18620) (-18556) (-18620) (-18596) (-18660)
private def a25 : Fin 7 → ℤ := f7 18620 18556 18579 18515 18492 18556 18620
private def b23 : Fin 7 → ℤ := f7 169 105 41 64 0 23 (-169)
private def b24 : Fin 7 → ℤ := f7 145 81 17 41 (-23) 0 (-192)
private def b25 : Fin 7 → ℤ := f7 256 64 (-128) (-192) (-169) (-233) (-209)
private def a26 : Fin 7 → ℤ := f7 13779 13866 13779 13727 13779 13866 13814
private def a27 : Fin 7 → ℤ := f7 0 87 0 (-52) 0 87 (-93)
private def a28 : Fin 7 → ℤ := f7 0 52 (-140) (-87) 0 52 0
private def b26 : Fin 7 → ℤ := f7 (-12) 87 0 41 116 215 (-1359)
private def b27 : Fin 7 → ℤ := f7 (-99) 0 (-87) (-47) 29 128 41
private def b28 : Fin 7 → ℤ := f7 768 1728 1606 1681 1780 1856 1897
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a23 (xIdx s) + b23 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a15 (xIdx s) + a20 (xIdx s) + b15 (yIdx s) + b20 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m5 s
  | 12 => a26 (xIdx s) + b26 (yIdx s)
  | 13 => m7 s + a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | 15 => m1 s + m8 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a24 (xIdx s) + b24 (yIdx s)
  | 25 => a27 (xIdx s) + b27 (yIdx s)
  | 26 => m4 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m2 s + m9 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m6 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m11 s
  | 34 => a17 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 37 => m13 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 45 => m15 s
  | 48 => a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 21 && s.val != 28 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 5 && s.val == 4)) && (!(i.val == 5 && s.val == 12))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 8 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 20632 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 24 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 3357 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 40 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 24 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 30 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 20611 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 16743 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun _ => 0), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 2 * s ^ 2), (3, a14, 6, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, 4, fun _ => 0), (13, a16, 0, fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 14195 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a19, 10, fun _ => 0), (6, a20, (-6), fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 19 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a23, 0, fun _ => 0), (24, a24, 0, fun _ => 0), (34, a25, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 13844 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a26, 0, fun _ => 0), (25, a27, 0, fun _ => 0), (38, a28, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 13866 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 172 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun _ => 0), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 18070 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 2 * s ^ 2), (3, b14, 0, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 256 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 4, fun _ => 0), (13, b16, 0, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 24 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 128 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b19, 0, fun _ => 0), (6, b20, 4, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 18838 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b23, (-8), fun _ => 0), (24, b24, 0, fun _ => 0), (34, b25, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -168 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b26, 0, fun _ => 0), (25, b27, 0, fun _ => 0), (38, b28, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1897 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 967350 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -194069 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 21) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_5_4 : q 5 ≠ 4) (hne_5_12 : q 5 ≠ 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 5 && (q i).val == 4)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 4) = false := beq_false_of_ne (fun e => hne_5_4 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 5 && (q i).val == 12)) = true := by
      by_cases hi : i = 5
      · subst hi; have : ((q 5).val == 12) = false := beq_false_of_ne (fun e => hne_5_12 (Fin.ext e)); simp [this]
      · have : (i.val == 5) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk14 : i = 14
    · subst hk14; rw [hq14]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 773281 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 20632 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 3357 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m5 (q 10) + m6 (q 32)) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m7 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 30 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 20611 := by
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
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (0) ≤ 16743 := by
    convert chainVal_zero_le_dpList xq sx0 16743 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) - (2 * Sx q 16 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a15 (xq 6) + a16 (xq 13) + a17 (xq 34) + a18 (xq 48)) - (0) ≤ 14195 := by
    convert chainVal_zero_le_dpList xq sx3 14195 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a19 (xq 13) + a20 (xq 6) + a21 (xq 34) + a22 (xq 48)) - (19 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx4 3 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_5 : (a23 (xq 4) + a24 (xq 24) + a25 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 13844 := by
    convert chainVal_zero_le_dpList xq sx5 13844 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 13866 := by
    convert chainVal_zero_le_dpList xq sx6 13866 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 172 := by
    convert chainVal_zero_le_dpList yq sy0 172 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (0) ≤ 18070 := by
    convert chainVal_zero_le_dpList yq sy1 18070 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) - (2 * Sy q 16 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 256 := by
    convert chainVal_zero_le_dpList yq sy2 256 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b15 (yq 6) + b16 (yq 13) + b17 (yq 34) + b18 (yq 48)) - (24 * Sy q 7 ^ 2) ≤ 128 := by
    convert chainVal_zero_le_dpList yq sy3 128 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_4 : (b19 (yq 13) + b20 (yq 6) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 18838 := by
    convert chainVal_zero_le_dpList yq sy4 18838 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 4) + b24 (yq 24) + b25 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -168 := by
    convert chainVal_zero_le_dpList yq sy5 (-168) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 1897 := by
    convert chainVal_zero_le_dpList yq sy6 1897 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_44, Xf_13, Xf_7, Yf_44, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 10) + m6 (q 32)) + (m7 (q 13)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) + (a15 (xq 6) + a16 (xq 13) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 13) + a20 (xq 6) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 4) + a24 (xq 24) + a25 (xq 34)) + (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) + (b15 (yq 6) + b16 (yq 13) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 13) + b20 (yq 6) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 4) + b24 (yq 24) + b25 (yq 34)) + (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a23 (xq 4) + b23 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a15 (xq 6) + a20 (xq 6) + b15 (yq 6) + b20 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m5 (q 10)) + 0 + (a26 (xq 12) + b26 (yq 12)) + (m7 (q 13) + a16 (xq 13) + a19 (xq 13) + b16 (yq 13) + b19 (yq 13)) + 0 + (m1 (q 15) + m8 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a24 (xq 24) + b24 (yq 24)) + (a27 (xq 25) + b27 (yq 25)) + (m4 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m9 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m6 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m11 (q 33)) + (a17 (xq 34) + a21 (xq 34) + a25 (xq 34) + b17 (yq 34) + b21 (yq 34) + b25 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a28 (xq 38) + b5 (yq 38) + b11 (yq 38) + b28 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a18 (xq 48) + a22 (xq 48) + b18 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 24 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 30 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 16 ^ 2 + 8 * Sx q 4 ^ 2 + 19 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 2 * Sy q 16 ^ 2 + 8 * Sy q 4 ^ 2 + 24 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 672 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase g 5 = (1, 5). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 43 = (2, 0) → g 21 = (4, 6) → g 27 = (5, 6) → g 9 = (4, 0) →
  g 7 = (3, 0) → g 14 = (6, 2) → g 5 = (1, 5) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 5 = (0, 4). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 43 = (2, 0) → g 21 = (4, 6) → g 27 = (5, 6) → g 9 = (4, 0) →
  g 7 = (3, 0) → g 14 = (6, 2) → g 5 = (0, 4) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9
  by_cases h7_21 : g 7 = (3, 0)
  · by_cases h14_44 : g 14 = (6, 2)
    · by_cases h5_12 : g 5 = (1, 5)
      · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9 h7_21 h14_44 h5_12
      · by_cases h5_4 : g 5 = (0, 4)
        · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9 h7_21 h14_44 h5_4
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
          have hq43 : q 43 = 14 := Fin.ext (by simp [hq, h43])
          have hq21 : q 21 = 34 := Fin.ext (by simp [hq, h21])
          have hq27 : q 27 = 41 := Fin.ext (by simp [hq, h27])
          have hq9 : q 9 = 28 := Fin.ext (by simp [hq, h9])
          have hq7 : q 7 = 21 := Fin.ext (by simp [hq, h7_21])
          have hq14 : q 14 = 44 := Fin.ext (by simp [hq, h14_44])
          have hne_5_4 : q 5 ≠ 4 := fun e => h5_4 (by
            have hv : 7 * (g 5).1.val + (g 5).2.val = 4 := congrArg Fin.val e
            have hlt := (g 5).2.isLt; ext <;> (try simp) <;> omega)
          have hne_5_12 : q 5 ≠ 12 := fun e => h5_12 (by
            have hv : 7 * (g 5).1.val + (g 5).2.val = 12 := congrArg Fin.val e
            have hlt := (g 5).2.isLt; ext <;> (try simp) <;> omega)
          exact L2.bound q hq7 hq9 hq11 hq14 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_5_4 hne_5_12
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
      have hq43 : q 43 = 14 := Fin.ext (by simp [hq, h43])
      have hq21 : q 21 = 34 := Fin.ext (by simp [hq, h21])
      have hq27 : q 27 = 41 := Fin.ext (by simp [hq, h27])
      have hq9 : q 9 = 28 := Fin.ext (by simp [hq, h9])
      have hq7 : q 7 = 21 := Fin.ext (by simp [hq, h7_21])
      have hne_14_44 : q 14 ≠ 44 := fun e => h14_44 (by
        have hv : 7 * (g 14).1.val + (g 14).2.val = 44 := congrArg Fin.val e
        have hlt := (g 14).2.isLt; ext <;> (try simp) <;> omega)
      exact L1.bound q hq7 hq9 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44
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
    have hq43 : q 43 = 14 := Fin.ext (by simp [hq, h43])
    have hq21 : q 21 = 34 := Fin.ext (by simp [hq, h21])
    have hq27 : q 27 = 41 := Fin.ext (by simp [hq, h27])
    have hq9 : q 9 = 28 := Fin.ext (by simp [hq, h9])
    have hne_7_21 : q 7 ≠ 21 := fun e => h7_21 (by
      have hv : 7 * (g 7).1.val + (g 7).2.val = 21 := congrArg Fin.val e
      have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
    exact L0.bound q hq9 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
