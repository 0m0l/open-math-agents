import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1: splits 7x7 Delacorte subcase with 2 LP leaves. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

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
private def U : Fin 49 → ℤ := f49 (f7 88057 100345 101796 122708 1 1 0) (f7 165864 2 0 111520 535808 0 340480) (f7 1 216923 112634 542464 106400 549120 489216) (f7 340480 110408 926208 106932 138734 0 401920) (f7 88057 655616 88057 226179 1 122112 174634) (f7 935424 88057 138586 0 628992 88057 944640) (f7 88057 522496 569088 159817 88057 1036800 116118)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 109751 141304 0 0) (f7 0 81273 934 (-22784) 0 80242 0) (f7 0 1524 (-62969) (-75513) (-62969) 414 0) (f7 111896 (-21912) (-75513) (-88057) (-75513) (-20879) 110865) (f7 142289 2920 (-62969) (-75513) (-62969) 1810 144401) (f7 0 84980 3335 (-20808) 2400 81865 0) (f7 0 0 147463 115128 149785 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 24529 23028 0 0) (f7 0 23036 18533 17031 18524 20025 0) (f7 0 18533 14029 12528 14029 18524 0) (f7 24537 9309 (-20236) 11027 12528 17023 18813) (f7 23036 18533 0 (-17894) (-646) 18524 20314) (f7 0 17031 15530 9234 15819 20314 0) (f7 0 0 17031 15819 10954 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 37704 45320 0 0) (f7 0 45328 33262 39324 40817 39316 0) (f7 0 40825 15837 0 36322 37815 0) (f7 40825 36322 34821 33320 34821 39316 38103) (f7 39324 34821 33320 34821 36322 36088 36602) (f7 0 36322 34821 36322 38111 42607 0) (f7 0 0 36322 35109 36610 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 322080 329248 0 0) (f7 0 304672 307744 312864 320032 329248 0) (f7 0 297504 300576 305696 312864 322080 0) (f7 291360 292384 295456 300576 307744 316960 328224) (f7 288288 289312 292384 297504 304672 313888 325152) (f7 0 288288 291360 296480 303648 312864 0) (f7 0 0 292384 297504 304672 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3654) (-24984) 0 0) (f7 0 (-1094) 1466 4026 2400 (-9490) 0) (f7 0 876 (-1094) 1466 (-160) 1986 0) (f7 876 2040 1466 (-23462) (-13222) 496 1986) (f7 (-25968) (-520) (-1094) (-13222) 496 590 3150) (f7 0 1626 (-934) 496 0 (-11113) 0) (f7 0 0 (-31142) (-21592) (-33465) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-496) 934 0 0) (f7 0 (-590) (-496) 2064 1094 520 0) (f7 0 (-496) 2064 1094 (-41649) (-2040) 0) (f7 574 (-20498) 160 (-78178) 1094 (-876) 1684) (f7 3134 (-13878) (-40838) (-59270) (-40838) 1094 3654) (f7 0 2720 160 (-20572) 1094 3654 0) (f7 0 0 7840 6214 8774 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 100352 102400 0 0) (f7 0 81920 75776 73728 75776 81920 0) (f7 0 59392 53248 51200 53248 59392 0) (f7 51200 40960 34816 32768 34816 40960 51200) (f7 36864 26624 20480 18432 20480 26624 36864) (f7 0 16384 10240 8192 10240 16384 0) (f7 0 0 4096 2048 4096 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 1563 10966 0 0) (f7 0 17545 (-37801) (-48281) (-34544) (-6792) 0) (f7 0 (-23270) 6579 (-102521) (-78544) 1097 0) (f7 13485 (-36587) (-105075) 0 (-1097) 0 1097) (f7 10195 (-26786) (-82986) (-1097) (-2193) (-1097) 2193) (f7 0 3615 (-36829) (-771) (-1097) 1422 0) (f7 0 0 1422 326 1422 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 12833 9543 0 0) (f7 0 18316 (-28044) (-38525) (-24788) 2964 0) (f7 0 (-24693) (-82289) (-103944) 771 (-35357) 0) (f7 12062 (-38009) 3290 (-128152) (-326) (-1422) (-326)) (f7 8773 (-28208) (-84409) (-106063) (-82086) (-38872) 771) (f7 0 2193 (-38251) (-2193) (-1097) 2193 0) (f7 0 0 0 (-1097) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-35761) (-46578) 0 0) (f7 0 (-28019) (-9888) (-6905) (-8953) (-13049) 0) (f7 0 (-10478) (-6382) (-2809) (-5272) (-9368) 0) (f7 (-37906) (-7778) (-3682) 8192 (-4096) (-8192) (-36875)) (f7 (-47562) (-11874) (-8192) (-16384) (-7258) (-10764) (-49675)) (f7 0 (-12686) (-12288) (-8192) (-11354) (-28611) 0) (f7 0 0 (-52736) (-12288) (-8192) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 12288 5384 0 0) (f7 0 14860 11354 8192 12288 12686 0) (f7 0 10764 0 (-4096) 0 11874 0) (f7 12288 8192 (-19719) 0 (-4096) 7778 8943) (f7 4399 9368 0 (-4096) (-5383) 10478 2287) (f7 0 13049 8953 6905 9888 13984 0) (f7 0 0 (-775) 4680 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 2400 7008 0 0) (f7 0 (-3142) 1466 3424 2400 (-2208) 0) (f7 0 876 5484 10682 90 1986 0) (f7 (-2056) 2552 (-9126) 1448 6056 1520 (-21425)) (f7 (-31088) (-520) 1448 (-9126) 1448 590 (-33201)) (f7 0 (-5128) (-934) 1448 0 (-14185) 0) (f7 0 0 (-36262) (-3160) (-38585) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 3160 5542 0 0) (f7 0 4018 0 (-4186) 934 5128 0) (f7 0 (-590) (-1448) 3160 (-19808) 520 0) (f7 3088 (-5058) (-35168) (-6074) (-35168) (-2552) 2056) (f7 2622 (-1986) (-19808) (-35168) (-19808) (-876) 3732) (f7 0 2208 (-2400) (-6074) (-1466) 3142 0) (f7 0 0 (-7008) (-2400) (-9331) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 5377 3000 0 0) (f7 0 (-1217) 7698 7608 8632 3000 0) (f7 0 7698 178 (-11086) 11344 8218 0) (f7 1104 6736 16976 11344 16976 5703 71) (f7 (-14617) 5712 178 (-11086) 178 6822 5703) (f7 0 443 6075 5632 6822 0 0) (f7 0 0 1601 0 (-22113) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-1601) 0 0) (f7 0 (-1190) (-6822) (-5632) (-6075) (-443) 0) (f7 0 (-11581) (-36943) (-54351) (-36943) (-5712) 0) (f7 (-71) (-18097) (-16976) (-71759) (-54351) (-11344) (-1104)) (f7 (-2586) (-8218) (-36943) (-5712) (-36943) (-11867) (-2066)) (f7 0 (-3000) (-13391) (-19201) (-7698) (-2066) 0) (f7 0 0 (-3000) (-5377) (-2066) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 176 705 968 2820 4406 6344
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-278994) (-272879) (-276287) (-272879) (-276733) (-272879) (-272879)
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 107198 107198 103789 107198 105001 107198 107198
private def a5 : Fin 7 → ℤ := f7 165681 165681 165681 165681 165681 165681 165681
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 167107 168679 165055 168676 168059 167508 167980
private def b1 : Fin 7 → ℤ := f7 (-6495) (-315) (-354) (-393) (-433) (-472) (-29312)
private def b2 : Fin 7 → ℤ := f7 (-1821) 197 (-1900) 118 (-1254) 39 0
private def b3 : Fin 7 → ℤ := f7 79 (-22653) 0 (-39) (-79) (-118) (-157)
private def b4 : Fin 7 → ℤ := f7 (-1206) 590 551 511 472 433 393
private def b5 : Fin 7 → ℤ := f7 39 0 (-39) (-79) (-118) (-157) (-197)
private def b6 : Fin 7 → ℤ := f7 0 (-118) (-3119) (-118) (-157) (-197) (-236)
private def a7 : Fin 7 → ℤ := f7 400340 399899 399389 398949 398438 397998 397557
private def a8 : Fin 7 → ℤ := f7 580 140 (-371) (-811) (-1252) (-1762) (-2202)
private def a9 : Fin 7 → ℤ := f7 4880 4405 3929 3454 3118 2643 (-29827)
private def a10 : Fin 7 → ℤ := f7 475 0 (-475) (-951) (-1426) (-1832) (-2307)
private def a11 : Fin 7 → ℤ := f7 (-1426) (-1832) (-2307) (-2782) (-3258) (-3733) (-4069)
private def a12 : Fin 7 → ℤ := f7 1762 1287 811 475 0 (-475) (-1902)
private def a13 : Fin 7 → ℤ := f7 1762 1287 811 336 0 (-475) (-951)
private def b7 : Fin 7 → ℤ := f7 4 0 (-4) 0 (-4) 0 (-4)
private def b8 : Fin 7 → ℤ := f7 4 0 (-4) 0 (-4) 0 (-4)
private def b9 : Fin 7 → ℤ := f7 (-118) (-79) (-118) (-79) (-39) 0 (-179)
private def b10 : Fin 7 → ℤ := f7 (-236) (-197) (-6795) (-118) (-79) (-118) (-79)
private def b11 : Fin 7 → ℤ := f7 (-2067) (-118) (-79) (-39) 0 (-319) (-358)
private def b12 : Fin 7 → ℤ := f7 118 157 118 157 197 236 275
private def b13 : Fin 7 → ℤ := f7 (-118) (-157) (-118) (-79) (-39) 0 (-39)
private def a14 : Fin 7 → ℤ := f7 5492 2271 (-2119) (-2487) 0 (-1102) 2119
private def a15 : Fin 7 → ℤ := f7 5342 (-9058) (-2270) (-2638) (-150) (-1252) 1969
private def a16 : Fin 7 → ℤ := f7 3956 0 (-1536) 0 583 (-953) 583
private def a17 : Fin 7 → ℤ := f7 (-2631) (-1095) (-583) (-1467) (-1979) (-1467) (-14848)
private def b14 : Fin 7 → ℤ := f7 1795 (-7456) 3274 353 951 4318 7684
private def b15 : Fin 7 → ℤ := f7 (-5889) (-15140) (-4410) (-7331) (-6733) (-3366) 0
private def b16 : Fin 7 → ℤ := f7 1024 671 (-1299) (-787) (-1364) 2408 2055
private def b17 : Fin 7 → ℤ := f7 (-7168) 512 1614 500 2548 1622 (-8617)
private def a18 : Fin 7 → ℤ := f7 8182 3574 2038 1536 0 (-502) (-8182)
private def a19 : Fin 7 → ℤ := f7 18403 10723 6115 4579 4076 2540 2038
private def a20 : Fin 7 → ℤ := f7 6646 2038 502 0 (-1536) (-2038) (-21494)
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 (-2340) 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 114582 112906 114582 114582 114582 114582 114582
private def a22 : Fin 7 → ℤ := f7 (-1676) (-8666) (-1676) (-1676) (-1676) (-1676) (-1676)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 (-1578) (-1022) (-934) (-88) 0 88 934
private def b22 : Fin 7 → ℤ := f7 (-934) (-846) (-759) 88 176 731 1110
private def b23 : Fin 7 → ℤ := f7 (-1868) (-1022) (-934) (-88) 0 88 (-2451)
private def a24 : Fin 7 → ℤ := f7 5929 5407 4941 4419 3952 3431 2964
private def a25 : Fin 7 → ℤ := f7 466 0 (-522) (-988) (-1510) (-1976) (-2498)
private def a26 : Fin 7 → ℤ := f7 988 (-14131) 0 (-466) (-988) (-1454) (-1976)
private def a27 : Fin 7 → ℤ := f7 2443 1976 1454 988 466 0 (-10519)
private def a28 : Fin 7 → ℤ := f7 (-1510) (-2534) (-1510) (-1976) (-2498) (-2964) (-3486)
private def b24 : Fin 7 → ℤ := f7 211502 210478 210585 208871 208262 191258 207345
private def b25 : Fin 7 → ℤ := f7 84932 110741 109717 109824 108800 108907 107608
private def b26 : Fin 7 → ℤ := f7 (-114790) (-115814) (-117112) (-118136) (-118029) (-137274) (-118946)
private def b27 : Fin 7 → ℤ := f7 2292 1833 809 917 (-107) 0 (-1299)
private def b28 : Fin 7 → ℤ := f7 9229 7930 6906 5882 5990 4966 5073
private def a29 : Fin 7 → ℤ := f7 2324 2061 615 0 (-615) 85 (-1008)
private def a30 : Fin 7 → ℤ := f7 3684 3069 1623 1008 746 1446 0
private def a31 : Fin 7 → ℤ := f7 160661 160046 159431 157984 157722 158423 157808
private def b29 : Fin 7 → ℤ := f7 106231 108952 107105 107763 107105 107919 109325
private def b30 : Fin 7 → ℤ := f7 (-501) 157 (-1690) (-1033) (-1534) 1188 530
private def b31 : Fin 7 → ℤ := f7 (-373) (-1031) (-1562) (-2220) (-4011) 0 658
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a25 (xIdx s) + b25 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m2 s + a26 (xIdx s) + b26 (yIdx s)
  | 10 => m3 s
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m4 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m9 s
  | 34 => a19 (xIdx s) + a22 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b22 (yIdx s) + b28 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b31 (yIdx s)
  | 45 => m13 s
  | 48 => a20 (xIdx s) + a23 (xIdx s) + b20 (yIdx s) + b23 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 20 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 64 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 375 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 53644 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 256 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 287264 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 640 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 512 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 274 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 10 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 1152 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 1408 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 44 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 8 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 8 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 118 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 398009 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 237 * s ^ 2), (7, a16, 0, fun s => 256 * s ^ 2), (3, a17, 2, fun s => 128 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -1071 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-8), fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 384 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 2039 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a21, (-8), fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 112906 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a24, (-8), fun _ => 0), (4, a25, 0, fun _ => 0), (9, a26, 0, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 256 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 768 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 161493 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 128 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 9 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 167474 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 8 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 9 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -33 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 237 * s ^ 2), (7, b16, 2, fun s => 256 * s ^ 2), (3, b17, 8, fun s => 128 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 14 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 2, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b21, 2, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 211 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -932 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b24, 0, fun _ => 0), (4, b25, 0, fun _ => 0), (9, b26, 0, fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 256 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 210585 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 768 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 107920 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 12366867 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 786211 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 9 && (q i).val == 28)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 28) = false := beq_false_of_ne (fun e => hne_9_28 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 64 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 64 * (∑ i : Fin 49, W i * R (q i)) ≤ 13153078 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 64 * W i * R (q i)) = 64 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 375 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 53644 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 287264 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m3 (q 10) + m4 (q 32)) - 640 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_15 : m5 (q 14) - 512 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 274 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 10 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (44 * Sx q 6 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList xq sx0 8 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (8 * Sx q 9 ^ 2 + 118 * Sx q 3 ^ 2) ≤ 398009 := by
    convert chainVal_zero_le_dpList xq sx1 398009 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (237 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2) ≤ -1071 := by
    convert chainVal_zero_le_dpList xq sx2 (-1071) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) - (384 * Sx q 7 ^ 2) ≤ 2039 := by
    convert chainVal_zero_le_dpList xq sx3 2039 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a21 (xq 6) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 112906 := by
    convert chainVal_zero_le_dpList xq sx4 112906 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) - (256 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (768 * Sx q 13 ^ 2) ≤ 161493 := by
    convert chainVal_zero_le_dpList xq sx6 161493 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (128 * Sy q 6 ^ 2 + 9 * Sy q 3 ^ 2) ≤ 167474 := by
    convert chainVal_zero_le_dpList yq sy0 167474 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (8 * Sy q 9 ^ 2 + 9 * Sy q 3 ^ 2) ≤ -33 := by
    convert chainVal_zero_le_dpList yq sy1 (-33) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (237 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2) ≤ 14 := by
    convert chainVal_zero_le_dpList yq sy2 14 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) - (211 * Sy q 7 ^ 2) ≤ -932 := by
    convert chainVal_zero_le_dpList yq sy4 (-932) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b24 (yq 14) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34)) - (256 * Sy q 5 ^ 2) ≤ 210585 := by
    convert chainVal_zero_le_dpList yq sy5 210585 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (768 * Sy q 13 ^ 2) ≤ 107920 := by
    convert chainVal_zero_le_dpList yq sy6 107920 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_20, Xf_2, Xf_42, Yf_20, Yf_2, Yf_42]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10) + m4 (q 32)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 6) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 14) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a25 (xq 4) + b25 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a21 (xq 6) + b18 (yq 6) + b21 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a26 (xq 9) + b26 (yq 9)) + (m3 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + 0 + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a24 (xq 14) + b3 (yq 14) + b11 (yq 14) + b24 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m4 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m9 (q 33)) + (a19 (xq 34) + a22 (xq 34) + a28 (xq 34) + b19 (yq 34) + b22 (yq 34) + b28 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a20 (xq 48) + a23 (xq 48) + b20 (yq 48) + b23 (yq 48)) = _; abel
  have hbud : (375 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 256 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 640 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 512 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 274 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 44 * Sx q 6 ^ 2 + 8 * Sx q 9 ^ 2 + 118 * Sx q 3 ^ 2 + 237 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2 + 384 * Sx q 7 ^ 2 + 256 * Sx q 5 ^ 2 + 768 * Sx q 13 ^ 2 + 128 * Sy q 6 ^ 2 + 9 * Sy q 3 ^ 2 + 8 * Sy q 9 ^ 2 + 9 * Sy q 3 ^ 2 + 237 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2 + 211 * Sy q 7 ^ 2 + 256 * Sy q 5 ^ 2 + 768 * Sy q 13 ^ 2) + 11264 ≤ 64 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 5359 5743 0 14146 0 0 14842) (f7 0 1 0 6133 16744 6009 1) (f7 0 1 5871 16952 5986 17160 15288) (f7 10640 6066 28944 6529 6896 0 12560) (f7 5359 20488 5359 9657 7663 6657 7592) (f7 29232 5359 6862 7502 19656 5359 29520) (f7 5359 16328 17784 7497 5359 32400 6141)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 928 1915 0 0) (f7 0 43 (-2514) (-3277) (-2584) 0 0) (f7 0 (-2513) (-4575) (-4967) (-4575) (-2577) 1854) (f7 980 (-3241) (-4967) (-5359) (-4967) (-3284) 903) (f7 1996 (-2510) (-4575) (-4967) (-4575) (-2572) 1854) (f7 0 54 (-2503) (-3266) (-2573) 11 0) (f7 0 0 1990 953 2015 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 7813 7765 0 0) (f7 0 8021 7909 7829 7781 7765 0) (f7 0 8069 7957 7877 7829 7813 7829) (f7 8293 8149 8037 7957 7909 7893 7909) (f7 8405 8261 8149 8069 8021 8005 8021) (f7 0 8405 8293 8213 8165 8149 0) (f7 0 0 8469 8389 8341 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 322 276 0 0) (f7 0 55 231 185 140 94 0) (f7 0 231 94 49 94 49 43) (f7 215 (-207) (-1083) 3 49 94 89) (f7 185 49 3 49 94 140 134) (f7 0 51 6 51 137 273 0) (f7 0 0 0 46 91 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 141 273 0 0) (f7 0 273 137 (-90) 137 182 0) (f7 0 137 0 (-1059) 0 137 182) (f7 276 91 (-46) (-91) (-46) 91 176) (f7 230 94 0 (-46) 0 133 179) (f7 0 139 94 88 133 179 0) (f7 0 0 139 133 88 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 15100 15324 0 0) (f7 0 14556 14652 14812 15036 15324 0) (f7 0 14332 14428 14588 14812 15100 15452) (f7 14140 14172 14268 14428 14652 14940 15292) (f7 14044 14076 14172 14332 14556 14844 15196) (f7 0 14044 14140 14300 14524 14812 0) (f7 0 0 14172 14332 14556 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-80) 0 0) (f7 0 (-114) (-34) 80 12 (-68) 0) (f7 0 (-34) 46 0 (-1) 5 (-867)) (f7 (-705) (-44) (-34) (-114) (-81) (-1) 5) (f7 (-44) (-44) (-114) (-81) (-1) (-1) 79) (f7 0 10 (-70) (-1) 79 79 0) (f7 0 0 (-1002) (-677) 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 1 70 0 0) (f7 0 1 1 81 114 44 0) (f7 0 1 81 114 34 44 124) (f7 75 (-5) 1 0 (-46) 34 114) (f7 148 68 (-12) (-80) 0 114 194) (f7 0 148 (-339) 0 80 194 0) (f7 0 0 160 80 160 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 3136 3200 0 0) (f7 0 2560 2368 2304 2368 2560 0) (f7 0 1856 1664 1600 1664 1856 2176) (f7 1600 1280 1088 1024 1088 1280 1600) (f7 1152 832 640 576 640 832 1152) (f7 0 512 320 256 320 512 0) (f7 0 0 128 64 128 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 603 452 0 0) (f7 0 754 503 352 201 151 0) (f7 0 503 (-2766) 101 (-2741) (-1018) 50) (f7 503 251 101 (-50) (-101) (-1396) 0) (f7 352 101 (-50) (-101) (-151) (-1023) 50) (f7 0 50 (-101) (-151) (-101) (-50) 0) (f7 0 0 (-50) (-101) (-50) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 603 452 0 0) (f7 0 (-322) (-1271) 352 (-1175) (-310) 0) (f7 0 (-1322) (-2766) (-3479) (-2741) (-1288) 50) (f7 (-100) (-1678) (-3458) (-4171) (-3433) (-50) 0) (f7 352 101 (-50) (-101) (-50) 0 50) (f7 0 50 (-1282) (-151) (-101) 50 0) (f7 0 0 (-50) (-101) (-50) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-117) 11 0 0) (f7 0 (-53) (-117) 11 (-46) (-174) 0) (f7 0 (-115) 0 0 71 (-54) (-182)) (f7 (-1019) 7 128 0 (-57) 56 (-72)) (f7 (-1387) (-121) 0 (-256) 71 (-57) 0) (f7 0 (-249) (-128) 0 (-57) (-698) 0) (f7 0 0 0 24 71 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-24) 0 0 0) (f7 0 185 57 0 128 249 0) (f7 0 57 (-71) (-850) 0 121 (-111)) (f7 72 (-56) 57 (-1298) (-850) (-7) 121) (f7 182 54 (-71) (-850) 0 115 (-111)) (f7 0 174 46 (-11) 117 53 0) (f7 0 0 (-11) 117 245 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-72) (-146) 0 0) (f7 0 (-104) (-72) 72 (-2) (-146) 0) (f7 0 (-72) 72 (-339) (-51) (-9) 18) (f7 (-846) 61 (-72) (-627) 216 18 (-126)) (f7 (-1182) (-76) (-51) (-72) 72 (-13) (-1040)) (f7 0 (-600) (-83) 0 (-13) (-157) 0) (f7 0 0 (-1176) (-144) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 144 (-56) 0 0) (f7 0 157 13 0 83 220 0) (f7 0 13 (-72) 72 51 76 5) (f7 126 (-132) (-1022) (-72) 72 (-61) 83) (f7 (-137) 9 (-72) 72 (-72) 72 216) (f7 0 146 2 (-72) 72 104 0) (f7 0 0 146 72 216 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 11 62 0 0) (f7 0 (-8) 168 187 238 62 0) (f7 0 167 344 0 414 231 55) (f7 (-25) 151 591 767 0 194 18) (f7 (-12) 164 333 0 403 227 194) (f7 0 (-12) 157 176 227 51 0) (f7 0 0 (-19) 0 176 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 19 0 0) (f7 0 (-51) (-227) (-176) (-157) 12 0) (f7 0 (-227) (-415) (-1594) (-1050) (-239) 12) (f7 (-18) (-194) (-591) (-2138) (-591) (-415) 25) (f7 (-55) (-238) (-1050) (-1594) (-1050) (-239) 9) (f7 0 (-62) (-314) (-187) (-168) 8 0) (f7 0 0 (-62) (-11) 8 0 0)
private def a0 : Fin 7 → ℤ := f7 0 (-16) (-7) (-101) (-196) (-18) (-22)
private def a1 : Fin 7 → ℤ := f7 4930 5892 5888 5885 5881 5877 5874
private def a2 : Fin 7 → ℤ := f7 11 7 (-16) 0 (-97) (-7) (-11)
private def a3 : Fin 7 → ℤ := f7 (-12789) (-12792) (-12796) (-12799) (-12803) (-12806) (-12810)
private def a4 : Fin 7 → ℤ := f7 6922 6918 6915 6911 6908 6904 6900
private def a5 : Fin 7 → ℤ := f7 39 36 32 29 25 22 18
private def a6 : Fin 7 → ℤ := f7 4 0 (-4) (-7) (-11) (-14) (-18)
private def b0 : Fin 7 → ℤ := f7 0 0 0 (-24) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-119) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-6) (-7) (-8) (-7) (-8) 0 (-1)
private def a8 : Fin 7 → ℤ := f7 5 4 2 4 2 10 9
private def a9 : Fin 7 → ℤ := f7 (-11) (-8) (-7) (-4) 0 (-4) (-4)
private def a10 : Fin 7 → ℤ := f7 0 1 4 1 1 4 8
private def a11 : Fin 7 → ℤ := f7 (-12) (-11) (-11) (-7) (-7) (-4) 0
private def a12 : Fin 7 → ℤ := f7 (-7) (-4) (-3) (-7) (-3) (-3) (-7)
private def a13 : Fin 7 → ℤ := f7 (-1) (-4) (-4) 0 0 4 7
private def b7 : Fin 7 → ℤ := f7 6803 7006 6944 7006 7003 7009 7007
private def b8 : Fin 7 → ℤ := f7 (-1) (-3) (-6) (-3) (-6) 0 (-2)
private def b9 : Fin 7 → ℤ := f7 (-20) (-48) (-10) (-15) (-10) (-5) (-10)
private def b10 : Fin 7 → ℤ := f7 (-10) (-15) (-539) (-5) 0 (-5) 0
private def b11 : Fin 7 → ℤ := f7 (-10) (-5) 0 (-5) 0 (-5) (-10)
private def b12 : Fin 7 → ℤ := f7 0 5 0 5 0 5 10
private def b13 : Fin 7 → ℤ := f7 (-5) 0 (-5) 0 (-5) 0 5
private def a14 : Fin 7 → ℤ := f7 76 0 76 0 76 0 76
private def a15 : Fin 7 → ℤ := f7 0 (-76) 0 (-76) 0 (-76) 0
private def a16 : Fin 7 → ℤ := f7 11 (-51) (-99) (-51) (-99) (-51) (-14)
private def a17 : Fin 7 → ℤ := f7 (-18) (-65) (-18) (-66) (-21) 16 64
private def b14 : Fin 7 → ℤ := f7 9528 9176 9585 9530 9560 9319 9620
private def b15 : Fin 7 → ℤ := f7 (-21) (-22) 4 (-51) (-21) 9 39
private def b16 : Fin 7 → ℤ := f7 7783 7799 7757 7773 7841 7909 7925
private def b17 : Fin 7 → ℤ := f7 (-7783) (-7735) (-7687) (-7639) (-7559) (-7447) (-7335)
private def a18 : Fin 7 → ℤ := f7 (-557) 8 6 3 0 (-3) (-581)
private def a19 : Fin 7 → ℤ := f7 8 6 3 (-471) (-471) (-6) (-8)
private def a20 : Fin 7 → ℤ := f7 11 8 6 3 0 (-3) (-6)
private def a21 : Fin 7 → ℤ := f7 11 14 11 8 6 3 (-17)
private def b18 : Fin 7 → ℤ := f7 (-546) 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 8951 8711 8099 8519 8567 8711 8951
private def a23 : Fin 7 → ℤ := f7 (-8519) (-8519) (-8519) (-8519) (-8519) (-8519) (-8519)
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 (-562) 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 547 (-41) 737 301 0 (-205) (-353)
private def b23 : Fin 7 → ℤ := f7 (-207) (-172) (-177) (-141) (-106) (-110) (-75)
private def b24 : Fin 7 → ℤ := f7 4 0 35 71 66 102 137
private def b25 : Fin 7 → ℤ := f7 (-102) 4 0 35 71 66 102
private def a26 : Fin 7 → ℤ := f7 39 7 33 1 28 (-4) 22
private def a27 : Fin 7 → ℤ := f7 (-799) 6 (-26) 0 (-32) (-6) (-38)
private def a28 : Fin 7 → ℤ := f7 0 (-32) (-6) (-38) (-11) (-43) (-17)
private def a29 : Fin 7 → ℤ := f7 (-71) (-44) (-76) (-50) (-82) (-55) (-87)
private def a30 : Fin 7 → ℤ := f7 76 44 71 39 65 33 60
private def b26 : Fin 7 → ℤ := f7 21920 21926 21950 21928 21925 21320 21924
private def b27 : Fin 7 → ℤ := f7 5140 5961 5967 5992 5979 6004 5978
private def b28 : Fin 7 → ℤ := f7 (-6029) (-6055) (-6145) (-6268) (-6055) (-6068) (-6043)
private def b29 : Fin 7 → ℤ := f7 (-524) (-518) (-512) (-487) (-500) (-475) (-501)
private def b30 : Fin 7 → ℤ := f7 526 500 489 475 500 487 512
private def a31 : Fin 7 → ℤ := f7 (-24) (-11) (-37) (-23) (-37) (-22) (-35)
private def a32 : Fin 7 → ℤ := f7 11 24 (-1) 6 (-1) 13 0
private def a33 : Fin 7 → ℤ := f7 23 3 11 (-2) 11 (-1) 12
private def b31 : Fin 7 → ℤ := f7 (-56) (-24) (-37) 0 (-13) 19 30
private def b32 : Fin 7 → ℤ := f7 (-24) 13 0 13 24 56 43
private def b33 : Fin 7 → ℤ := f7 (-43) (-56) (-127) (-31) (-78) (-13) 24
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
  | 13 => a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a11 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b26 (yIdx s)
  | 15 => m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a29 (xIdx s) + b29 (yIdx s)
  | 25 => a32 (xIdx s) + b32 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m10 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a30 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b30 (yIdx s)
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a33 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b33 (yIdx s)
  | 45 => m14 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 13 && s.val == 20)) && (!(i.val == 13 && s.val == 27)) && (!(i.val == 13 && s.val == 34)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 7749 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 11 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 194 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 14012 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 20 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 16 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 12 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -60 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 79 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun _ => 0), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 22 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 3 * s ^ 2), (7, a16, 0, fun s => 8 * s ^ 2), (3, a17, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -39 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-6), fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 41 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 0, fun s => 12 * s ^ 2), (6, a23, (-6), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a26, (-8), fun _ => 0), (4, a27, 0, fun _ => 0), (9, a28, 0, fun _ => 0), (24, a29, 0, fun _ => 0), (34, a30, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a31, 0, fun _ => 0), (25, a32, 0, fun _ => 0), (38, a33, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun _ => 0), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 1 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 7015 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 3 * s ^ 2), (7, b16, 2, fun s => 8 * s ^ 2), (3, b17, 8, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 9601 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, (-4), fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, (-8), fun s => 12 * s ^ 2), (6, b23, 4, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 8 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -428 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b26, 0, fun _ => 0), (4, b27, 0, fun _ => 0), (9, b28, 0, fun _ => 0), (24, b29, 0, fun _ => 0), (34, b30, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 21926 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b31, 0, fun _ => 0), (25, b32, 0, fun _ => 0), (38, b33, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 459004 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -61445 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_13_20 : q 13 ≠ 20) (hne_13_27 : q 13 ≠ 27) (hne_13_34 : q 13 ≠ 34) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 13 && (q i).val == 34)) = true := by
      by_cases hi : i = 13
      · subst hi; have : ((q 13).val == 34) = false := beq_false_of_ne (fun e => hne_13_34 (Fin.ext e)); simp [this]
      · have : (i.val == 13) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 397559 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 7749 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 194 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 14012 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 12 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -60 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 79 := by
    convert chainVal_zero_le_dpList xq sx0 79 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (0) ≤ 22 := by
    convert chainVal_zero_le_dpList xq sx1 22 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ -39 := by
    convert chainVal_zero_le_dpList xq sx2 (-39) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ 41 := by
    convert chainVal_zero_le_dpList xq sx3 41 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (12 * Sx q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, hq27, hq41, Xf_2, Xf_42]; ring
  have hcx_5 : (a26 (xq 14) + a27 (xq 4) + a28 (xq 9) + a29 (xq 24) + a30 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a31 (xq 12) + a32 (xq 25) + a33 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ 7015 := by
    convert chainVal_zero_le_dpList yq sy1 7015 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 9601 := by
    convert chainVal_zero_le_dpList yq sy2 9601 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (12 * Sy q 14 ^ 2 + 8 * Sy q 7 ^ 2) ≤ -428 := by
    convert chainVal_zero_le_dpList yq sy4 (-428) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b26 (yq 14) + b27 (yq 4) + b28 (yq 9) + b29 (yq 24) + b30 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 21926 := by
    convert chainVal_zero_le_dpList yq sy5 21926 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b31 (yq 12) + b32 (yq 25) + b33 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 14) + a27 (xq 4) + a28 (xq 9) + a29 (xq 24) + a30 (xq 34)) + (a31 (xq 12) + a32 (xq 25) + a33 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 14) + b27 (yq 4) + b28 (yq 9) + b29 (yq 24) + b30 (yq 34)) + (b31 (yq 12) + b32 (yq 25) + b33 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a27 (xq 4) + b27 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a28 (xq 9) + b28 (yq 9)) + (m4 (q 10)) + 0 + (a31 (xq 12) + b31 (yq 12)) + (a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a26 (xq 14) + b3 (yq 14) + b11 (yq 14) + b26 (yq 14)) + (m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a29 (xq 24) + b29 (yq 24)) + (a32 (xq 25) + b32 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m10 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a30 (xq 34) + b20 (yq 34) + b24 (yq 34) + b30 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a33 (xq 38) + b6 (yq 38) + b13 (yq 38) + b33 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 12 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 3 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 14 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 3 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 12 * Sy q 14 ^ 2 + 8 * Sy q 7 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 256 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L1


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase H1. -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) → g 43 = (5, 6) → g 21 = (2, 0) →
  g 13 = (3, 6) → g 32 ≠ (0, 3) → g 13 ≠ (4, 6) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)
/-- Subcase H2. -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) → g 43 = (5, 6) → g 21 = (2, 0) →
  g 13 = (2, 6) → g 9 = (4, 0) → g 32 ≠ (0, 3) → g 13 ≠ (4, 6) → g 14 ≠ (6, 2) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)
/-- Subcase H3. -/
def H3 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 27 = (0, 2) → g 43 = (5, 6) → g 21 = (2, 0) →
  g 13 = (2, 6) → g 9 = (4, 0) → g 14 = (6, 2) → g 32 ≠ (0, 3) → g 13 ≠ (4, 6) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 hn_32_3 hn_13_34
  by_cases hg_13_20 : g 13 = (2, 6)
  · by_cases hg_9_28 : g 9 = (4, 0)
    · by_cases hg_14_44 : g 14 = (6, 2)
      · exact h3 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 hg_13_20 hg_9_28 hg_14_44 hn_32_3 hn_13_34
      · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 hg_13_20 hg_9_28 hn_32_3 hn_13_34 hg_14_44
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
      have hq21 : q 21 = 14 := Fin.ext (by simp [hq, h21])
      have hq_13_20 : q 13 = 20 := Fin.ext (by simp [hq, hg_13_20])
      have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
        have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
        have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
      have hne_13_34 : q 13 ≠ 34 := fun e => hn_13_34 (by
        have hv : 7 * (g 13).1.val + (g 13).2.val = 34 := congrArg Fin.val e
        have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
      have hne_9_28 : q 9 ≠ 28 := fun e => hg_9_28 (by
        have hv : 7 * (g 9).1.val + (g 9).2.val = 28 := congrArg Fin.val e
        have hlt := (g 9).2.isLt; ext <;> (try simp) <;> omega)
      exact L0.bound q hq11 hq_13_20 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_9_28 hne_32_3
  ·
    by_cases hg_13_27 : g 13 = (3, 6)
    · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 hg_13_27 hn_32_3 hn_13_34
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
      have hq21 : q 21 = 14 := Fin.ext (by simp [hq, h21])
      have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
        have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
        have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
      have hne_13_34 : q 13 ≠ 34 := fun e => hn_13_34 (by
        have hv : 7 * (g 13).1.val + (g 13).2.val = 34 := congrArg Fin.val e
        have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
      have hne_13_20 : q 13 ≠ 20 := fun e => hg_13_20 (by
        have hv : 7 * (g 13).1.val + (g 13).2.val = 20 := congrArg Fin.val e
        have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
      have hne_13_27 : q 13 ≠ 27 := fun e => hg_13_27 (by
        have hv : 7 * (g 13).1.val + (g 13).2.val = 27 := congrArg Fin.val e
        have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
      exact L1.bound q hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_13_20 hne_13_27 hne_13_34 hne_32_3

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
