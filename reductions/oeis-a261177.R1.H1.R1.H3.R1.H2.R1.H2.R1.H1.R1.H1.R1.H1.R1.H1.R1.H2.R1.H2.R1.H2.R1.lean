import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1: splits 7x7 Delacorte subcase with 10 LP leaves. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-4584) (-3816) 1 (-2510) 1 19360 0) (f7 15488 1 20000 0 33488 1 21280) (f7 0 1 (-3560) 33904 (-3432) 34320 30576) (f7 21280 (-2790) 57888 (-5231) (-1167) (-1408) 25120) (f7 (-4584) 40976 (-4584) 1 15488 (-1887) 2) (f7 58464 (-4584) (-1375) 1 39312 (-4584) 59040) (f7 (-4584) 32656 35568 (-928) (-4584) 64800 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 16791 0 0 0) (f7 0 0 10039 8608 10032 14982 0) (f7 0 10110 6152 5368 6152 10038 18944) (f7 16921 8750 5368 4584 5368 8742 16912) (f7 0 10290 6152 5368 6152 10326 0) (f7 0 0 10296 8865 10289 15233 0) (f7 0 0 19414 17414 19471 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 576 0 0 0) (f7 0 0 960 (-3833) (-2656) 0 0) (f7 0 (-3496) 688 (-7266) 256 64 0) (f7 1264 816 (-7202) (-8450) (-6889) 128 (-192)) (f7 0 624 304 112 48 64 0) (f7 0 0 (-2210) 48 (-2401) (-673) 0) (f7 0 0 304 16 48 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 2815 0 0 0) (f7 0 0 4593 7 4032 3162 0) (f7 0 4849 4401 (-3170) (-1608) 1434 3840) (f7 2685 4657 4337 (-4354) (-2792) 506 3648) (f7 0 1061 (-1538) 3953 (-1224) 3697 0) (f7 0 0 1630 3889 3825 3423 0) (f7 0 0 4145 3953 3889 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4587) 0 0 0) (f7 0 0 (-4843) (-5509) (-4843) (-4779) 0) (f7 0 (-4843) (-5035) (-7334) (-6093) (-4900) (-4779)) (f7 (-4587) (-5490) (-5099) (-5163) (-7188) (-4964) (-4772)) (f7 0 (-4971) (-5035) (-5099) (-5035) (-4900) 0) (f7 0 0 (-5099) (-5035) (-4843) (-4708) 0) (f7 0 0 (-5035) (-5028) (-4964) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 512 0 0 0) (f7 0 0 256 192 256 320 0) (f7 0 256 64 0 64 200 (-1)) (f7 512 (-391) (-2337) (-64) 0 136 328) (f7 0 (-66) 64 0 (-1257) 200 0) (f7 0 0 0 64 256 392 0) (f7 0 0 (-152) 72 (-209) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-6) 0 0 0) (f7 0 0 (-326) (-1126) (-1606) (-1766) 0) (f7 0 (-6) (-1126) (-1926) (-2406) (-2566) (-2406)) (f7 954 (-486) (-1606) (-2406) (-2886) (-3046) (-2886)) (f7 0 (-646) (-1766) (-2566) (-3046) (-3206) 0) (f7 0 0 (-1606) (-2406) (-2886) (-3046) 0) (f7 0 0 (-1126) (-1926) (-2406) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 6272 0 0 0) (f7 0 0 4736 4608 4736 5120 0) (f7 0 3712 3328 3200 3328 3712 4352) (f7 3200 2560 2176 2048 2176 2560 3200) (f7 0 1664 1280 1152 1280 1664 0) (f7 0 0 640 512 640 1024 0) (f7 0 0 256 128 256 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 2048 0 0 0) (f7 0 0 (-2401) 1408 1024 896 0) (f7 0 2048 (-5298) 1024 640 512 640) (f7 2304 (-3256) 1024 640 512 0 512) (f7 0 1024 (-5042) (-6482) 384 512 0) (f7 0 0 256 (-2987) 256 384 0) (f7 0 0 128 0 128 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 1920 0 0 0) (f7 0 0 (-2321) 1280 (-1952) 768 0) (f7 0 (-2584) (-5298) 640 512 384 512) (f7 2176 (-3384) 640 256 128 256 384) (f7 0 896 512 128 0 (-2295) 0) (f7 0 0 128 0 (-128) 0 0) (f7 0 0 0 (-128) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-119) 0 0 0) (f7 0 0 1 137 9 0 0) (f7 0 39 0 393 258 2 170) (f7 (-249) 7 (-512) 258 (-512) 2 (-1687)) (f7 0 (-249) 0 256 0 (-177) 0) (f7 0 0 (-256) 0 (-248) (-1304) 0) (f7 0 0 0 (-2190) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 256 0 0 0) (f7 0 0 248 0 256 505 0) (f7 0 177 (-905) (-1801) 0 249 505) (f7 86 (-2) (-2) (-2697) (-1801) (-135) 249) (f7 0 (-2) (-905) (-393) (-137) (-39) 0) (f7 0 0 (-9) (-137) (-1) 95 0) (f7 0 0 (-726) 119 (-784) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1119) 0 0 0) (f7 0 0 193 481 201 (-670) 0) (f7 0 193 481 288 0 194 (-1911)) (f7 (-160) 128 288 (-1152) 288 138 (-1239)) (f7 0 (-57) 0 288 0 (-94) 0) (f7 0 0 (-64) 8 (-56) 232 0) (f7 0 0 (-2382) (-280) (-2439) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 280 0 0 0) (f7 0 0 56 (-8) 64 345 0) (f7 0 56 0 (-288) 0 57 345) (f7 150 (-138) (-288) (-3209) (-2249) (-391) 160) (f7 0 (-194) 0 (-2249) (-1289) (-193) 0) (f7 0 0 (-201) (-481) (-193) 95 0) (f7 0 0 (-598) (-193) 95 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 148 0 0 0) (f7 0 0 191 500 519 0 0) (f7 0 191 (-161) 0 0 192 0) (f7 (-360) (-8) 0 (-1794) 0 0 (-352)) (f7 0 (-59) 293 (-1090) (-19) 333 0) (f7 0 0 (-59) (-122) (-58) 294 0) (f7 0 0 (-122) (-474) (-122) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 985 0 0 0) (f7 0 0 569 (-191) 570 922 0) (f7 0 178 530 (-2568) (-1480) 570 922) (f7 863 511 511 863 (-2568) (-326) 871) (f7 0 319 (-1480) (-2568) 672 320 0) (f7 0 0 (-8) (-448) 0 672 0) (f7 0 0 344 363 672 0 0)
private def a0 : Fin 7 → ℤ := f7 (-3680) (-3682) (-3686) (-3687) (-3689) (-3693) (-5762)
private def a1 : Fin 7 → ℤ := f7 3696 3695 3515 3689 3491 3683 3682
private def a2 : Fin 7 → ℤ := f7 15 10 9 7 3 1 0
private def a3 : Fin 7 → ℤ := f7 6 4 0 (-1) (-6) (-7) (-9)
private def a4 : Fin 7 → ℤ := f7 16 15 10 9 4 3 1
private def b0 : Fin 7 → ℤ := f7 (-1345) 0 0 0 0 (-42) (-1635)
private def b1 : Fin 7 → ℤ := f7 (-194) 0 0 0 (-248) 0 0
private def b2 : Fin 7 → ℤ := f7 (-1539) 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 382 310 226 155 71 0 (-84)
private def a6 : Fin 7 → ℤ := f7 84 310 226 155 71 0 (-84)
private def a7 : Fin 7 → ℤ := f7 204 174 82 43 12 (-33) (-72)
private def a8 : Fin 7 → ℤ := f7 (-253) (-298) (-329) (-298) (-329) (-298) (-207)
private def a9 : Fin 7 → ℤ := f7 115 84 115 70 31 0 (-92)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 (-268) 84 116 84 116 128 32
private def b8 : Fin 7 → ℤ := f7 (-64) (-32) 0 (-32) 0 (-96) (-148)
private def b9 : Fin 7 → ℤ := f7 (-64) (-116) (-148) (-116) (-148) (-116) (-84)
private def a10 : Fin 7 → ℤ := f7 (-1761) (-128) (-32) 0 96 128 224
private def a11 : Fin 7 → ℤ := f7 (-384) (-352) (-256) (-224) (-128) (-96) 0
private def a12 : Fin 7 → ℤ := f7 (-96) 0 32 128 160 (-257) 288
private def b10 : Fin 7 → ℤ := f7 2810 2970 3130 3226 3328 3488 3648
private def b11 : Fin 7 → ℤ := f7 (-679) (-519) (-359) (-263) (-160) 0 160
private def b12 : Fin 7 → ℤ := f7 (-32) 128 231 327 487 647 750
private def a13 : Fin 7 → ℤ := f7 218 135 96 0 (-83) (-122) (-218)
private def a14 : Fin 7 → ℤ := f7 340 244 206 122 26 (-13) (-96)
private def a15 : Fin 7 → ℤ := f7 218 135 96 0 (-83) (-122) (-602)
private def b13 : Fin 7 → ℤ := f7 (-2958) (-2926) (-2894) (-2918) (-2886) (-2854) (-2879)
private def b14 : Fin 7 → ℤ := f7 (-72) (-96) (-64) (-32) (-56) (-24) 8
private def b15 : Fin 7 → ℤ := f7 (-104) (-8) 24 0 32 64 32
private def a16 : Fin 7 → ℤ := f7 (-987) 0 0 0 0 0 (-1173)
private def a17 : Fin 7 → ℤ := f7 2918 2918 2918 2918 2918 2918 2918
private def a18 : Fin 7 → ℤ := f7 (-3906) (-2918) (-2918) (-2918) (-2918) (-2918) (-2918)
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-921)
private def a19 : Fin 7 → ℤ := f7 3386 3321 3257 3193 3129 3057 3001
private def a20 : Fin 7 → ℤ := f7 (-2607) (-2671) (-2736) (-2800) (-2872) (-2928) (-3001)
private def a21 : Fin 7 → ℤ := f7 2070 2006 1942 1878 1806 1749 0
private def a22 : Fin 7 → ℤ := f7 (-1886) (-1950) (-2015) (-2079) (-3391) (-2207) (-2272)
private def b19 : Fin 7 → ℤ := f7 102 (-3444) 96 0 39 (-153) (-96)
private def b20 : Fin 7 → ℤ := f7 (-1881) (-490) (-560) (-496) (-560) (-503) (-695)
private def b21 : Fin 7 → ℤ := f7 57 64 0 58 (-6) 51 (-141)
private def b22 : Fin 7 → ℤ := f7 476 412 419 355 354 349 407
private def a23 : Fin 7 → ℤ := f7 252 201 149 51 0 (-51) (-1806)
private def a24 : Fin 7 → ℤ := f7 51 (-47) (-98) (-149) (-430) (-299) (-350)
private def a25 : Fin 7 → ℤ := f7 299 201 149 98 (-598) (-51) (-103)
private def b23 : Fin 7 → ℤ := f7 (-3334) (-3362) (-3304) (-3368) (-3432) (-3240) (-3268)
private def b24 : Fin 7 → ℤ := f7 92 28 (-105) 21 (-6) 186 122
private def b25 : Fin 7 → ℤ := f7 (-186) (-250) (-353) (-257) (-410) (-92) (-156)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a12 (xIdx s) + b12 (yIdx s)
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 6 => a13 (xIdx s) + a16 (xIdx s) + b13 (yIdx s) + b16 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 10 => m4 s
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 14 => m5 s + a2 (xIdx s) + a8 (xIdx s) + a19 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b19 (yIdx s)
  | 15 => m0 s + m6 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m3 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m1 s + m7 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m9 s
  | 34 => a14 (xIdx s) + a17 (xIdx s) + a22 (xIdx s) + b14 (yIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 37 => m11 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a25 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b25 (yIdx s)
  | 45 => m13 s
  | 48 => a15 (xIdx s) + a18 (xIdx s) + b15 (yIdx s) + b18 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 36 && s.val != 28 && s.val != 35 && s.val != 34 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 8 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 16 * ((-2 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 3825 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 16 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -4771 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 40 * ((-2 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -3206 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 32 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 32 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 384 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 511 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-14), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 53 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 8 * s ^ 2), (2, a7, (-10), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun s => 7 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 10 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun _ => 0), (3, a12, 6, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -32 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a13, (-4), fun _ => 0), (34, a14, 0, fun _ => 0), (48, a15, 0, fun s => 24 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-4), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a19, (-8), fun _ => 0), (4, a20, 2, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-8), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 8 * s ^ 2), (2, b7, (-4), fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun _ => 0), (3, b12, 6, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 3489 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b13, 2, fun _ => 0), (34, b14, 0, fun _ => 0), (48, b15, 0, fun s => 8 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -2926 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, 2, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b19, 0, fun _ => 0), (4, b20, (-6), fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -3432 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 598826 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 323131 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 36) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 8) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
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
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 921957 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 3825 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-2 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_36, Xf_48, Xf_1, Xf_0, Yf_36, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 16 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -4771 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m4 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -3206 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_8, Xf_41, Yf_14, Yf_8, Yf_41]; linarith
  have h2d_15 : m5 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 384 := by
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
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 511 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (0) ≤ 53 := by
    convert chainVal_zero_le_dpList xq sx0 53 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (8 * Sx q 9 ^ 2 + 7 * Sx q 3 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList xq sx1 10 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_8, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 3)) - (8 * Sx q 4 ^ 2) ≤ -32 := by
    convert chainVal_zero_le_dpList xq sx2 (-32) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_36, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a13 (xq 6) + a14 (xq 34) + a15 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a19 (xq 14) + a20 (xq 4) + a21 (xq 24) + a22 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (8 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_8, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 3)) - (8 * Sy q 4 ^ 2) ≤ 3489 := by
    convert chainVal_zero_le_dpList yq sy2 3489 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_36, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b13 (yq 6) + b14 (yq 34) + b15 (yq 48)) - (8 * Sy q 7 ^ 2) ≤ -2926 := by
    convert chainVal_zero_le_dpList yq sy3 (-2926) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b19 (yq 14) + b20 (yq 4) + b21 (yq 24) + b22 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -3432 := by
    convert chainVal_zero_le_dpList yq sy6 (-3432) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 3)) + (a13 (xq 6) + a14 (xq 34) + a15 (xq 48)) + (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 14) + a20 (xq 4) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 3)) + (b13 (yq 6) + b14 (yq 34) + b15 (yq 48)) + (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 14) + b20 (yq 4) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a12 (xq 3) + b12 (yq 3)) + (a20 (xq 4) + b20 (yq 4)) + 0 + (a13 (xq 6) + a16 (xq 6) + b13 (yq 6) + b16 (yq 6)) + 0 + (m2 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + 0 + (m4 (q 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + 0 + (m5 (q 14) + a2 (xq 14) + a8 (xq 14) + a19 (xq 14) + b2 (yq 14) + b8 (yq 14) + b19 (yq 14)) + (m0 (q 15) + m6 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m3 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m7 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m9 (q 33)) + (a14 (xq 34) + a17 (xq 34) + a22 (xq 34) + b14 (yq 34) + b17 (yq 34) + b22 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a25 (xq 38) + b4 (yq 38) + b9 (yq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a15 (xq 48) + a18 (xq 48) + b15 (yq 48) + b18 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 16 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 9 ^ 2 + 7 * Sx q 3 ^ 2 + 8 * Sx q 4 ^ 2 + 24 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 8 * Sy q 4 ^ 2 + 8 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 800 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 7)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-1927) (-1543) 0 884 (-1195) 9680 1) (f7 1 1 10000 0 16744 0 10640) (f7 0 1 0 16952 0 17160 15288) (f7 10640 0 28944 (-1351) 1 (-368) 12560) (f7 (-1927) 20488 (-1927) 1 7744 0 1) (f7 29232 (-1927) (-279) 1 19656 (-1927) 29520) (f7 (-1927) 16328 17784 0 (-1927) 32400 (-1080))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 8024 0 0 0) (f7 0 0 4638 3936 4648 7134 0) (f7 0 4663 2711 2319 2711 4662 9102) (f7 8110 3983 2319 1927 2319 4013 8219) (f7 0 4759 2711 2319 2711 4805 0) (f7 0 7328 4773 4061 4783 7302 0) (f7 0 0 9455 8446 9470 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 32 0 0 0) (f7 0 0 (-96) (-128) (-102) 0 0) (f7 0 (-232) (-866) (-224) (-758) (-96) (-30)) (f7 32 (-128) (-1330) (-256) (-1222) (-128) (-62)) (f7 0 (-224) (-192) (-224) (-192) (-96) 0) (f7 0 (-162) (-194) (-350) (-96) 0 0) (f7 0 0 (-192) (-224) (-192) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 96 0 0 0) (f7 0 0 (-136) (-303) (-32) 64 0) (f7 0 (-32) (-802) (-1279) (-694) (-32) 0) (f7 96 (-64) (-160) (-1743) (-1158) (-64) 2) (f7 0 (-160) (-699) (-160) (-128) (-96) 0) (f7 0 (-98) (-130) (-98) (-32) 64 0) (f7 0 0 (-162) (-160) (-128) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 355 0 0 0) (f7 0 0 195 (-205) (-445) (-525) 0) (f7 0 355 (-205) (-605) (-845) (-925) (-845)) (f7 835 115 (-445) (-845) (-1085) (-1165) (-1085)) (f7 0 35 (-525) (-925) (-1165) (-1245) 0) (f7 0 115 (-445) (-845) (-1085) (-1165) 0) (f7 0 0 (-205) (-605) (-845) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 3136 0 0 0) (f7 0 0 2368 2304 2368 2560 0) (f7 0 1856 1664 1600 1664 1856 2176) (f7 1600 1280 1088 1024 1088 1280 1600) (f7 0 832 640 576 640 832 0) (f7 0 512 320 256 320 512 0) (f7 0 0 128 64 128 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 61 0 0 0) (f7 0 0 (-1069) (-1382) 17 11 0) (f7 0 (-1183) 33 (-3517) (-2880) (-1269) 0) (f7 83 44 (-3391) (-4014) (-3376) (-1508) (-6)) (f7 0 (-858) 11 (-6) (-2458) (-6) 0) (f7 0 22 6 0 (-1082) 0 0) (f7 0 0 0 (-6) 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 3118 0 0 0) (f7 0 0 2066 1715 2071 3146 0) (f7 0 2101 3409 (-181) 496 3370 3376) (f7 3458 1892 3392 (-677) 0 3365 3370) (f7 0 3414 902 3370 3365 3370 0) (f7 0 3398 3381 3376 3370 3376 0) (f7 0 0 3376 3370 3376 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1398) 0 0 0) (f7 0 0 (-1398) (-1280) (-1408) (-1373) 0) (f7 0 (-1398) (-1391) (-1263) (-1391) (-1422) (-2622)) (f7 (-1519) (-1391) (-1671) (-1927) (-1293) (-1421) (-1430)) (f7 0 (-1519) (-1415) (-1341) (-1415) (-1543) 0) (f7 0 (-2144) (-1533) (-1469) (-1543) (-2118) 0) (f7 0 0 (-1469) (-2614) (-2990) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-384) 0 0 0) (f7 0 0 (-438) (-512) (-448) (-334) 0) (f7 0 (-438) (-566) (-1479) (-1031) (-462) (-334)) (f7 (-550) (-560) (-1479) (-590) (-462) (-590) (-462)) (f7 0 (-559) (-590) (-1479) (-1031) (-605) 0) (f7 0 (-608) (-573) (-701) (-583) (-455) 0) (f7 0 0 (-1055) (-886) (-455) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1904) 0 0 0) (f7 0 0 (-1238) (-1104) (-1248) (-1694) 0) (f7 0 (-1216) (-1215) (-1639) (-1118) (-1262) (-1293)) (f7 (-1359) (-1215) (-1639) (-1927) (-1070) (-1293) (-2099)) (f7 0 (-1359) (-1351) (-1639) (-1239) (-1358) 0) (f7 0 (-1888) (-1373) (-1341) (-1383) (-1862) 0) (f7 0 0 (-1341) (-2326) (-1341) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 103 0 0 0) (f7 0 0 2 (-41) (-8) 121 0) (f7 0 (-24) (-168) (-1168) (-688) (-23) 121) (f7 56 (-168) (-1168) (-1648) (-23) (-167) (-23)) (f7 0 (-120) (-688) (-1168) (-688) (-166) 0) (f7 0 (-72) (-134) (-278) (-144) (-46) 0) (f7 0 0 (-456) (-318) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-871) 0 0 0) (f7 0 0 (-871) (-960) (-845) (-1021) 0) (f7 0 (-871) (-695) (-1575) (-669) (-845) (-1662)) (f7 (-1066) (-890) (-1575) (-317) (-1575) (-1021) (-1523)) (f7 0 (-1039) (-877) (-1575) (-909) (-1085) 0) (f7 0 (-1215) (-1053) (-1085) (-909) (-1350) 0) (f7 0 0 (-1085) (-1750) (-1085) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 400 0 0 0) (f7 0 0 48 (-192) 192 354 0) (f7 0 224 (-839) (-1383) (-839) 18 354) (f7 336 (-239) (-1383) (-1927) (-1383) (-269) 205) (f7 0 (-16) (-192) (-1383) (-839) 10 0) (f7 0 160 (-16) (-317) (-103) 186 0) (f7 0 0 (-95) (-22) 186 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1080)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-1773) (-1773) (-1773) (-1773) (-1773) (-1773) (-1773)
private def b1 : Fin 7 → ℤ := f7 57 57 44 57 0 57 57
private def b2 : Fin 7 → ℤ := f7 1703 1703 1703 1703 1703 1403 1703
private def b3 : Fin 7 → ℤ := f7 13 13 0 13 13 13 13
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 24 72 0 (-32) (-104) (-70) (-142)
private def a6 : Fin 7 → ℤ := f7 213 261 190 158 86 120 48
private def a7 : Fin 7 → ℤ := f7 (-56) (-40) (-88) (-104) (-127) (-165) (-229)
private def a8 : Fin 7 → ℤ := f7 78 48 0 (-48) (-64) (-48) 0
private def a9 : Fin 7 → ℤ := f7 181 133 85 56 32 16 (-32)
private def b5 : Fin 7 → ℤ := f7 (-16) (-48) (-113) (-145) (-177) (-159) (-191)
private def b6 : Fin 7 → ℤ := f7 142 110 46 14 (-75) 0 (-32)
private def b7 : Fin 7 → ℤ := f7 549 501 485 469 485 456 407
private def b8 : Fin 7 → ℤ := f7 46 16 0 (-16) 0 (-49) (-97)
private def b9 : Fin 7 → ℤ := f7 142 94 46 16 0 16 0
private def a10 : Fin 7 → ℤ := f7 548 0 272 0 (-150) (-118) (-87)
private def a11 : Fin 7 → ℤ := f7 1114 807 838 566 417 448 480
private def a12 : Fin 7 → ℤ := f7 1978 1765 1461 1413 1365 1413 1557
private def a13 : Fin 7 → ℤ := f7 (-1946) (-1834) (-1786) (-1834) (-1882) (-1898) (-1914)
private def b10 : Fin 7 → ℤ := f7 2247 2048 2232 2086 2216 2135 2226
private def b11 : Fin 7 → ℤ := f7 (-1695) (-1802) (-1710) (-1817) (-1726) (-1807) (-1716)
private def b12 : Fin 7 → ℤ := f7 (-1371) (-1284) (-1332) (-1291) (-1203) (-971) (-883)
private def b13 : Fin 7 → ℤ := f7 (-56) 120 193 241 321 120 577
private def a14 : Fin 7 → ℤ := f7 (-1033) (-1033) (-1033) (-1033) (-1033) (-1033) (-1033)
private def a15 : Fin 7 → ℤ := f7 820 820 820 820 290 820 819
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 5 10 15 0 5 11 (-587)
private def b15 : Fin 7 → ℤ := f7 5 (-11) (-5) 0 (-15) (-10) (-5)
private def b16 : Fin 7 → ℤ := f7 (-36) 10 15 0 5 11 (-5)
private def a17 : Fin 7 → ℤ := f7 68 20 0 (-48) (-96) (-116) (-164)
private def a18 : Fin 7 → ℤ := f7 232 184 164 116 68 48 0
private def a19 : Fin 7 → ℤ := f7 20 68 48 0 (-48) (-68) (-212)
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-442) 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 166 135 104 72 31 0 (-21)
private def a21 : Fin 7 → ℤ := f7 (-709) (-20) (-51) (-82) (-123) (-145) (-176)
private def a22 : Fin 7 → ℤ := f7 135 104 72 41 0 (-21) (-1006)
private def a23 : Fin 7 → ℤ := f7 156 125 94 62 31 0 (-32)
private def b20 : Fin 7 → ℤ := f7 30 (-2) 15 (-24) 0 (-96) (-79)
private def b21 : Fin 7 → ℤ := f7 (-712) 15 (-17) 0 (-32) (-15) (-111)
private def b22 : Fin 7 → ℤ := f7 30 47 10 32 0 17 (-79)
private def b23 : Fin 7 → ℤ := f7 30 (-57) (-76) (-88) 0 (-32) (-15)
private def a24 : Fin 7 → ℤ := f7 (-1187) (-1216) (-1220) (-1248) (-1319) (-1324) (-2326)
private def a25 : Fin 7 → ℤ := f7 (-169) (-240) (-268) (-272) (-301) (-330) (-377)
private def a26 : Fin 7 → ℤ := f7 301 254 226 197 169 164 93
private def b24 : Fin 7 → ℤ := f7 (-82) (-14) (-22) 0 (-32) (-10) 57
private def b25 : Fin 7 → ℤ := f7 10 (-22) 0 (-8) (-48) 82 50
private def b26 : Fin 7 → ℤ := f7 (-82) (-114) (-202) (-99) (-171) (-10) (-48)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a21 (xIdx s) + b21 (yIdx s)
  | 6 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 10 => m2 s
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 14 => m3 s + a2 (xIdx s) + a8 (xIdx s) + a20 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b20 (yIdx s)
  | 15 => m4 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m5 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a18 (xIdx s) + a23 (xIdx s) + b15 (yIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 37 => m9 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a26 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b26 (yIdx s)
  | 45 => m11 s
  | 48 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 28 && s.val != 35 && s.val != 34 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 8 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 7 && s.val == 36))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 8 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -192 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 20 * ((-2 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -1245 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 16 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 1 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3391 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -1980 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -1381 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -861 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-14), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 4 * s ^ 2), (2, a7, (-10), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 14 * s ^ 2), (7, a12, 0, fun s => 8 * s ^ 2), (3, a13, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 295 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, (-4), fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -213 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-4), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun s => 12 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a20, (-8), fun _ => 0), (4, a21, 2, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -1323 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-8), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 4 * s ^ 2), (2, b7, (-4), fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 390 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 14 * s ^ 2), (7, b12, 2, fun s => 8 * s ^ 2), (3, b13, 8, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -775 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, 2, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun s => 3 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 19 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 2, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b20, 0, fun _ => 0), (4, b21, (-6), fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -31 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 303347 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 158361 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 8) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_7_36 : q 7 ≠ 36) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 7 && (q i).val == 36)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 36) = false := beq_false_of_ne (fun e => hne_7_36 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 461708 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -192 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m2 (q 10) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -1245 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_8, Xf_41, Yf_14, Yf_8, Yf_41]; linarith
  have h2d_15 : m3 (q 14) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 1 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 3391 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -1980 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -1381 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -861 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (4 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_8, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (14 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 295 := by
    convert chainVal_zero_le_dpList xq sx2 295 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ -213 := by
    convert chainVal_zero_le_dpList xq sx3 (-213) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a20 (xq 14) + a21 (xq 4) + a22 (xq 24) + a23 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -1323 := by
    convert chainVal_zero_le_dpList xq sx6 (-1323) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (4 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 390 := by
    convert chainVal_zero_le_dpList yq sy1 390 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_8, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (14 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ -775 := by
    convert chainVal_zero_le_dpList yq sy2 (-775) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) - (3 * Sy q 7 ^ 2) ≤ 19 := by
    convert chainVal_zero_le_dpList yq sy3 19 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b20 (yq 14) + b21 (yq 4) + b22 (yq 24) + b23 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -31 := by
    convert chainVal_zero_le_dpList yq sy6 (-31) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10)) + (m3 (q 14)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 14) + a21 (xq 4) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 14) + b21 (yq 4) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a21 (xq 4) + b21 (yq 4)) + 0 + (a14 (xq 6) + a17 (xq 6) + b14 (yq 6) + b17 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + 0 + (m3 (q 14) + a2 (xq 14) + a8 (xq 14) + a20 (xq 14) + b2 (yq 14) + b8 (yq 14) + b20 (yq 14)) + (m4 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m7 (q 33)) + (a15 (xq 34) + a18 (xq 34) + a23 (xq 34) + b15 (yq 34) + b18 (yq 34) + b23 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a26 (xq 38) + b4 (yq 38) + b9 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a16 (xq 48) + a19 (xq 48) + b16 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 1 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 14 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 7 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 4 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 14 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 3 * Sy q 7 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 400 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-30499) (-27427) 1 (-10580) (-48869) 61952 0) (f7 (-23440) 0 80000 0 133952 (-25890) 85120) (f7 1 1 0 135616 (-26045) 137280 122304) (f7 85120 (-23296) 231552 1 (-30481) (-16802) 100480) (f7 (-30499) 163904 (-30499) 1 61952 (-19234) 1) (f7 233856 (-30499) (-17954) 1 157248 (-30499) 236160) (f7 (-30499) 130624 142272 (-14302) (-30499) 259200 (-23969))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 79979 87485 0 0) (f7 0 0 53057 47122 52733 0 0) (f7 0 53245 36771 33635 36771 52835 88771) (f7 80744 47278 33635 30499 33635 47139 81045) (f7 0 53245 36771 33635 36771 53475 0) (f7 0 73123 53347 47412 53023 72799 0) (f7 0 0 88709 80533 89284 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1280 1024 0 0) (f7 0 0 256 0 256 0 0) (f7 0 (-1367) (-5897) (-768) (-512) (-256) 0) (f7 1280 (-2504) (-768) (-13577) (-768) 0 256) (f7 0 256 (-4745) (-8457) (-512) 256 0) (f7 0 0 (-1229) 0 256 1024 0) (f7 0 0 (-1072) 256 (-1083) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 1024 768 0 0) (f7 0 0 0 (-2041) 0 0 0) (f7 0 0 (-5180) (-1024) (-768) (-512) (-256)) (f7 1024 (-256) (-9148) (-1280) (-9558) (-1920) 0) (f7 0 0 (-768) (-1024) (-768) 0 0) (f7 0 (-256) (-512) (-256) 0 768 0) (f7 0 0 (-355) 0 (-256) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-12195) (-14115) 0 0) (f7 0 0 (-13475) (-16675) (-18595) 0 0) (f7 0 (-12195) (-16675) (-19875) (-21795) (-22435) (-21795)) (f7 (-8355) (-14115) (-18595) (-21795) (-23715) (-24355) (-23715)) (f7 0 (-14755) (-19235) (-22435) (-24355) (-24995) 0) (f7 0 (-14115) (-18595) (-21795) (-23715) (-24355) 0) (f7 0 0 (-16675) (-19875) (-21795) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 25088 25600 0 0) (f7 0 0 18944 18432 18944 0 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 12800) (f7 0 6656 5120 4608 5120 6656 0) (f7 0 4096 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 15174 13789 0 0) (f7 0 0 108 (-2595) 1006 0 0) (f7 0 2683 (-12474) (-17976) (-11900) 0 10096) (f7 17944 14712 (-17525) (-23026) 9634 9172 9634) (f7 0 5931 (-9226) 10557 (-8652) 2608 0) (f7 0 12865 1010 11019 10557 11019 0) (f7 0 0 11019 10557 11019 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 1280 2986 0 0) (f7 0 0 949 3232 1847 0 0) (f7 0 (-10374) (-22108) (-27610) (-21534) 0 462) (f7 7386 (-12594) (-27159) (-32660) (-26585) (-462) 0) (f7 0 3693 (-11834) (-17336) (-462) 0 0) (f7 0 3232 (-8624) 462 0 462 0) (f7 0 0 1385 923 1385 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-26813) (-35645) 0 0) (f7 0 0 (-27137) (-26113) (-26813) 0 0) (f7 0 (-26685) (-26113) (-25379) (-25891) (-26915) (-36931)) (f7 (-25994) (-26301) (-28451) (-23843) (-25379) (-26403) (-34389)) (f7 0 (-27325) (-26403) (-28451) (-26403) (-27555) 0) (f7 0 (-31651) (-27427) (-26676) (-27103) (-31327) 0) (f7 0 0 (-36869) (-33877) (-37444) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 375 1126 0 0) (f7 0 0 (-222) (-649) 102 0 0) (f7 0 102 (-1434) (-7680) (-4096) 0 (-2336)) (f7 (-1029) (-922) (-7680) (-922) (-7680) (-1024) (-1331)) (f7 0 (-410) (-1434) (-7680) (-4096) (-640) 0) (f7 0 512 (-512) (-1298) (-188) 384 0) (f7 0 0 512 (-819) 512 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4974) (-7040) 0 0) (f7 0 0 188 947 512 0 0) (f7 0 0 1152 (-2150) 1562 410 (-8326)) (f7 0 1152 2304 5001 1818 666 (-6040)) (f7 0 0 154 (-2150) 154 410 0) (f7 0 (-3558) (-102) 393 222 (-3234) 0) (f7 0 0 (-1254) (-5528) (-8839) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 759 1254 0 0) (f7 0 0 (-222) (-393) 102 0 0) (f7 0 (-410) (-4864) (-8704) (-4864) 0 1152) (f7 486 (-666) (-3849) (-1152) (-8704) (-1152) 0) (f7 0 (-410) (-2697) (-8704) (-4864) 0 0) (f7 0 640 (-512) (-947) (-188) 964 0) (f7 0 0 640 205 (-1569) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1161) (-474) 0 0) (f7 0 0 0 (-18) 324 0 0) (f7 0 (-188) (-18) (-1426) (-18) 222 457) (f7 (-1426) (-18) 1390 (-18) 0 457 (-951)) (f7 0 996 1118 0 0 1101 0) (f7 0 0 (-290) (-307) 1101 2509 0) (f7 0 0 (-5893) (-1715) (-307) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 1715 1698 0 0) (f7 0 0 (-1101) (-2867) 290 0 0) (f7 0 (-1101) (-7492) (-11844) (-7492) (-996) 412) (f7 951 (-3023) 0 (-16196) (-11844) 18 1426) (f7 0 (-222) (-7492) 1426 (-7492) (-1732) 0) (f7 0 1084 (-324) 18 (-1280) 1408 0) (f7 0 0 474 1161 1408 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 (-85) (-7159)
private def a1 : Fin 7 → ℤ := f7 0 (-241) 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 (-1152) 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-25779) (-25907) (-26035) (-26163) (-26291) (-26419) (-26547)
private def b1 : Fin 7 → ℤ := f7 128 0 (-128) (-256) (-384) (-512) (-640)
private def b2 : Fin 7 → ℤ := f7 512 384 256 128 0 (-128) (-256)
private def b3 : Fin 7 → ℤ := f7 640 512 (-589) 256 128 0 (-128)
private def b4 : Fin 7 → ℤ := f7 768 640 512 384 256 128 0
private def a5 : Fin 7 → ℤ := f7 (-16537) (-16537) (-16537) (-16537) (-17689) (-16469) (-16469)
private def a6 : Fin 7 → ℤ := f7 (-241) 0 0 0 0 68 68
private def a7 : Fin 7 → ℤ := f7 (-95) (-223) (-112) 16 (-112) (-428) (-556)
private def a8 : Fin 7 → ℤ := f7 393 77 (-51) (-179) (-307) (-196) (-68)
private def a9 : Fin 7 → ℤ := f7 512 128 0 (-60) (-188) (-60) 51
private def b5 : Fin 7 → ℤ := f7 (-119) 179 0 (-128) (-307) (-9) (-188)
private def b6 : Fin 7 → ℤ := f7 (-109) 188 9 (-119) (-298) 0 (-179)
private def b7 : Fin 7 → ℤ := f7 (-8325) 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 2254 2220 3248 2155 0 1028 2056
private def a11 : Fin 7 → ℤ := f7 (-3000) (-13509) (-2006) (-3099) (-12280) (-4226) (-3198)
private def a12 : Fin 7 → ℤ := f7 1595 1664 1024 384 0 384 1041
private def a13 : Fin 7 → ℤ := f7 (-17) (-128) 0 (-128) 0 (-418) (-3157)
private def b10 : Fin 7 → ℤ := f7 (-9229) (-12776) (-8984) (-9627) (-9559) (-9683) (-9314)
private def b11 : Fin 7 → ℤ := f7 (-1511) 5535 5903 5261 5329 5205 5574
private def b12 : Fin 7 → ℤ := f7 12008 11886 11130 11562 12081 12209 12313
private def b13 : Fin 7 → ℤ := f7 (-13288) (-11624) (-11308) (-10924) (-10540) (-9900) (-9004)
private def a14 : Fin 7 → ℤ := f7 (-23425) (-23572) (-23715) (-23572) (-23715) (-23862) (-27863)
private def a15 : Fin 7 → ℤ := f7 (-9203) (-9587) (-9734) (-9881) (-10024) (-10166) (-10024)
private def a16 : Fin 7 → ℤ := f7 (-241) 143 0 143 0 (-147) (-1299)
private def b14 : Fin 7 → ℤ := f7 (-624) (-410) (-365) (-254) (-41) 0 282
private def b15 : Fin 7 → ℤ := f7 (-172) (-126) 87 197 410 521 567
private def b16 : Fin 7 → ℤ := f7 (-796) (-156) (-110) 0 213 324 537
private def a17 : Fin 7 → ℤ := f7 (-604) (-26634) (-15228) (-558) (-9899) (-256) 0
private def a18 : Fin 7 → ℤ := f7 102 358 404 660 0 68 (-5854)
private def a19 : Fin 7 → ℤ := f7 (-660) (-404) (-358) (-102) (-761) (-693) (-6615)
private def a20 : Fin 7 → ℤ := f7 290 (-5214) (-302) (-558) (-4905) (-256) 0
private def b17 : Fin 7 → ℤ := f7 637 (-4959) 318 110 0 (-256) (-404)
private def b18 : Fin 7 → ℤ := f7 16427 23469 23298 23150 22980 22832 22576
private def b19 : Fin 7 → ℤ := f7 (-24493) (-24640) (-24811) (-24959) (-25129) (-25277) (-26130)
private def b20 : Fin 7 → ℤ := f7 3019 2450 2508 2445 2297 2127 1979
private def a21 : Fin 7 → ℤ := f7 239 595 171 527 0 356 712
private def a22 : Fin 7 → ℤ := f7 (-288) (-814) (-458) (-883) (-527) (-171) (-842)
private def a23 : Fin 7 → ℤ := f7 171 (-356) 0 (-425) (-2683) 288 (-239)
private def b21 : Fin 7 → ℤ := f7 (-236) (-154) 0 (-67) 0 169 88
private def b22 : Fin 7 → ℤ := f7 13405 13338 13419 13574 13492 13661 13728
private def b23 : Fin 7 → ℤ := f7 (-13492) (-13574) (-13492) (-13338) (-13405) (-13250) (-13169)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a14 (xIdx s) + b14 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 10 => m2 s
  | 12 => a21 (xIdx s) + b21 (yIdx s)
  | 14 => m3 s + a2 (xIdx s) + a8 (xIdx s) + a17 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b17 (yIdx s)
  | 15 => m4 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a19 (xIdx s) + b19 (yIdx s)
  | 25 => a22 (xIdx s) + b22 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m5 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a20 (xIdx s) + b15 (yIdx s) + b20 (yIdx s)
  | 37 => m9 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a23 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b23 (yIdx s)
  | 45 => m11 s
  | 48 => a16 (xIdx s) + b16 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 28 && s.val != 35 && s.val != 34 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 8 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -256 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 160 * ((-2 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -24995 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 115 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 10586 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -27325 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-12), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 32 * s ^ 2), (2, a7, (-8), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -16709 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 12 * s ^ 2), (7, a12, 0, fun s => 64 * s ^ 2), (3, a13, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 59 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, (-4), fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun s => 96 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -33595 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a17, (-8), fun _ => 0), (4, a18, 2, fun _ => 0), (24, a19, 0, fun _ => 0), (34, a20, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a21, 0, fun _ => 0), (25, a22, 0, fun _ => 0), (38, a23, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -26035 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 32 * s ^ 2), (2, b7, (-2), fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -128 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 12 * s ^ 2), (7, b12, 2, fun s => 64 * s ^ 2), (3, b13, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -3976 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, 2, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun s => 53 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b17, 0, fun _ => 0), (4, b18, (-6), fun _ => 0), (24, b19, 0, fun _ => 0), (34, b20, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 319 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 170 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2036817 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1748506 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 8) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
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
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3785323 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 64 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -256 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m2 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -24995 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_8, Xf_41, Yf_14, Yf_8, Yf_41]; linarith
  have h2d_15 : m3 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 115 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 10586 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -27325 := by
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
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (32 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ -16709 := by
    convert chainVal_zero_le_dpList xq sx1 (-16709) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_8, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (12 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 59 := by
    convert chainVal_zero_le_dpList xq sx2 59 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ -33595 := by
    convert chainVal_zero_le_dpList xq sx3 (-33595) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a17 (xq 14) + a18 (xq 4) + a19 (xq 24) + a20 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (32 * Sy q 3 ^ 2) ≤ -26035 := by
    convert chainVal_zero_le_dpList yq sy0 (-26035) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_8, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (32 * Sy q 9 ^ 2) ≤ -128 := by
    convert chainVal_zero_le_dpList yq sy1 (-128) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (12 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ -3976 := by
    convert chainVal_zero_le_dpList yq sy2 (-3976) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_4 : (b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) - (53 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b17 (yq 14) + b18 (yq 4) + b19 (yq 24) + b20 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 319 := by
    convert chainVal_zero_le_dpList yq sy5 319 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 170 := by
    convert chainVal_zero_le_dpList yq sy6 170 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10)) + (m3 (q 14)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 14) + a18 (xq 4) + a19 (xq 24) + a20 (xq 34)) + (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 14) + b18 (yq 4) + b19 (yq 24) + b20 (yq 34)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a14 (xq 6) + b14 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a21 (xq 12) + b21 (yq 12)) + 0 + (m3 (q 14) + a2 (xq 14) + a8 (xq 14) + a17 (xq 14) + b2 (yq 14) + b8 (yq 14) + b17 (yq 14)) + (m4 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a19 (xq 24) + b19 (yq 24)) + (a22 (xq 25) + b22 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m7 (q 33)) + (a15 (xq 34) + a20 (xq 34) + b15 (yq 34) + b20 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a23 (xq 38) + b4 (yq 38) + b9 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a16 (xq 48) + b16 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 115 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 12 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 3 ^ 2 + 32 * Sy q 9 ^ 2 + 12 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 53 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 3200 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_4, hcy_5, hcy_6]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 59154 62226 0 147158 129061 0 0) (f7 0 0 80000 0 133952 63918 85120) (f7 1 1 64220 135616 64019 137280 122304) (f7 85120 67840 231552 0 73636 142446 100480) (f7 59154 163904 59154 80135 61952 69047 1) (f7 233856 59154 71808 75237 157248 59154 236160) (f7 59154 130624 142272 74259 59154 259200 66195)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 (-9481) (-2560) 0 0) (f7 0 0 (-36818) (-43026) (-37440) (-17371) 0) (f7 0 (-36581) (-52882) (-56018) (-52882) (-37275) (-1225)) (f7 (-8347) (-42459) (-56018) (-59154) (-56018) (-42514) (-9481)) (f7 0 (-36471) (-52882) (-56018) (-52882) (-36818) 0) (f7 0 (-16128) (-36306) (-42514) (-36928) (-17024) 0) (f7 0 0 0 (-8238) 366 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 8594 8594 0 0) (f7 0 0 8594 7113 8594 8594 0) (f7 0 8594 8594 0 3931 8393 8594) (f7 8594 7077 8594 (-4261) 8594 8594 8594) (f7 0 8594 4663 110 4041 8046 0) (f7 0 8594 8594 8594 8430 8594 0) (f7 0 0 8594 8594 8594 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-1481) 0 0 0) (f7 0 0 (-4681) (-9033) 0 0 (-1298)) (f7 0 0 0 (-12855) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-1646) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 78098 76178 0 0) (f7 0 0 76818 73618 71698 71058 0) (f7 0 78098 73618 70418 68498 67858 68498) (f7 81938 76178 71698 68498 66578 65938 66578) (f7 0 75538 71058 67858 65938 65298 0) (f7 0 76178 71698 68498 66578 65938 0) (f7 0 0 73618 70418 68498 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 25088 25600 0 0) (f7 0 0 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 12800) (f7 0 6656 5120 4608 5120 6656 0) (f7 0 4096 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 705 2830 0 0) (f7 0 0 (-9551) 3100 1772 1329 0) (f7 0 (-6290) 3100 1772 (-21047) 0 443) (f7 7087 (-9110) 1772 (-32520) 0 (-443) 0) (f7 0 (-4492) (-19505) (-25049) (-19139) (-181) 0) (f7 0 2920 (-8326) 443 0 262 0) (f7 0 0 1148 705 1148 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 12038 14163 0 0) (f7 0 0 1782 14434 13105 12662 0) (f7 0 2074 15319 13105 (-9714) 11333 11776) (f7 12020 (-746) (-15642) (-21187) (-15277) 10890 11333) (f7 0 3873 (-8172) (-13716) 11776 11333 0) (f7 0 10750 2473 0 12219 12481 0) (f7 0 0 12481 12038 12481 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-859) 165 0 0) (f7 0 0 (-1481) (-457) (-859) (-1883) 0) (f7 0 (-1719) (-695) 0 0 (-1024) (-969)) (f7 (-9216) (-805) 219 (-5065) 55 (-969) (-1993)) (f7 0 (-1829) (-969) (-1371) (-347) (-1134) 0) (f7 0 (-6619) (-1993) (-969) (-1371) (-347) 0) (f7 0 0 (-3017) (-1993) (-347) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 1371 3017 0 0) (f7 0 0 1371 969 1993 2853 0) (f7 0 1134 (-2725) 1371 805 1829 (-622)) (f7 1993 969 (-6309) 805 (-6309) 805 1829) (f7 0 1024 (-2725) (-6309) (-2725) 1719 0) (f7 0 1883 859 457 1481 2505 0) (f7 0 0 (-1847) 859 (-2213) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-384) 768 0 0) (f7 0 0 0 768 622 (-3127) 0) (f7 0 0 1152 (-2560) 1262 457 (-8393)) (f7 (-6711) 695 (-2560) 1262 (-2560) 256 677) (f7 0 (-347) (-256) 1792 1262 110 0) (f7 0 (-1499) (-512) 256 110 (-3474) 0) (f7 0 0 (-9618) (-6821) (-9984) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 457 1664 0 0) (f7 0 0 (-110) (-640) 512 1499 0) (f7 0 (-110) (-1262) (-8814) (-4974) 347 (-823)) (f7 (-677) (-1445) (-110) (-12654) (-8814) (-1390) 457) (f7 0 (-457) (-4974) (-110) (-1152) (-110) 0) (f7 0 530 (-622) (-1390) 0 1152 0) (f7 0 0 (-2048) 384 (-2414) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1371) (-2048) 0 0) (f7 0 0 (-1262) (-1006) (-640) (-2853) 0) (f7 0 (-1262) (-3054) (-5870) 768 (-805) (-7095)) (f7 (-5925) (-1207) 201 (-8686) 2816 (-1408) (-4791)) (f7 0 (-1609) (-3054) (-5870) 1408 0 0) (f7 0 (-3017) (-1774) (-1408) 0 (-3200) 0) (f7 0 0 (-8320) (-2816) (-8686) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 2816 3182 0 0) (f7 0 0 0 1408 1774 3017 0) (f7 0 0 (-1408) 0 (-6400) 457 3017) (f7 2816 (-1847) (-10752) (-15104) (-201) 1207 2615) (f7 0 (-347) (-6400) 0 (-6400) 1262 0) (f7 0 2048 640 1006 110 2670 0) (f7 0 0 2048 1371 256 0 0)
private def a0 : Fin 7 → ℤ := f7 76032 76032 76288 76800 77568 78592 79872
private def a1 : Fin 7 → ℤ := f7 0 (-128) (-256) (-384) (-512) (-640) (-768)
private def a2 : Fin 7 → ℤ := f7 640 512 (-311) 256 128 0 (-128)
private def a3 : Fin 7 → ℤ := f7 86619 86491 86363 86235 86107 85979 86107
private def a4 : Fin 7 → ℤ := f7 (-640) (-768) (-1152) (-1024) (-1152) (-1280) (-1408)
private def a5 : Fin 7 → ℤ := f7 896 768 640 512 384 256 128
private def b0 : Fin 7 → ℤ := f7 6217 4937 (-494) 3145 128 2377 2377
private def b1 : Fin 7 → ℤ := f7 (-3913) (-4041) (-4169) (-4297) (-4425) (-4553) (-11666)
private def b2 : Fin 7 → ℤ := f7 768 640 55 384 165 128 0
private def b3 : Fin 7 → ℤ := f7 3072 2944 2816 2688 2560 2432 2304
private def b4 : Fin 7 → ℤ := f7 512 384 0 128 0 (-128) (-256)
private def b5 : Fin 7 → ℤ := f7 (-512) (-640) (-878) (-896) (-1024) (-1152) (-1280)
private def a6 : Fin 7 → ℤ := f7 1445 933 549 274 0 1097 823
private def a7 : Fin 7 → ℤ := f7 (-68206) (-68626) (-69010) (-69285) (-69559) (-68462) (-68736)
private def a8 : Fin 7 → ℤ := f7 68187 68187 68005 68187 68187 68187 68187
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 62391 62629 62245 62501 62757 64037 64293
private def b7 : Fin 7 → ℤ := f7 (-366) (-128) (-512) (-256) 0 1280 1536
private def b8 : Fin 7 → ℤ := f7 0 0 (-256) 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 92865 92739 92824 92243 90917 91002 91622
private def a13 : Fin 7 → ℤ := f7 1398 1272 1357 776 (-551) 69 154
private def a14 : Fin 7 → ℤ := f7 79896 79512 79019 78525 78141 78434 78653
private def a15 : Fin 7 → ℤ := f7 (-80469) (-80085) (-80049) (-80177) (-80049) (-79774) (-83834)
private def b12 : Fin 7 → ℤ := f7 (-7463) (-3554) 30 (-569) (-335) 0 758
private def b13 : Fin 7 → ℤ := f7 (-1063) (-585) 30 (-569) (-335) 0 758
private def b14 : Fin 7 → ℤ := f7 (-482) (-354) (-847) (-719) 104 926 1538
private def b15 : Fin 7 → ℤ := f7 (-55) 512 786 786 1408 2048 2944
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-4773)
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 (-4059) 0 0
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 (-83072) (-82688) (-82578) (-82194) (-81957) (-81719) (-81463)
private def b17 : Fin 7 → ℤ := f7 81719 81957 82194 82450 82688 83072 83182
private def b18 : Fin 7 → ℤ := f7 (-878) (-494) (-384) 0 238 347 731
private def a19 : Fin 7 → ℤ := f7 148827 148553 148389 148443 148279 148005 147621
private def a20 : Fin 7 → ℤ := f7 384 0 (-274) (-549) (-713) (-878) (-823)
private def a21 : Fin 7 → ℤ := f7 (-256) 128 0 55 (-110) (-384) (-1536)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 (-4608) 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 713 859 603 402 (-9417) 0 146
private def a23 : Fin 7 → ℤ := f7 (-70619) (-64274) (-64475) (-64677) (-64933) (-64786) (-65042)
private def a24 : Fin 7 → ℤ := f7 64841 64640 64439 64238 63982 64128 63872
private def a25 : Fin 7 → ℤ := f7 658 0 (-256) 0 (-256) (-110) (-311)
private def b22 : Fin 7 → ℤ := f7 256 (-4699) 146 0 37 (-110) (-73)
private def b23 : Fin 7 → ℤ := f7 73 110 (-37) 0 (-146) (-110) (-256)
private def b24 : Fin 7 → ℤ := f7 (-6930) 256 (-219) 146 0 37 (-110)
private def b25 : Fin 7 → ℤ := f7 329 183 219 73 110 (-37) 0
private def a26 : Fin 7 → ℤ := f7 475 722 521 265 9 256 0
private def a27 : Fin 7 → ℤ := f7 (-256) (-512) (-768) (-969) (-722) (-475) (-731)
private def a28 : Fin 7 → ℤ := f7 466 210 (-1143) (-247) 0 247 (-9)
private def b26 : Fin 7 → ℤ := f7 (-731) 37 (-165) 146 0 859 1262
private def b27 : Fin 7 → ℤ := f7 (-1536) (-1225) (-1426) (-1115) (-713) 55 0
private def b28 : Fin 7 → ℤ := f7 1115 1061 402 1170 1938 2341 2651
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a23 (xIdx s) + b23 (yIdx s)
  | 5 => a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m2 s
  | 12 => a26 (xIdx s) + b26 (yIdx s)
  | 14 => m3 s + a3 (xIdx s) + a10 (xIdx s) + a22 (xIdx s) + b3 (yIdx s) + b10 (yIdx s) + b22 (yIdx s)
  | 15 => m4 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a24 (xIdx s) + b24 (yIdx s)
  | 25 => a27 (xIdx s) + b27 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a7 (xIdx s) + b4 (yIdx s) + b7 (yIdx s)
  | 31 => m5 s + a13 (xIdx s) + b13 (yIdx s)
  | 33 => m7 s
  | 34 => a17 (xIdx s) + a20 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b25 (yIdx s)
  | 37 => m9 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 45 => m11 s
  | 48 => a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 34 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 8 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 5 && s.val == 4)) && (!(i.val == 5 && s.val == 12))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 8594 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 160 * ((-2 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 65298 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 110 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 12088 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 32 * s ^ 2), (2, a1, (-14), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (38, a5, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 160987 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 96 * s ^ 2), (2, a8, (-4), fun _ => 0), (5, a9, 0, fun _ => 0), (14, a10, 0, fun _ => 0), (38, a11, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 17 * s ^ 2), (7, a14, 0, fun s => 64 * s ^ 2), (3, a15, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 91012 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-4), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, (-4), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 96 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 147621 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a22, (-8), fun _ => 0), (4, a23, 2, fun _ => 0), (24, a24, 0, fun _ => 0), (34, a25, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a26, 0, fun _ => 0), (25, a27, 0, fun _ => 0), (38, a28, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-6), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (38, b5, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 96 * s ^ 2), (2, b8, (-6), fun _ => 0), (5, b9, 0, fun _ => 0), (14, b10, 0, fun _ => 0), (38, b11, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 63781 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 17 * s ^ 2), (7, b14, 2, fun s => 64 * s ^ 2), (3, b15, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 26 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, 2, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 96 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, 2, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b22, 0, fun _ => 0), (4, b23, (-6), fun _ => 0), (24, b24, 0, fun _ => 0), (34, b25, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 147 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b26, 0, fun _ => 0), (25, b27, 0, fun _ => 0), (38, b28, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1263 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 4161926 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -1049393 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 8) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_5_4 : q 5 ≠ 4) (hne_5_12 : q 5 ≠ 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3112533 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 8594 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m2 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 65298 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_8, Xf_41, Yf_14, Yf_8, Yf_41]; linarith
  have h2d_15 : m3 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 110 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 12088 := by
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
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 38)) - (32 * Sx q 6 ^ 2 + 32 * Sx q 3 ^ 2) ≤ 160987 := by
    convert chainVal_zero_le_dpList xq sx0 160987 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_8, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 14) + a11 (xq 38)) - (96 * Sx q 9 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (17 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 91012 := by
    convert chainVal_zero_le_dpList xq sx2 91012 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ 147621 := by
    convert chainVal_zero_le_dpList xq sx4 147621 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a22 (xq 14) + a23 (xq 4) + a24 (xq 24) + a25 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 38)) - (32 * Sy q 6 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_8, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 14) + b11 (yq 38)) - (96 * Sy q 9 ^ 2) ≤ 63781 := by
    convert chainVal_zero_le_dpList yq sy1 63781 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (17 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 26 := by
    convert chainVal_zero_le_dpList yq sy2 26 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (96 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b22 (yq 14) + b23 (yq 4) + b24 (yq 24) + b25 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 147 := by
    convert chainVal_zero_le_dpList yq sy5 147 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1263 := by
    convert chainVal_zero_le_dpList yq sy6 1263 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10)) + (m3 (q 14)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 14) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 14) + a23 (xq 4) + a24 (xq 24) + a25 (xq 34)) + (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 14) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 14) + b23 (yq 4) + b24 (yq 24) + b25 (yq 34)) + (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a23 (xq 4) + b23 (yq 4)) + (a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a16 (xq 6) + a19 (xq 6) + b16 (yq 6) + b19 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a26 (xq 12) + b26 (yq 12)) + 0 + (m3 (q 14) + a3 (xq 14) + a10 (xq 14) + a22 (xq 14) + b3 (yq 14) + b10 (yq 14) + b22 (yq 14)) + (m4 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a24 (xq 24) + b24 (yq 24)) + (a27 (xq 25) + b27 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a7 (xq 26) + b4 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a13 (xq 31) + b13 (yq 31)) + 0 + (m7 (q 33)) + (a17 (xq 34) + a20 (xq 34) + a25 (xq 34) + b17 (yq 34) + b20 (yq 34) + b25 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a28 (xq 38) + b5 (yq 38) + b11 (yq 38) + b28 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a18 (xq 48) + a21 (xq 48) + b18 (yq 48) + b21 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 110 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 32 * Sx q 3 ^ 2 + 96 * Sx q 9 ^ 2 + 17 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 32 * Sy q 3 ^ 2 + 96 * Sy q 9 ^ 2 + 17 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 96 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 3072 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-6661) (-5125) 0 2080 0 0 (-3418)) (f7 38720 1 1 (-7877) 66976 1 42560) (f7 45120 0 (-5381) 67808 (-3653) 68640 61152) (f7 42560 (-3077) 115776 (-3503) 737 2 50240) (f7 (-6661) 81952 (-6661) 1 1 (-730) 36576) (f7 116928 (-6661) (-1178) 1 78624 (-6661) 118080) (f7 (-6661) 65312 71136 1446 (-6661) 129600 (-3376))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 31461 35376 0 0) (f7 0 27973 17893 14853 17829 27675 0) (f7 0 18085 9797 8229 9797 17829 36357) (f7 32208 14981 8229 6661 8229 14939 31909) (f7 0 18085 9797 8229 9797 17787 0) (f7 0 28549 18085 15067 17979 27867 0) (f7 0 0 0 0 37595 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 256 64 0 0) (f7 0 1088 640 320 128 64 0) (f7 0 1280 832 512 320 256 320) (f7 2176 1600 1152 832 640 576 640) (f7 0 2048 1600 1280 1088 1024 0) (f7 0 2624 2176 1856 1664 1600 0) (f7 0 0 0 0 2368 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1835) (-2837) 0 0) (f7 0 (-1259) 85 277 149 (-960) 0) (f7 0 (-107) (-43) 149 (-43) 149 725) (f7 (-107) 85 (-1899) (-3243) (-1899) 341 (-2283)) (f7 0 (-107) (-555) (-1899) (-555) 533 0) (f7 0 (-1835) 21 0 192 (-1152) 0) (f7 0 0 0 0 768 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1877) (-2880) 0 0) (f7 0 (-341) 192 171 107 (-1003) 0) (f7 0 (-149) (-597) (-1941) (-85) 107 299) (f7 (-533) 43 (-1941) 43 (-1941) 299 (-2325)) (f7 0 (-149) (-597) (-85) (-597) 491 0) (f7 0 43 (-85) 107 (-43) 875 0) (f7 0 0 0 0 (-5099) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3392) (-4288) 0 0) (f7 0 (-1984) (-3136) (-12992) (-10752) (-5312) 0) (f7 0 (-2368) (-3520) (-4416) (-5056) (-5440) (-5824)) (f7 (-1429) (-2581) (-14293) (-21248) (-18112) (-11349) (-5696)) (f7 0 (-2965) (-10389) (-17856) (-14720) (-9237) 0) (f7 0 (-5952) (-3989) (-4629) (-8725) (-5653) 0) (f7 0 0 0 0 (-4885) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 7445 6549 0 0) (f7 0 4608 (-491) 7061 6165 4224 0) (f7 0 8896 7829 (-7659) 6037 917 5013) (f7 9408 1152 7360 6720 6165 0 5141) (f7 0 7872 6976 (-6507) 5952 2112 0) (f7 0 7744 2517 832 2112 5696 0) (f7 0 0 0 0 5952 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 5291 5461 0 0) (f7 0 5120 4608 3947 4608 5120 0) (f7 0 4608 2176 213 4096 4608 3733) (f7 5291 3883 0 3755 3925 3755 4437) (f7 0 4608 4096 3925 4096 4608 0) (f7 0 4629 4459 4437 4608 5141 0) (f7 0 0 0 0 4117 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 149 320 0 0) (f7 0 (-21) (-704) (-704) (-533) (-21) 0) (f7 0 (-533) (-2965) (-4928) (-1045) (-533) (-1408)) (f7 149 (-704) (-5141) (-1387) (-1216) (-704) (-704)) (f7 0 (-533) (-3056) (-1216) (-1045) (-581) 0) (f7 0 (-512) (-683) (-704) (-533) 0 0) (f7 0 0 0 0 (-1024) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 4352 5248 0 0) (f7 0 2176 2560 3200 4096 5248 0) (f7 0 1280 1664 2304 3200 4352 5760) (f7 512 640 1024 1664 2560 3712 5120) (f7 0 256 640 1280 2176 3328 0) (f7 0 128 512 1152 2048 3200 0) (f7 0 0 0 0 2176 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 4928 4608 0 0) (f7 0 2688 4224 4608 4288 3968 0) (f7 0 4032 4992 2496 3776 4288 0) (f7 4032 4352 2496 1216 2496 4608 1600) (f7 0 4032 3776 2496 3776 4331 0) (f7 0 4352 4032 4352 4971 4651 0) (f7 0 0 0 0 (-1237) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4651) (-4032) 0 0) (f7 0 (-4331) (-4651) (-6699) (-3776) (-4032) 0) (f7 0 (-4608) (-9244) (-11548) (-9244) (-4352) (-4032)) (f7 (-3968) (-4288) (-3968) (-13796) (-11492) (-4672) (-3712)) (f7 0 (-3968) (-4288) (-4608) (-4672) (-4352) 0) (f7 0 (-4288) (-4608) (-6613) (-4608) (-3648) 0) (f7 0 0 0 0 (-4288) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-960) 469 0 0) (f7 0 4096 2816 2048 1280 (-277) 0) (f7 0 2816 1536 768 (-10304) (-4224) 512) (f7 3328 2048 768 0 (-256) 0 256) (f7 0 768 0 (-256) (-512) (-256) 0) (f7 0 0 (-768) (-6400) (-768) 0 0) (f7 0 0 0 0 (-1024) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 3072 2304 0 0) (f7 0 3328 2048 1280 (-5056) 768 0) (f7 0 (-4992) (-12096) 0 (-256) 0 256) (f7 3072 1280 (-14635) (-17387) (-1024) (-768) 0) (f7 0 512 (-11115) (-1024) (-1280) (-1024) 0) (f7 0 (-256) (-1024) (-1280) (-1024) (-768) 0) (f7 0 0 0 0 (-1280) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2752) (-4075) 0 0) (f7 0 0 448 896 512 0 0) (f7 0 256 768 (-256) 768 512 1024) (f7 (-3499) 768 1280 2731 (-256) 811 (-3200)) (f7 0 299 811 1195 875 555 0) (f7 0 64 299 683 363 43 0) (f7 0 0 0 0 875 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-491) 213 0 0) (f7 0 (-43) (-363) (-683) (-299) (-64) 0) (f7 0 (-555) (-2347) (-4139) (-2347) (-299) 213) (f7 (-512) (-811) (-4139) (-5931) (-4139) (-768) (-939)) (f7 0 (-512) (-2347) (-4139) (-2347) (-256) 0) (f7 0 0 (-512) (-896) (-448) 0 0) (f7 0 0 0 0 (-3264) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3328) (-4523) 0 0) (f7 0 (-2560) (-640) (-320) (-576) (-2261) 0) (f7 0 (-832) (-704) 512 0 (-576) (-5504)) (f7 (-4075) (-256) (-1856) (-3008) (-1856) (-149) (-3776)) (f7 0 (-832) (-256) 299 (-704) (-533) 0) (f7 0 (-3136) (-832) (-533) (-725) (-1109) 0) (f7 0 0 0 0 (-6741) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 1109 683 0 0) (f7 0 1109 725 277 832 1408 0) (f7 0 533 277 (-3563) (-1643) 832 (-299)) (f7 725 149 (-3563) 0 (-3563) 256 832) (f7 0 576 0 (-512) (-1643) 832 0) (f7 0 1152 576 64 640 1216 0) (f7 0 0 0 0 1216 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 1472 (-2539) 0 0) (f7 0 (-1088) 64 768 704 0 0) (f7 0 64 (-768) 0 (-768) 128 (-3520)) (f7 (-2347) 0 (-2176) 0 0 43 (-2048)) (f7 0 (-128) 0 (-2176) 0 171 0) (f7 0 (-1664) (-128) (-85) 171 (-533) 0) (f7 0 0 0 0 (-85) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 789 832 0 0) (f7 0 533 (-619) 85 (-555) 832 0) (f7 0 (-811) (-3755) (-5931) (-3755) 128 832) (f7 661 (-1451) (-5931) (-8107) 704 (-1408) 704) (f7 0 (-811) (-3755) (-5931) (-3755) (-64) 0) (f7 0 0 (-704) (-1536) (-64) 640 0) (f7 0 0 0 0 (-1600) 0 0)
private def a0 : Fin 7 → ℤ := f7 3237 3202 2043 2320 3024 2988 2953
private def a1 : Fin 7 → ℤ := f7 (-8293) (-8329) (-8364) (-8400) (-8436) (-8471) (-8542)
private def a2 : Fin 7 → ℤ := f7 36 0 (-233) (-71) (-155) (-142) (-213)
private def a3 : Fin 7 → ℤ := f7 142 107 (-126) 36 0 (-36) (-1335)
private def a4 : Fin 7 → ℤ := f7 7312 7276 7170 7134 7099 7063 7028
private def a5 : Fin 7 → ℤ := f7 213 107 71 107 (-740) 36 (-71)
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 4011 4011 4011 4011 4011 4011 0
private def b2 : Fin 7 → ℤ := f7 (-4359) (-4359) (-4359) (-4359) (-4359) (-4359) (-4359)
private def b3 : Fin 7 → ℤ := f7 348 348 348 348 220 348 348
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 (-320) 0 0
private def a6 : Fin 7 → ℤ := f7 57 66 0 30 (-36) (-5) (-71)
private def a7 : Fin 7 → ℤ := f7 (-91) 137 71 101 36 66 0
private def a8 : Fin 7 → ℤ := f7 (-203) (-167) (-260) (-181) (-188) (-224) (-245)
private def a9 : Fin 7 → ℤ := f7 43 36 0 (-21) (-43) (-64) (-85)
private def a10 : Fin 7 → ℤ := f7 64 57 21 0 (-21) (-28) (-78)
private def a11 : Fin 7 → ℤ := f7 64 28 7 0 (-7) (-14) (-36)
private def b6 : Fin 7 → ℤ := f7 (-363) (-256) (-277) (-299) (-192) (-85) 21
private def b7 : Fin 7 → ℤ := f7 (-107) 0 (-21) (-43) 64 171 277
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 (-768) 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 64 64 64 0 (-64) (-64) (-64)
private def a13 : Fin 7 → ℤ := f7 2171 4261 4261 4197 4133 4133 4133
private def a14 : Fin 7 → ℤ := f7 (-4069) (-4133) (-4197) (-4197) (-4197) (-4283) (-8379)
private def b12 : Fin 7 → ℤ := f7 7653 14587 9936 14587 14779 14971 15291
private def b13 : Fin 7 → ℤ := f7 (-512) (-3051) (-512) (-192) 0 192 512
private def b14 : Fin 7 → ℤ := f7 (-768) (-448) (-256) (-320) (-256) (-64) 256
private def a15 : Fin 7 → ℤ := f7 (-1803) (-1632) (-1504) (-1333) (-1205) (-1077) (-7797)
private def a16 : Fin 7 → ℤ := f7 (-128) 0 128 299 (-1067) 597 725
private def a17 : Fin 7 → ℤ := f7 (-981) (-597) (-469) (-299) (-384) (-256) 128
private def b15 : Fin 7 → ℤ := f7 (-2085) (-2341) (-2661) (-2341) (-2597) (-2725) (-3045)
private def b16 : Fin 7 → ℤ := f7 2981 2725 805 315 (-496) 2341 (-1328)
private def b17 : Fin 7 → ℤ := f7 (-3925) 128 (-192) 128 (-128) (-256) (-3627)
private def a18 : Fin 7 → ℤ := f7 576 363 235 0 (-235) 149 (-85)
private def a19 : Fin 7 → ℤ := f7 213 (-21) (-597) (-384) (-597) (-213) (-448)
private def a20 : Fin 7 → ℤ := f7 1024 676 555 427 213 597 363
private def b18 : Fin 7 → ℤ := f7 (-4315) (-4101) (-4123) (-4336) (-4123) (-3803) (-3653)
private def b19 : Fin 7 → ℤ := f7 (-997) (-784) (-1168) (-1019) (-805) (-485) (-699)
private def b20 : Fin 7 → ℤ := f7 955 1168 784 933 1083 1467 1253
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a15 (xIdx s) + b15 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => m1 s
  | 8 => m5 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 9 => m7 s + a16 (xIdx s) + b16 (yIdx s)
  | 10 => m8 s
  | 12 => a18 (xIdx s) + b18 (yIdx s)
  | 15 => m3 s + m10 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m12 s
  | 18 => m14 s
  | 22 => m16 s
  | 24 => a17 (xIdx s) + b17 (yIdx s)
  | 25 => a19 (xIdx s) + b19 (yIdx s)
  | 26 => m6 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m4 s + m11 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m9 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m13 s
  | 37 => m15 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a20 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 45 => m17 s
  | 48 => m2 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 34 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 48 * ((2 + X s0 + X s1) ^ 2 + (2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 32 * ((-4 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 42 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 3781 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 80 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 64 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -1280 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 2048 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 1 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 1 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 29 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun _ => 0), (3, a14, 4, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a15, 4, fun _ => 0), (9, a16, 0, fun _ => 0), (24, a17, 0, fun s => 32 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -1631 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a18, 0, fun _ => 0), (25, a19, 0, fun _ => 0), (38, a20, 0, fun s => 96 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 577 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 5 * s ^ 2), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 12 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun _ => 0), (3, b14, 4, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 14779 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b15, (-2), fun _ => 0), (9, b16, 0, fun _ => 0), (24, b17, 0, fun s => 32 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b18, 0, fun _ => 0), (25, b19, 0, fun _ => 0), (38, b20, 0, fun s => 96 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -3653 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1218086 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 599147 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq34 : q 34 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1817233 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_7 : (m1 (q 6) + m2 (q 48)) - 48 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (2 + X (q 6) + X (q 48)) ^ 2 + (2 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_34, Xf_5, Xf_2, Xf_45, Xf_42, Yf_34, Yf_5, Yf_2, Yf_45, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m3 (q 15) + m4 (q 31)) - 32 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-4 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_28, Xf_48, Xf_1, Xf_0, Yf_28, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m5 (q 8) + m6 (q 26)) - 42 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 3781 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m7 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m8 (q 10) + m9 (q 32)) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m10 (q 15) + m11 (q 31)) - 64 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -1280 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m12 (q 16) + m13 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m14 (q 18) + m15 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (8 * Sx q 3 ^ 2) ≤ 2048 := by
    convert chainVal_zero_le_dpList xq sx0 2048 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (1 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2) ≤ 29 := by
    convert chainVal_zero_le_dpList xq sx1 29 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) - (16 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_28, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a15 (xq 4) + a16 (xq 9) + a17 (xq 24)) - (32 * Sx q 5 ^ 2) ≤ -1631 := by
    convert chainVal_zero_le_dpList xq sx3 (-1631) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq34, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_45, Xf_1, Xf_7]; ring
  have hcx_4 : (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 577 := by
    convert chainVal_zero_le_dpList xq sx4 577 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (5 * Sy q 9 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList yq sy1 12 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) - (16 * Sy q 4 ^ 2) ≤ 14779 := by
    convert chainVal_zero_le_dpList yq sy2 14779 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_28, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b15 (yq 4) + b16 (yq 9) + b17 (yq 24)) - (32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq34, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_45, Yf_1, Yf_7]; ring
  have hcy_4 : (b18 (yq 12) + b19 (yq 25) + b20 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -3653 := by
    convert chainVal_zero_le_dpList yq sy4 (-3653) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_44, Xf_13, Xf_7, Yf_44, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 6) + m2 (q 48)) + (m3 (q 15) + m4 (q 31)) + (m5 (q 8) + m6 (q 26)) + (m7 (q 9)) + (m8 (q 10) + m9 (q 32)) + (m10 (q 15) + m11 (q 31)) + (m12 (q 16) + m13 (q 33)) + (m14 (q 18) + m15 (q 37)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) + (a15 (xq 4) + a16 (xq 9) + a17 (xq 24)) + (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) + (b15 (yq 4) + b16 (yq 9) + b17 (yq 24)) + (b18 (yq 12) + b19 (yq 25) + b20 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a15 (xq 4) + b15 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (m1 (q 6)) + 0 + (m5 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + (m7 (q 9) + a16 (xq 9) + b16 (yq 9)) + (m8 (q 10)) + 0 + (a18 (xq 12) + b18 (yq 12)) + 0 + 0 + (m3 (q 15) + m10 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m12 (q 16)) + 0 + (m14 (q 18)) + 0 + 0 + 0 + (m16 (q 22)) + 0 + (a17 (xq 24) + b17 (yq 24)) + (a19 (xq 25) + b19 (yq 25)) + (m6 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m4 (q 31) + m11 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m9 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m13 (q 33)) + 0 + 0 + 0 + (m15 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a20 (xq 38) + b5 (yq 38) + b11 (yq 38) + b20 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m17 (q 45)) + 0 + 0 + (m2 (q 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 32 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 42 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 64 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 3 ^ 2 + 1 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2 + 16 * Sx q 4 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 5 * Sy q 9 ^ 2 + 16 * Sy q 4 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 1920 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_7, h2d_8, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-3432) (-2664) (-2328) 2211 0 0 (-2760)) (f7 19360 0 0 (-1832) 33488 0 21280) (f7 22560 0 (-2400) 33904 (-2056) 34320 30576) (f7 21280 (-1984) 57888 (-2592) (-64) 0 25120) (f7 (-3432) 40976 (-3432) 0 1176 (-736) 18288) (f7 58464 (-3432) (-448) 768 39312 (-3432) 59040) (f7 (-3432) 32656 35568 1080 (-3432) 64800 (-1288))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 15728 17728 0 0) (f7 0 14016 9072 7552 8880 13948 0) (f7 0 9144 5000 4216 5000 8880 17824) (f7 15960 7784 4216 3432 4216 7528 0) (f7 0 9144 5000 4216 5000 8952 0) (f7 0 14088 9144 7624 8952 13896 0) (f7 0 0 0 16000 18302 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 2048 (-408) 0 0) (f7 0 1184 968 1032 2048 460 0) (f7 0 896 672 0 1760 1160 (-504)) (f7 (-96) 800 0 (-672) 1664 2336 0) (f7 0 896 800 0 672 1088 0) (f7 0 608 896 1184 1664 2144 0) (f7 0 0 0 1088 (-982) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 768 0 0 0) (f7 0 (-480) 0 0 (-312) (-1012) 0) (f7 0 (-576) (-288) 0 0 (-312) 0) (f7 (-1152) (-672) (-576) (-288) 192 0 0) (f7 0 (-576) (-672) (-384) 96 (-384) 0) (f7 0 (-672) (-576) (-288) 192 864 0) (f7 0 0 0 (-576) (-2454) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 3249 2801 0 0) (f7 0 0 3633 (-1956) 2609 1276 0) (f7 0 4024 (-3887) (-5121) (-3539) (-413) 2033) (f7 1020 (-1590) (-4424) (-5658) 2488 (-638) 0) (f7 0 3775 3327 (-4175) 2680 205 0) (f7 0 3583 78 2815 362 2168 0) (f7 0 0 0 2751 2559 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 3044 2596 0 0) (f7 0 4011 (-1663) 2852 (-867) 2084 0) (f7 0 3819 3243 (-5326) (-3744) 2020 1828) (f7 4459 (-4) 3179 2731 2283 (-843) 0) (f7 0 903 3122 (-4380) 2475 0 0) (f7 0 3378 (-127) (-881) 157 1963 0) (f7 0 0 0 2546 2354 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 160 140 0 0) (f7 0 8 80 (-620) 80 100 0) (f7 0 (-208) (-1351) 0 20 80 100) (f7 160 60 0 (-20) 0 60 0) (f7 0 (-144) 20 0 (-1275) 80 0) (f7 0 140 80 60 80 260 0) (f7 0 0 0 160 180 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 100 80 0 0) (f7 0 (-52) 20 0 20 40 0) (f7 0 (-268) (-40) (-60) (-1399) 20 40) (f7 100 0 (-60) (-80) (-60) 0 0) (f7 0 20 (-40) (-60) (-40) 20 0) (f7 0 (-16) 20 0 20 200 0) (f7 0 0 0 100 120 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 4336 4784 0 0) (f7 0 3248 3440 3760 4208 4784 0) (f7 0 2800 2992 3312 3760 4336 5040) (f7 2416 2480 2672 2992 3440 4016 0) (f7 0 2288 2480 2800 3248 3824 0) (f7 0 2224 2416 2736 3184 3760 0) (f7 0 0 0 2800 3248 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-440) (-280) 0 0) (f7 0 (-280) (-120) 40 72 (-88) 0) (f7 0 (-120) 40 200 232 72 (-88)) (f7 (-288) (-128) 32 232 72 160 0) (f7 0 (-192) (-32) 128 160 0 0) (f7 0 (-32) (-192) (-32) 320 160 0) (f7 0 0 0 128 (-2230) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-88) 264 0 0) (f7 0 72 (-88) (-56) (-536) 264 0) (f7 0 (-88) 0 (-3568) 0 200 360) (f7 160 0 (-160) (-4688) (-3552) 192 0) (f7 0 160 0 32 (-2368) 352 0) (f7 0 320 (-696) 192 352 512 0) (f7 0 0 0 672 832 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1010) (-324) 0 0) (f7 0 1920 (-3811) 896 512 384 0) (f7 0 1280 640 256 128 0 128) (f7 1792 896 256 (-128) (-6820) (-128) 0) (f7 0 (-3690) (-6140) (-256) (-5657) (-256) 0) (f7 0 (-1663) (-256) (-3875) (-512) (-384) 0) (f7 0 0 0 (-768) (-640) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-882) 1280 0 0) (f7 0 (-377) 1408 (-3989) 640 512 0) (f7 0 (-2454) 768 384 256 (-2510) 256) (f7 1920 1024 384 0 (-128) 0 0) (f7 0 896 (-6012) (-128) (-256) (-128) 0) (f7 0 256 (-128) (-256) (-384) (-256) 0) (f7 0 0 0 (-640) (-512) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-224) (-2368) 0 0) (f7 0 (-1248) (-192) 32 0 (-96) 0) (f7 0 (-264) (-8) (-520) 256 0 (-2464)) (f7 (-264) (-200) 56 (-1032) 248 256 0) (f7 0 (-264) (-8) 0 (-8) 0 0) (f7 0 (-520) (-264) (-8) (-72) (-256) 0) (f7 0 0 0 (-1936) (-2942) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 256 (-192) 0 0) (f7 0 248 64 0 256 512 0) (f7 0 (-8) 0 (-1800) (-904) 256 512) (f7 (-104) (-264) (-256) (-2696) (-64) 192 0) (f7 0 (-8) (-264) (-1800) (-904) 256 0) (f7 0 88 (-8) (-168) 184 440 0) (f7 0 0 0 216 (-766) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-288) (-2072) 0 0) (f7 0 (-1080) (-216) 0 (-24) (-1012) 0) (f7 0 (-288) (-224) (-800) (-224) (-24) (-2168)) (f7 (-1664) 0 (-800) (-1376) (-800) (-32) 0) (f7 0 (-288) 0 (-288) (-224) (-96) 0) (f7 0 (-1152) (-288) (-128) (-96) (-960) 0) (f7 0 0 0 (-416) (-2646) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 416 576 0 0) (f7 0 384 96 (-128) 288 452 0) (f7 0 96 224 288 0 288 576) (f7 320 (-360) 0 (-2984) 0 0 0) (f7 0 24 0 0 0 288 0) (f7 0 312 24 0 216 504 0) (f7 0 0 0 288 (-414) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-352) 384 0 0) (f7 0 0 352 384 544 192 0) (f7 0 280 (-40) (-744) 0 544 (-960)) (f7 536 632 0 (-1448) 0 408 0) (f7 0 404 756 0 0 472 0) (f7 0 52 404 312 472 120 0) (f7 0 0 0 (-624) (-1438) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 40 (-88) 0 0) (f7 0 (-120) (-792) (-1144) (-404) (-52) 0) (f7 0 (-864) (-2336) (-3424) (-2336) (-404) (-184)) (f7 (-56) (-1376) (-56) (-4512) (-3424) (-1120) 0) (f7 0 (-864) (-2336) (-32) (-2336) (-280) 0) (f7 0 (-192) (-864) (-384) (-672) 0 0) (f7 0 0 0 (-32) 0 0 0)
private def a0 : Fin 7 → ℤ := f7 1736 1748 1784 1844 1928 2036 2168
private def a1 : Fin 7 → ℤ := f7 64 64 0 64 64 64 (-1832)
private def a2 : Fin 7 → ℤ := f7 0 0 0 (-13) 0 0 0
private def a3 : Fin 7 → ℤ := f7 (-64) (-64) (-64) (-77) (-64) (-64) (-64)
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 772 (-148) 204 72 4 (-56) (-52)
private def b1 : Fin 7 → ℤ := f7 28 0 (-28) 0 (-28) 0 (-28)
private def b2 : Fin 7 → ℤ := f7 (-40) (-68) (-96) (-68) (-96) (-68) (-96)
private def b3 : Fin 7 → ℤ := f7 96 68 40 68 40 68 40
private def b4 : Fin 7 → ℤ := f7 28 56 28 0 28 0 (-84)
private def b5 : Fin 7 → ℤ := f7 28 0 (-28) 0 (-28) 0 (-84)
private def a6 : Fin 7 → ℤ := f7 164 240 0 (-108) (-64) 132 (-108)
private def a7 : Fin 7 → ℤ := f7 164 240 0 (-108) (-72) 132 (-108)
private def a8 : Fin 7 → ℤ := f7 40 8 (-24) (-56) (-88) (-120) (-152)
private def a9 : Fin 7 → ℤ := f7 (-32) (-64) (-96) (-128) (-160) (-192) (-224)
private def a10 : Fin 7 → ℤ := f7 160 128 96 64 32 0 (-32)
private def a11 : Fin 7 → ℤ := f7 96 64 32 0 (-600) (-64) (-96)
private def b6 : Fin 7 → ℤ := f7 25 12 (-1) 0 (-13) (-12) (-25)
private def b7 : Fin 7 → ℤ := f7 13 0 (-392) (-12) (-25) (-24) (-37)
private def b8 : Fin 7 → ℤ := f7 12 0 (-12) (-24) (-28) (-24) (-52)
private def b9 : Fin 7 → ℤ := f7 (-52) (-64) (-76) (-80) (-76) (-88) (-100)
private def b10 : Fin 7 → ℤ := f7 36 40 28 16 4 (-8) (-12)
private def b11 : Fin 7 → ℤ := f7 52 40 (-436) 16 12 16 4
private def a12 : Fin 7 → ℤ := f7 2913 2788 2969 2354 2535 2716 2897
private def a13 : Fin 7 → ℤ := f7 (-56) (-181) 0 (-615) (-434) (-253) (-72)
private def a14 : Fin 7 → ℤ := f7 (-793) (-221) (-253) (-221) (-197) (-293) (-325)
private def b12 : Fin 7 → ℤ := f7 (-246) (-164) (-82) 0 82 164 246
private def b13 : Fin 7 → ℤ := f7 2800 1091 2964 3046 3128 3210 3292
private def b14 : Fin 7 → ℤ := f7 (-3424) (-3342) (-3260) (-3178) (-3110) (-3014) (-3174)
private def a15 : Fin 7 → ℤ := f7 (-1312) 64 0 (-8) (-72) (-8) (-72)
private def a16 : Fin 7 → ℤ := f7 (-1018) (-944) 16 8 (-1112) 8 (-56)
private def a17 : Fin 7 → ℤ := f7 (-1312) 64 0 (-8) (-72) (-8) (-1584)
private def b15 : Fin 7 → ℤ := f7 (-2336) (-2272) (-2208) (-2176) (-2144) (-2080) (-2016)
private def b16 : Fin 7 → ℤ := f7 (-384) (-320) (-288) (-256) (-1494) (-128) (-64)
private def b17 : Fin 7 → ℤ := f7 128 320 384 416 448 512 576
private def a18 : Fin 7 → ℤ := f7 (-1912) (-1920) (-2080) (-2088) (-2120) (-1960) (-1992)
private def a19 : Fin 7 → ℤ := f7 168 160 0 (-8) (-40) 120 88
private def a20 : Fin 7 → ℤ := f7 80 (-48) (-88) (-120) (-128) 8 0
private def b18 : Fin 7 → ℤ := f7 (-160) (-216) (-104) (-192) (-160) 0 (-320)
private def b19 : Fin 7 → ℤ := f7 (-192) (-160) (-248) (-136) (-256) 0 (-320)
private def b20 : Fin 7 → ℤ := f7 160 136 (-32) 160 160 352 264
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a15 (xIdx s) + b15 (yIdx s)
  | 5 => a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => m0 s
  | 8 => m4 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 9 => m6 s + a16 (xIdx s) + b16 (yIdx s)
  | 10 => m7 s
  | 12 => a18 (xIdx s) + b18 (yIdx s)
  | 15 => m2 s + m9 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 22 => m15 s
  | 24 => a17 (xIdx s) + b17 (yIdx s)
  | 25 => a19 (xIdx s) + b19 (yIdx s)
  | 26 => m5 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m3 s + m10 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m8 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m12 s
  | 37 => m14 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a20 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b20 (yIdx s)
  | 45 => m16 s
  | 48 => m1 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 34 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 27 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 24 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 128 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 16 * ((-4 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 4323 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 5 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 180 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 16 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 2160 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 40 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 72 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 32 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -640 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -8 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 3 * s ^ 2), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1736 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 19 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun _ => 0), (3, a14, 4, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2644 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a15, (-2), fun _ => 0), (9, a16, 0, fun _ => 0), (24, a17, 0, fun s => 16 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a18, 0, fun _ => 0), (25, a19, 0, fun _ => 0), (38, a20, 0, fun s => 48 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -1920 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 8 * s ^ 2), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun s => 7 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun _ => 0), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 1 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -59 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun _ => 0), (3, b14, 4, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b15, 4, fun _ => 0), (9, b16, 0, fun _ => 0), (24, b17, 0, fun s => 16 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -2080 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b18, 0, fun _ => 0), (25, b19, 0, fun _ => 0), (38, b20, 0, fun s => 48 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 608939 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 300442 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq34 : q 34 = 27) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
    by_cases hk34 : i = 34
    · subst hk34; rw [hq34]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 909381 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_7 : (m0 (q 6) + m1 (q 48)) - 24 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 128 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_34, Xf_5, Xf_2, Xf_27, Xf_42, Yf_34, Yf_5, Yf_2, Yf_27, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m2 (q 15) + m3 (q 31)) - 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 4323 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-4 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_28, Xf_48, Xf_1, Xf_0, Yf_28, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m4 (q 8) + m5 (q 26)) - 5 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 180 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m6 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 2160 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m7 (q 10) + m8 (q 32)) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 72 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -640 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -8 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (3 * Sx q 6 ^ 2) ≤ 1736 := by
    convert chainVal_zero_le_dpList xq sx0 1736 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (19 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) - (8 * Sx q 4 ^ 2) ≤ 2644 := by
    convert chainVal_zero_le_dpList xq sx2 2644 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_28, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a15 (xq 4) + a16 (xq 9) + a17 (xq 24)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq34, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_27, Xf_1, Xf_7]; ring
  have hcx_4 : (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -1920 := by
    convert chainVal_zero_le_dpList xq sx4 (-1920) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (8 * Sy q 6 ^ 2 + 7 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ -59 := by
    convert chainVal_zero_le_dpList yq sy1 (-59) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) - (8 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_28, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b15 (yq 4) + b16 (yq 9) + b17 (yq 24)) - (16 * Sy q 5 ^ 2) ≤ -2080 := by
    convert chainVal_zero_le_dpList yq sy3 (-2080) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq34, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_27, Yf_1, Yf_7]; ring
  have hcy_4 : (b18 (yq 12) + b19 (yq 25) + b20 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_44, Xf_13, Xf_7, Yf_44, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 6) + m1 (q 48)) + (m2 (q 15) + m3 (q 31)) + (m4 (q 8) + m5 (q 26)) + (m6 (q 9)) + (m7 (q 10) + m8 (q 32)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) + (a15 (xq 4) + a16 (xq 9) + a17 (xq 24)) + (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) + (b15 (yq 4) + b16 (yq 9) + b17 (yq 24)) + (b18 (yq 12) + b19 (yq 25) + b20 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a15 (xq 4) + b15 (yq 4)) + (a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (m0 (q 6)) + 0 + (m4 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + (m6 (q 9) + a16 (xq 9) + b16 (yq 9)) + (m7 (q 10)) + 0 + (a18 (xq 12) + b18 (yq 12)) + 0 + 0 + (m2 (q 15) + m9 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + 0 + (m15 (q 22)) + 0 + (a17 (xq 24) + b17 (yq 24)) + (a19 (xq 25) + b19 (yq 25)) + (m5 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m3 (q 31) + m10 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m8 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m12 (q 33)) + 0 + 0 + 0 + (m14 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a20 (xq 38) + b5 (yq 38) + b11 (yq 38) + b20 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (m1 (q 48)) = _; abel
  have hbud : (24 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 5 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 3 * Sx q 6 ^ 2 + 19 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 8 * Sx q 4 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 7 * Sy q 3 ^ 2 + 1 * Sy q 3 ^ 2 + 8 * Sy q 4 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 960 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 6), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_7, h2d_8, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-8134) (-5062) 1 149 (-3065) 0 (-1551)) (f7 77440 1 0 (-3828) 133952 (-2875) 85120) (f7 90240 23434 (-3343) 135616 (-2932) 137280 122304) (f7 85120 (-2036) 231552 (-4349) 4244 1 100480) (f7 (-8134) 163904 (-8134) 29424 1 1852 14717) (f7 233856 (-8134) 4001 9393 157248 (-8134) 236160) (f7 (-8134) 130624 142272 8855 (-8134) 259200 (-1328))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 57925 65964 0 0) (f7 0 51050 30361 24428 30030 50623 0) (f7 0 30808 14406 11270 14406 30123 66688) (f7 58629 24957 11270 8134 11270 24693 58017) (f7 0 30889 14406 11270 14406 30389 0) (f7 0 51529 30982 25049 30652 51102 0) (f7 0 0 0 58842 68059 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 512 128 0 0) (f7 0 2176 1280 640 256 128 0) (f7 0 2560 1664 1024 640 512 640) (f7 4352 3200 2304 1664 1280 1152 1280) (f7 0 4096 3200 2560 2176 2048 0) (f7 0 5248 4352 3712 3328 3200 0) (f7 0 0 0 5120 4736 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 6630 4838 0 0) (f7 0 10982 8166 5862 4070 2790 0) (f7 0 9190 7398 5606 3814 (-7238) 1766) (f7 10214 7910 (-24420) 4838 4070 (-9424) 1796) (f7 0 7142 (-17808) (-22736) 3302 (-5372) 0) (f7 0 0 (-6077) 0 (-5360) 174 0) (f7 0 0 0 3844 3076 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-512) (-2304) 0 0) (f7 0 3840 1024 (-16687) (-11792) (-4352) 0) (f7 0 2048 256 (-1536) (-3328) (-14380) (-5376)) (f7 3072 768 (-1024) (-2304) (-31176) (-17590) (-5346)) (f7 0 0 (-14804) (-30901) (-24565) (-13538) 0) (f7 0 (-256) (-2048) (-16373) (-13526) (-7992) 0) (f7 0 0 0 (-3298) (-4066) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 10797 10422 0 0) (f7 0 10998 8976 9498 8962 9673 0) (f7 0 8576 4057 (-265) 8749 9298 9673) (f7 11372 9498 (-121) (-4443) (-466) 8923 9619) (f7 0 9552 8749 0 8749 9298 0) (f7 0 9177 8802 7277 9123 10248 0) (f7 0 0 0 9123 9498 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 9495 10543 0 0) (f7 0 9330 9097 9794 9419 9794 0) (f7 0 10169 4178 (-144) 9044 9419 9794) (f7 11668 9794 0 8294 (-345) 9794 9740) (f7 0 9631 5193 8669 4848 10169 0) (f7 0 9298 8923 9298 9994 10543 0) (f7 0 0 0 9245 9619 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 20569 22361 0 0) (f7 0 16217 16985 18265 20057 22361 0) (f7 0 14425 15193 16473 18265 20569 23385) (f7 12889 13145 13913 15193 16985 19289 22105) (f7 0 12377 13145 14425 16217 18521 0) (f7 0 12121 12889 14169 15961 18265 0) (f7 0 0 0 14425 16217 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2833) 905 0 0) (f7 0 (-1653) 1948 2185 2825 (-1226) 0) (f7 0 1500 1280 (-1746) 814 2185 1545) (f7 1500 1656 640 0 640 2560 (-2925)) (f7 0 1419 1280 (-1746) 1280 1920 0) (f7 0 1966 1326 1564 3200 2560 0) (f7 0 0 0 (-3749) (-7270) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2560) (-1326) 0 0) (f7 0 (-1920) (-2560) (-6237) (-1280) (-1419) 0) (f7 0 (-4783) (-1920) 0 (-1016) (-1656) (-1500)) (f7 (-1545) (-6575) (-2185) (-1545) (-1308) (-1500) (-860)) (f7 0 (-2185) (-9481) (-2185) (-1948) (-1308) 0) (f7 0 (-1545) (-2185) (-1545) (-1308) (-668) 0) (f7 0 0 0 375 612 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 5632 4096 0 0) (f7 0 (-6318) (-10973) (-12335) (-7184) 1024 0) (f7 0 (-16349) (-26314) (-512) (-1024) (-512) 0) (f7 5632 2048 (-512) (-2048) (-2560) (-2048) (-512)) (f7 0 (-14298) (-1024) (-2560) (-3072) (-2560) 0) (f7 0 0 (-1536) (-2048) (-2560) (-1024) 0) (f7 0 0 0 (-2560) (-2048) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 6656 5120 0 0) (f7 0 8192 5632 4096 2560 2048 0) (f7 0 (-15325) (-14119) (-29961) (-22344) 512 1024) (f7 7680 (-17345) (-18855) (-35209) (-512) 0 512) (f7 0 2560 1024 (-512) (-1024) (-512) 0) (f7 0 (-5862) (-512) (-1024) (-512) 1024 0) (f7 0 0 0 (-1536) (-1024) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-7925) (-10780) 0 0) (f7 0 (-6234) (-1097) (-348) (-766) (-5807) 0) (f7 0 (-1544) (-695) (-1719) (-695) (-860) (-11504)) (f7 (-611) (-877) (-1719) (-4791) (-2743) (-101) 0) (f7 0 (-1625) (-695) (-1719) (-695) (-1125) 0) (f7 0 (-2649) (-1719) (-695) (-1388) (-6286) 0) (f7 0 0 0 (-704) (-364) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 704 (-616) 0 0) (f7 0 2149 1388 695 1719 2649 0) (f7 0 1125 (-2818) 1719 (-2818) 1625 (-1339)) (f7 0 101 (-6402) 2743 1719 877 611) (f7 0 860 695 (-6402) (-2818) 1544 0) (f7 0 1790 766 (-20) 1097 2121 0) (f7 0 0 0 1372 2121 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-228) 924 0 0) (f7 0 (-1380) (-228) 265 103 (-1049) 0) (f7 0 (-491) 661 (-2898) 1161 9 0) (f7 (-767) 385 (-491) 0 9 0 (-6125)) (f7 0 (-757) 302 9 0 (-72) 0) (f7 0 (-1909) (-850) 293 (-519) (-1224) 0) (f7 0 0 0 (-6949) (-10726) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 859 (-204) 0 0) (f7 0 1224 519 (-524) 850 1909 0) (f7 0 72 (-4455) (-8295) (-4455) 757 (-928)) (f7 1152 0 (-9) 1143 491 (-789) 767) (f7 0 (-9) (-1161) (-8295) (-4455) 491 0) (f7 0 1049 (-103) (-1145) 228 1380 0) (f7 0 0 0 228 1380 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2321) (-4408) 0 0) (f7 0 28 1436 1417 1767 (-970) 0) (f7 0 1436 2816 (-3282) (-466) 1767 (-5131)) (f7 (-520) 888 2296 2816 4224 1499 (-2413)) (f7 0 907 (-466) (-3282) (-466) 1408 0) (f7 0 (-1876) 981 796 1408 (-1449) 0) (f7 0 0 0 (-612) 796 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 612 61 0 0) (f7 0 0 (-1408) (-3330) (-1444) 427 0) (f7 0 (-1408) (-8285) (-12637) (-8285) (-1538) 501) (f7 (-91) (-2816) (-4224) (-16989) (-12637) (-888) 520) (f7 0 (-2304) (-8285) (-1408) (-2816) (-1436) 0) (f7 0 (-359) (-1767) (-1417) (-1436) (-28) 0) (f7 0 0 0 (-304) (-28) 0 0)
private def a0 : Fin 7 → ℤ := f7 12280 12166 12052 11410 11824 11710 11596
private def a1 : Fin 7 → ℤ := f7 228 114 0 (-114) (-228) (-342) (-456)
private def a2 : Fin 7 → ℤ := f7 1255 1141 707 912 442 684 570
private def a3 : Fin 7 → ℤ := f7 114 0 (-433) (-228) (-1448) (-456) (-570)
private def a4 : Fin 7 → ℤ := f7 0 (-114) (-228) (-342) (-456) (-570) (-912)
private def a5 : Fin 7 → ℤ := f7 114 0 (-114) 0 (-114) (-228) (-342)
private def b0 : Fin 7 → ℤ := f7 (-363) (-363) (-182) 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 (-182) 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 (-12004) (-12004) (-12367) (-12004) (-12004) (-12004) (-12004)
private def b4 : Fin 7 → ℤ := f7 12004 12004 12004 12004 12004 12004 12004
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 (-6041) (-4604) (-4609) (-4604) (-4609) (-4595) (-4600)
private def a7 : Fin 7 → ℤ := f7 8424 8438 8433 8438 8433 8446 8442
private def a8 : Fin 7 → ℤ := f7 (-3857) (-3843) (-3857) (-3843) (-3829) (-3843) (-3857)
private def a9 : Fin 7 → ℤ := f7 971 957 0 929 943 922 908
private def a10 : Fin 7 → ℤ := f7 (-985) (-971) (-985) (-971) (-985) (-999) (-1026)
private def a11 : Fin 7 → ℤ := f7 14 0 (-14) 0 (-14) 0 14
private def b6 : Fin 7 → ℤ := f7 46 37 (-354) 0 (-9) 0 (-9)
private def b7 : Fin 7 → ℤ := f7 28 18 (-9) (-18) (-28) (-18) (-28)
private def b8 : Fin 7 → ℤ := f7 55 37 18 37 18 0 (-18)
private def b9 : Fin 7 → ℤ := f7 (-1867) (-4034) (-1903) (-1992) (-1903) (-1922) (-1940)
private def b10 : Fin 7 → ℤ := f7 1922 1903 0 1867 1848 1830 1848
private def b11 : Fin 7 → ℤ := f7 55 37 18 37 18 0 (-18)
private def a12 : Fin 7 → ℤ := f7 (-133) (-4268) (-44) (-172) (-128) (-84) (-39)
private def a13 : Fin 7 → ℤ := f7 (-5723) (-4140) 84 (-44) 0 44 89
private def a14 : Fin 7 → ℤ := f7 (-2968) 84 (-44) (-401) (-125) (-253) (-3884)
private def b12 : Fin 7 → ℤ := f7 (-958) (-638) (-319) 0 319 638 958
private def b13 : Fin 7 → ℤ := f7 (-958) (-638) (-11490) 0 319 638 958
private def b14 : Fin 7 → ℤ := f7 (-191) 128 447 766 1086 1405 1724
private def a15 : Fin 7 → ℤ := f7 (-4067) 311 108 0 (-108) (-311) (-695)
private def a16 : Fin 7 → ℤ := f7 789 405 202 0 (-108) (-216) (-419)
private def a17 : Fin 7 → ℤ := f7 35 419 216 108 0 (-202) (-1354)
private def b15 : Fin 7 → ℤ := f7 (-331) (-109) 0 109 331 440 549
private def b16 : Fin 7 → ℤ := f7 (-331) (-109) 0 109 331 440 549
private def b17 : Fin 7 → ℤ := f7 (-662) (-440) (-331) (-222) 0 109 219
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-4330) 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 275 265 9 0 (-256) (-356) (-521)
private def a19 : Fin 7 → ℤ := f7 0 (-9) (-265) (-275) (-531) (-540) (-796)
private def a20 : Fin 7 → ℤ := f7 1692 1683 1427 1417 1161 1061 896
private def a21 : Fin 7 → ℤ := f7 (-521) (-1294) (-877) (-887) (-1143) (-1152) (-1408)
private def b21 : Fin 7 → ℤ := f7 (-1) 132 0 133 0 133 (-758)
private def b22 : Fin 7 → ℤ := f7 757 890 (-1) (-134) 0 (-133) 0
private def b23 : Fin 7 → ℤ := f7 (-398) (-265) (-134) (-1) (-134) 0 (-6125)
private def b24 : Fin 7 → ℤ := f7 1024 256 0 133 0 134 1
private def a22 : Fin 7 → ℤ := f7 360 429 0 69 9 (-51) (-110)
private def a23 : Fin 7 → ℤ := f7 (-18) 51 (-378) (-309) (-369) (-429) (-488)
private def a24 : Fin 7 → ℤ := f7 410 132 (-1054) 0 (-60) (-119) (-51)
private def b25 : Fin 7 → ℤ := f7 (-670) (-390) (-464) (-221) (-280) 0 (-6251)
private def b26 : Fin 7 → ℤ := f7 221 464 390 634 611 891 832
private def b27 : Fin 7 → ℤ := f7 (-611) (-670) (-2464) (-501) (-221) (-243) 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a18 (xIdx s) + b21 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a15 (xIdx s) + b15 (yIdx s) + b18 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 9 => m5 s + a19 (xIdx s) + b22 (yIdx s)
  | 10 => m6 s
  | 12 => a22 (xIdx s) + b25 (yIdx s)
  | 15 => m1 s + m8 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a20 (xIdx s) + b23 (yIdx s)
  | 25 => a23 (xIdx s) + b26 (yIdx s)
  | 26 => m4 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m2 s + m9 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m7 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m11 s
  | 34 => a16 (xIdx s) + a21 (xIdx s) + b16 (yIdx s) + b19 (yIdx s) + b24 (yIdx s)
  | 37 => m13 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a24 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b27 (yIdx s)
  | 45 => m15 s
  | 48 => a17 (xIdx s) + b17 (yIdx s) + b20 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 34 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 32 && s.val == 3)) && (!(i.val == 34 && s.val == 27)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 64 * ((-4 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ -2556 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 93 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 18568 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 11865 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 160 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -2048 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 28 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 12283 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 2 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 3 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 4 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun _ => 0), (3, a14, 4, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, (-4), fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun s => 96 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -107 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, (-2), fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 2 * s ^ 2), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 8 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun _ => 0), (3, b14, 4, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1278 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 55 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 2 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 2, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b21, (-2), fun _ => 0), (9, b22, 0, fun _ => 0), (24, b23, 0, fun _ => 0), (34, b24, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1024 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b25, 0, fun _ => 0), (25, b26, 0, fun _ => 0), (38, b27, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2531134 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1092627 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_32_3 : q 32 ≠ 3) (hne_34_27 : q 34 ≠ 27) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
    have hc3 : (!(i.val == 34 && (q i).val == 27)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 27) = false := beq_false_of_ne (fun e => hne_34_27 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3623761 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ -2556 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-4 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_28, Xf_48, Xf_1, Xf_0, Yf_28, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 93 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 18568 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m5 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 11865 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m6 (q 10) + m7 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -2048 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (28 * Sx q 3 ^ 2) ≤ 12283 := by
    convert chainVal_zero_le_dpList xq sx0 12283 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (2 * Sx q 9 ^ 2 + 3 * Sx q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx1 4 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) - (32 * Sx q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx2 1 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_28, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ -107 := by
    convert chainVal_zero_le_dpList xq sx3 (-107) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (2 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy1 8 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) - (32 * Sy q 4 ^ 2) ≤ 1278 := by
    convert chainVal_zero_le_dpList yq sy2 1278 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_28, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (55 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy3 2 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b21 (yq 4) + b22 (yq 9) + b23 (yq 24) + b24 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1024 := by
    convert chainVal_zero_le_dpList yq sy5 1024 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_44, Xf_13, Xf_7, Yf_44, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 9)) + (m6 (q 10) + m7 (q 32)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) + (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 4) + b22 (yq 9) + b23 (yq 24) + b24 (yq 34)) + (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a18 (xq 4) + b21 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a15 (xq 6) + b15 (yq 6) + b18 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + (m5 (q 9) + a19 (xq 9) + b22 (yq 9)) + (m6 (q 10)) + 0 + (a22 (xq 12) + b25 (yq 12)) + 0 + 0 + (m1 (q 15) + m8 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a20 (xq 24) + b23 (yq 24)) + (a23 (xq 25) + b26 (yq 25)) + (m4 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m9 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m7 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m11 (q 33)) + (a16 (xq 34) + a21 (xq 34) + b16 (yq 34) + b19 (yq 34) + b24 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a24 (xq 38) + b5 (yq 38) + b11 (yq 38) + b27 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a17 (xq 48) + b17 (yq 48) + b20 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 93 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 28 * Sx q 3 ^ 2 + 2 * Sx q 9 ^ 2 + 3 * Sx q 3 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 2 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 32 * Sy q 4 ^ 2 + 55 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 3840 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-24212) (-18068) 1 12835 1 1 1) (f7 (-4824) 1 0 8574 267904 0 170240) (f7 180480 1 (-14466) 271232 (-14757) 274560 244608) (f7 170240 (-11736) 463104 (-14074) 1 1 200960) (f7 (-24212) 327808 (-24212) 41970 10696 (-4568) 11992) (f7 467712 (-24212) 842 1 314496 (-24212) 472320) (f7 (-24212) 261248 284544 10622 (-24212) 518400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 122422 138542 0 0) (f7 0 109187 68850 57407 68355 108385 0) (f7 0 69652 36756 30484 36756 68423 139497) (f7 125930 57970 30484 24212 30484 57099 122729) (f7 139156 69652 36756 30484 36756 68491 0) (f7 0 111167 69720 58277 69225 108777 0) (f7 0 0 0 125119 141238 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 670 0 0 0) (f7 0 (-1997) (-670) (-1340) (-2010) (-1340) 0) (f7 0 (-670) (-2679) (-3349) (-2679) (-2010) (-1340)) (f7 2010 (-1340) (-21594) (-4019) (-3349) (-1340) (-670)) (f7 (-631) (-2010) (-2679) (-19554) (-2679) (-670) 0) (f7 0 (-2679) (-3349) (-2679) (-2010) 0 0) (f7 0 0 0 (-2010) (-2679) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 2679 2010 0 0) (f7 0 2010 0 (-670) 0 (-670) 0) (f7 0 0 (-2010) (-2679) (-2010) (-1340) (-670)) (f7 2679 (-6293) (-2679) (-29248) (-20079) (-670) 0) (f7 670 (-1340) (-2010) (-2679) (-2010) 0 0) (f7 0 (-2010) (-2679) (-2010) (-1340) 670 0) (f7 0 0 0 (-1340) (-670) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 33610 37194 0 0) (f7 0 24906 26442 29002 32586 37194 0) (f7 0 21322 22858 25418 29002 33610 39242) (f7 18250 18762 20298 22858 26442 31050 36682) (f7 16714 17226 18762 21322 24906 29514 0) (f7 0 16714 18250 20810 24394 29002 0) (f7 0 0 0 21322 24906 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-24252) (-22972) 0 0) (f7 0 (-21743) (-20463) (-20412) (-19968) (-25822) 0) (f7 0 (-21265) (-19183) (-27665) (-22545) (-19968) (-21248)) (f7 (-31976) (-19985) (-20002) (-32785) (-20002) (-20105) (-28774)) (f7 (-33809) (-21265) (-21282) (-27665) (-21282) (-20105) 0) (f7 0 (-20053) (-21333) (-21282) (-20002) (-26214) 0) (f7 0 0 0 (-18773) (-35891) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 20053 21333 0 0) (f7 0 20105 14114 22562 14336 21265 0) (f7 0 20105 0 (-9353) (-273) 19985 21265) (f7 21248 19968 (-8960) (-18313) 19183 20463 22545) (f7 22528 21248 19968 (-8841) 20463 21743 0) (f7 0 22528 21248 21692 21743 23023 0) (f7 0 0 0 25532 25583 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 8415 5610 0 0) (f7 0 13090 8415 3740 935 0 0) (f7 0 (-21079) (-44386) 935 (-45997) (-17182) (-1870)) (f7 (-1737) (-27099) 935 (-1870) (-2805) (-3740) (-2805)) (f7 11220 4675 0 (-56763) (-44997) (-2805) 0) (f7 0 3740 935 (-1870) (-2805) 0 0) (f7 0 0 0 (-935) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 10285 7480 0 0) (f7 0 (-3474) 10285 (-27546) (-20457) 1870 0) (f7 0 (-19209) (-21767) (-55892) (-44127) (-935) 0) (f7 133 7480 2805 (-67323) (-55558) (-27017) (-935)) (f7 5610 6545 (-20768) (-935) (-43127) (-935) 0) (f7 0 5610 2805 0 (-19060) 1870 0) (f7 0 0 0 935 1870 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-410) 0 0 0) (f7 0 (-11776) (-2543) (-1365) (-2048) (-4096) 0) (f7 0 (-3345) (-1553) (-5649) (-68) (-2116) (-68)) (f7 (-18152) (-2031) (-5649) 6827 0 (-1161) (-14950)) (f7 (-1297) (-3345) (-1365) 683 (-1553) (-2116) 0) (f7 0 (-3703) (-3413) (-1365) (-2918) (-2901) 0) (f7 0 0 0 (-3413) (-1365) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 3413 5461 0 0) (f7 0 2901 2918 922 3413 3703 0) (f7 0 2116 (-5308) (-12476) (-5308) 3345 (-529)) (f7 (-402) 358 (-12476) (-19644) (-12476) 1229 2799) (f7 (-188) 2116 (-5308) (-12476) (-5308) 3345 0) (f7 0 4096 2048 1365 2543 3311 0) (f7 0 0 0 410 2458 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-9745) 870 0 0) (f7 0 (-1997) 307 870 802 (-6588) 0) (f7 0 (-427) 1877 4915 3038 734 (-15940)) (f7 (-1997) 307 0 (-9455) 0 3004 734) (f7 (-15599) (-495) 1741 0 0 700 0) (f7 0 (-2389) (-563) 0 (-68) (-1587) 0) (f7 0 0 0 (-12442) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 2304 137 0 0) (f7 0 1587 68 (-2441) 563 2389 0) (f7 0 (-700) (-9694) (-17374) (-9694) 495 2799) (f7 (-1204) (-3004) (-17374) (-25054) (-17374) (-2133) 1997) (f7 1570 (-734) (-3038) (-17374) (-9694) 427 0) (f7 0 1502 (-802) (-3311) (-307) 1997 0) (f7 0 0 0 1434 (-2560) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-870) (-7765) 0 0) (f7 0 (-410) 2406 1946 2901 1980 0) (f7 0 1604 4420 (-6844) (-1212) 2833 (-8721)) (f7 (-1434) 1382 0 (-12476) (-6844) 2253 (-3857)) (f7 (-8380) 2014 (-1212) (-6844) 5632 2765 0) (f7 0 (-802) 1536 1075 2031 0 0) (f7 0 0 0 (-6246) (-10462) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 1741 597 0 0) (f7 0 0 (-4591) (-8124) (-4096) 802 0) (f7 0 (-2816) (-17425) (-26129) (-17425) (-2014) (-358)) (f7 563 (-8687) (-26129) (-34833) (-26129) (-7817) 1434) (f7 (-17) (-5393) (-17425) (-26129) (-4420) (-1604) 0) (f7 0 (-1980) (-5461) (-1946) (-2406) 410 0) (f7 0 0 0 870 (-2099) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 135 539 1212 2154 3366 4847
private def a1 : Fin 7 → ℤ := f7 (-15209) (-15559) (-15209) (-15209) (-15209) (-15209) (-15209)
private def a2 : Fin 7 → ℤ := f7 10950 10950 9311 10950 8876 10950 10950
private def a3 : Fin 7 → ℤ := f7 991 4260 4260 4260 4260 4260 4260
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 6758 4395 (-6859) 1203 375 (-126) 256
private def b1 : Fin 7 → ℤ := f7 (-239) (-299) (-358) (-418) (-478) (-538) (-597)
private def b2 : Fin 7 → ℤ := f7 896 836 427 717 657 597 538
private def b3 : Fin 7 → ℤ := f7 299 239 179 119 (-1015) 0 (-60)
private def b4 : Fin 7 → ℤ := f7 (-60) (-119) (-179) (-239) (-299) (-358) (-418)
private def b5 : Fin 7 → ℤ := f7 60 (-119) (-5214) (-119) (-179) (-239) (-299)
private def a6 : Fin 7 → ℤ := f7 (-5116) (-5410) (-5764) (-6059) (-6413) (-6707) (-7002)
private def a7 : Fin 7 → ℤ := f7 1946 1591 1237 943 649 294 0
private def a8 : Fin 7 → ℤ := f7 (-12698) 828 768 512 256 0 (-15394)
private def a9 : Fin 7 → ℤ := f7 15963 15707 14588 15195 7323 14683 14427
private def a10 : Fin 7 → ℤ := f7 (-15588) (-15844) (-16100) (-16356) (-16612) (-16868) (-17124)
private def a11 : Fin 7 → ℤ := f7 256 (-512) (-768) (-512) (-768) (-1024) (-1280)
private def b6 : Fin 7 → ℤ := f7 196 98 0 98 0 482 384
private def b7 : Fin 7 → ℤ := f7 (-188) (-286) (-384) (-286) (-384) 98 0
private def b8 : Fin 7 → ℤ := f7 (-1101) (-905) (-708) (-785) (-589) (-393) (-589)
private def b9 : Fin 7 → ℤ := f7 (-512) (-316) (-393) (-196) 0 (-196) 0
private def b10 : Fin 7 → ℤ := f7 (-316) (-119) (-196) 0 196 0 196
private def b11 : Fin 7 → ℤ := f7 196 0 196 393 316 512 708
private def a12 : Fin 7 → ℤ := f7 1857 (-607) 857 0 (-143) (-1000) (-1142)
private def a13 : Fin 7 → ℤ := f7 2999 2410 1999 1142 1000 143 0
private def a14 : Fin 7 → ℤ := f7 23840 23198 20919 22199 21431 21287 21143
private def a15 : Fin 7 → ℤ := f7 (-24110) (-21175) (-21431) (-21687) (-21431) (-20663) (-19768)
private def b12 : Fin 7 → ℤ := f7 42847 43370 43893 44981 45504 40702 47116
private def b13 : Fin 7 → ℤ := f7 (-2135) (-1612) (-21837) 0 523 1046 2135
private def b14 : Fin 7 → ℤ := f7 (-3913) (-3657) (-3223) (-2046) (-2677) (-1146) (-712)
private def b15 : Fin 7 → ℤ := f7 256 1024 1570 597 2065 2253 461
private def a16 : Fin 7 → ℤ := f7 836 802 34 0 (-34) (-68) (-836)
private def a17 : Fin 7 → ℤ := f7 905 (-1348) 102 68 34 (-734) (-768)
private def a18 : Fin 7 → ℤ := f7 34 802 34 0 (-34) (-68) (-2372)
private def b16 : Fin 7 → ℤ := f7 (-1161) (-461) (-495) (-700) 0 700 (-6980)
private def b17 : Fin 7 → ℤ := f7 (-461) (-666) (-700) 0 529 495 461
private def b18 : Fin 7 → ℤ := f7 (-10181) (-461) (-495) (-700) 0 700 (-1399)
private def a19 : Fin 7 → ℤ := f7 (-10917) (-10917) (-10917) (-10917) (-10917) (-10917) (-10917)
private def a20 : Fin 7 → ℤ := f7 10917 10917 10917 10917 10917 10917 10917
private def a21 : Fin 7 → ℤ := f7 (-10917) (-10917) (-10917) (-10917) (-10917) (-10917) (-10917)
private def b19 : Fin 7 → ℤ := f7 (-9021) 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-16744) (-13835) (-14347) (-13904) (-14416) (-14706) (-14996)
private def a23 : Fin 7 → ℤ := f7 (-10547) (-6656) (-3747) (-419) (-931) (-444) (-956)
private def a24 : Fin 7 → ℤ := f7 (-444) 0 (-512) (-68) (-580) (-870) (-1161)
private def a25 : Fin 7 → ℤ := f7 870 580 68 512 0 444 (-68)
private def b22 : Fin 7 → ℤ := f7 (-614) (-427) (-239) (-51) 0 324 (-1911)
private def b23 : Fin 7 → ℤ := f7 239 563 (-7526) (-1485) (-5188) (-1109) (-14992)
private def b24 : Fin 7 → ℤ := f7 (-375) (-188) 0 188 119 563 (-1673)
private def b25 : Fin 7 → ℤ := f7 922 (-614) (-1126) (-802) (-751) (-563) (-375)
private def a26 : Fin 7 → ℤ := f7 0 0 (-68) (-324) (-802) (-870) (-870)
private def a27 : Fin 7 → ℤ := f7 3641 3163 2907 2839 2770 2770 2293
private def a28 : Fin 7 → ℤ := f7 (-1968) (-2497) (-4033) (-2770) (-2770) (-2839) (-3317)
private def b26 : Fin 7 → ℤ := f7 (-14433) (-14126) (-14194) (-13887) (-13955) (-13255) (-13392)
private def b27 : Fin 7 → ℤ := f7 (-1041) (-734) (-802) (-495) (-631) 68 0
private def b28 : Fin 7 → ℤ := f7 13887 13750 14057 13989 13084 14620 14928
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a22 (xIdx s) + b22 (yIdx s)
  | 5 => a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 9 => m2 s + a23 (xIdx s) + b23 (yIdx s)
  | 10 => m3 s
  | 12 => a26 (xIdx s) + b26 (yIdx s)
  | 15 => m5 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a24 (xIdx s) + b24 (yIdx s)
  | 25 => a27 (xIdx s) + b27 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m6 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m4 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m8 s
  | 34 => a17 (xIdx s) + a20 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b25 (yIdx s)
  | 37 => m10 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 45 => m12 s
  | 48 => a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 34 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 28)) && (!(i.val == 9 && s.val == 28)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 167 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -3332 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 128 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 16202 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 320 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 233 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -1816 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 33 * s ^ 2), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 96 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 24 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 64 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -6155 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 22 * s ^ 2), (7, a14, 0, fun s => 128 * s ^ 2), (3, a15, 2, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 777 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-4), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun s => 192 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, (-4), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -10917 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a22, (-2), fun _ => 0), (9, a23, 0, fun _ => 0), (24, a24, 0, fun _ => 0), (34, a25, 0, fun s => 128 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -14347 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a26, 0, fun _ => 0), (25, a27, 0, fun _ => 0), (38, a28, 0, fun s => 384 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 64 * s ^ 2), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun s => 14 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 6 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 24 * s ^ 2), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 49 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 8 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 22 * s ^ 2), (7, b14, 2, fun s => 128 * s ^ 2), (3, b15, 8, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 43897 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, 2, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 174 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -457 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, 2, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b22, (-2), fun _ => 0), (9, b23, 0, fun _ => 0), (24, b24, 0, fun _ => 0), (34, b25, 0, fun s => 128 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 325 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b26, 0, fun _ => 0), (25, b27, 0, fun _ => 0), (38, b28, 0, fun s => 384 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 4735419 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2568442 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_28 : q 7 ≠ 28) (hne_9_28 : q 9 ≠ 28) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 28)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 28) = false := beq_false_of_ne (fun e => hne_7_28 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 28)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 28) = false := beq_false_of_ne (fun e => hne_9_28 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7303861 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 167 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -3332 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 16202 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m3 (q 10) + m4 (q 32)) - 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 233 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -1816 := by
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
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (33 * Sx q 6 ^ 2) ≤ 96 := by
    convert chainVal_zero_le_dpList xq sx0 96 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (24 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2) ≤ -6155 := by
    convert chainVal_zero_le_dpList xq sx1 (-6155) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (22 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ 777 := by
    convert chainVal_zero_le_dpList xq sx2 777 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (192 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ -10917 := by
    convert chainVal_zero_le_dpList xq sx4 (-10917) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a22 (xq 4) + a23 (xq 9) + a24 (xq 24) + a25 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ -14347 := by
    convert chainVal_zero_le_dpList xq sx5 (-14347) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (64 * Sy q 6 ^ 2 + 14 * Sy q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy0 6 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (24 * Sy q 9 ^ 2 + 49 * Sy q 3 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy1 8 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (22 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 43897 := by
    convert chainVal_zero_le_dpList yq sy2 43897 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (174 * Sy q 7 ^ 2) ≤ -457 := by
    convert chainVal_zero_le_dpList yq sy3 (-457) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b22 (yq 4) + b23 (yq 9) + b24 (yq 24) + b25 (yq 34)) - (128 * Sy q 5 ^ 2) ≤ 325 := by
    convert chainVal_zero_le_dpList yq sy5 325 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 64 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_44, Xf_13, Xf_7, Yf_44, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10) + m4 (q 32)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 4) + a23 (xq 9) + a24 (xq 24) + a25 (xq 34)) + (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 4) + b23 (yq 9) + b24 (yq 24) + b25 (yq 34)) + (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a22 (xq 4) + b22 (yq 4)) + (a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a16 (xq 6) + a19 (xq 6) + b16 (yq 6) + b19 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + (m2 (q 9) + a23 (xq 9) + b23 (yq 9)) + (m3 (q 10)) + 0 + (a26 (xq 12) + b26 (yq 12)) + 0 + 0 + (m5 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a24 (xq 24) + b24 (yq 24)) + (a27 (xq 25) + b27 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m4 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m8 (q 33)) + (a17 (xq 34) + a20 (xq 34) + a25 (xq 34) + b17 (yq 34) + b20 (yq 34) + b25 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a28 (xq 38) + b5 (yq 38) + b11 (yq 38) + b28 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a18 (xq 48) + a21 (xq 48) + b18 (yq 48) + b21 (yq 48)) = _; abel
  have hbud : (167 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 233 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 33 * Sx q 6 ^ 2 + 24 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2 + 22 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 192 * Sx q 7 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 64 * Sy q 6 ^ 2 + 14 * Sy q 3 ^ 2 + 24 * Sy q 9 ^ 2 + 49 * Sy q 3 ^ 2 + 22 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 174 * Sy q 7 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 7680 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L7

namespace L8
private def U : Fin 49 → ℤ := f49 (f7 (-23066) (-16922) 1831 19602 0 1 1) (f7 1 0 0 0 267904 0 170240) (f7 162432 1 (-16823) 271232 0 274560 244608) (f7 170240 896 463104 0 3008 1 200960) (f7 (-23066) 327808 (-23066) 1 16208 0 0) (f7 467712 (-23066) (-11703) 11126 314496 (-23066) 472320) (f7 (-23066) 261248 284544 0 (-23066) 518400 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 121992 137920 0 0) (f7 0 108112 67936 56100 67102 107084 0) (f7 0 68532 35610 29338 35610 67331 138958) (f7 124661 56559 29338 23066 29338 56559 123633) (f7 140917 68532 35610 29338 35610 67505 0) (f7 0 110534 68762 56696 67927 107681 0) (f7 0 0 140674 0 140674 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1024 256 0 0) (f7 0 4352 2560 1280 512 256 0) (f7 0 5120 3328 2048 1280 1024 1280) (f7 8704 6400 4608 3328 2560 2304 2560) (f7 10496 8192 6400 5120 4352 4096 0) (f7 0 10496 8704 7424 6656 6400 0) (f7 0 0 11520 0 9472 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 7784 8327 0 0) (f7 0 6012 5106 4437 5106 6988 0) (f7 0 5106 3098 (-13874) 3098 5106 5649) (f7 7784 4437 (-14087) (-21862) 2429 4437 5209) (f7 7115 4130 3098 (-13164) (-5389) 5106 0) (f7 0 4437 3767 4437 5106 7239 0) (f7 0 0 3348 0 3348 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 2836 4979 0 0) (f7 0 2685 1758 1088 1232 3640 0) (f7 0 1758 (-8911) (-920) (-8911) 1758 2301) (f7 4436 1088 (-920) (-1589) (-17435) (-2266) 1882) (f7 3788 1758 (-250) (-920) (-8737) 1758 0) (f7 0 1110 441 1088 1758 3890 0) (f7 0 0 0 0 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 17408 20992 0 0) (f7 0 8704 10240 12800 16384 20992 0) (f7 0 5120 6656 9216 12800 17408 23040) (f7 2048 2560 4096 6656 10240 14848 20480) (f7 512 1024 2560 5120 8704 13312 0) (f7 0 512 2048 4608 8192 12800 0) (f7 0 0 2560 0 8704 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-13536) (-11422) 0 0) (f7 0 (-12256) (-10976) (-10532) (-10142) (-11651) 0) (f7 0 (-11572) (-10522) (-9711) (-12826) (-10371) (-11651)) (f7 (-12271) (-10991) (-11802) (-23066) (-9711) (-10991) (-10371)) (f7 (-26997) (-11572) (-12826) (-9242) (-12826) (-10545) 0) (f7 0 (-19398) (-11802) (-11128) (-10967) (-16545) 0) (f7 0 0 (-10522) 0 (-5402) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3029) 811 0 0) (f7 0 (-446) (-469) (-10386) (-5961) 582 0) (f7 0 0 (-1280) (-29503) 811 (-5544) 1280) (f7 660 (-620) 0 (-38463) (-29309) 582 1862) (f7 1940 431 (-849) (-459) (-19837) 1265 0) (f7 0 1711 431 821 1265 2545 0) (f7 0 0 1711 0 5105 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 10315 7502 0 0) (f7 0 55 (-20723) (-22174) (-19888) (-18) 0) (f7 0 (-16000) (-44031) 2813 0 (-938) 0) (f7 236 7502 (-54022) 0 (-938) (-1875) (-938)) (f7 13128 (-3115) 1875 (-938) (-1875) (-938) 0) (f7 0 5626 (-19058) 0 (-938) 1875 0) (f7 0 0 1875 0 1875 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 45607 42794 0 0) (f7 0 50296 45607 15013 38106 37168 0) (f7 0 19292 (-8738) (-15753) (-8738) 19393 35292) (f7 49358 13560 (-20172) (-27187) 34355 33417 34355) (f7 48420 21691 37168 34355 33417 34355 0) (f7 0 40919 16234 35292 17069 37168 0) (f7 0 0 37168 0 37168 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-11857) (-17417) 0 0) (f7 0 (-8345) 727 2775 1562 (-7317) 0) (f7 0 131 2179 736 2784 1332 (-18455)) (f7 (-14526) 2179 736 (-6242) (-2146) 2799 (-13498)) (f7 (-20414) 131 1950 (-2146) 2784 1158 0) (f7 0 (-10767) (-98) 1599 736 (-7914) 0) (f7 0 0 (-2146) 0 (-20171) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 449 2146 0 0) (f7 0 890 (-736) (-2340) 98 1917 0) (f7 0 (-1158) (-8730) (-15898) (-8730) (-131) (-4558)) (f7 (-751) (-2799) (-15898) 1312 (-15898) (-2179) (-2673)) (f7 716 (-1332) (-8730) (-15898) (-8730) (-131) 0) (f7 0 (-3014) (-1562) (-2775) (-727) 1321 0) (f7 0 0 (-6274) 0 (-6274) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-12702) (-29120) 0 0) (f7 0 (-21072) (-13536) (-12580) (-12702) (-15006) 0) (f7 0 (-14132) (-11828) (-8928) (-10627) (-12931) (-30158)) (f7 (-14132) (-11828) (-18458) (-6615) (-18458) (-10953) (-25713)) (f7 (-32117) (-14132) (-12058) (-9754) (-11223) (-13105) 0) (f7 0 (-23494) (-14362) (-13176) (-13527) (-20641) 0) (f7 0 0 (-31874) 0 (-31874) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 15480 13303 0 0) (f7 0 15207 13527 11411 14362 16436 0) (f7 0 13105 11223 8919 3998 14132 12265) (f7 13257 10953 (-3682) 11232 8919 10953 14132) (f7 15235 12931 3998 (-3682) 3998 14132 0) (f7 0 15006 12702 10815 13536 15840 0) (f7 0 0 15006 0 15006 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-6563) (-9379) 0 0) (f7 0 (-12127) (-9311) (-9379) (-8477) (-12748) 0) (f7 0 (-9311) (-7092) (-18329) (-12697) (-8477) (-11293)) (f7 (-18420) (-8335) (-4276) (-23961) (-18329) (-9838) (-12654)) (f7 (-22772) (-9908) (-12697) (-4276) (-12697) (-8880) 0) (f7 0 (-12724) (-9908) (-9976) (-8880) (-11696) 0) (f7 0 0 (-11840) 0 (-9976) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 12792 11840 0 0) (f7 0 11696 6944 7092 9908 12724 0) (f7 0 8880 (-5658) (-14362) (-5658) 9908 10802) (f7 12654 3345 (-14362) (-23066) (-14362) 7092 11151) (f7 11293 8477 (-5658) 9908 7092 9311 0) (f7 0 11293 8477 9379 6953 12127 0) (f7 0 0 9379 0 9379 0 0)
private def a0 : Fin 7 → ℤ := f7 16766 16766 15781 16766 16766 16766 16766
private def a1 : Fin 7 → ℤ := f7 (-31074) (-16766) (-16766) (-16766) (-16766) (-16766) (-16766)
private def a2 : Fin 7 → ℤ := f7 (-1858) (-1858) (-1858) (-1858) (-2122) (-1858) (-1858)
private def a3 : Fin 7 → ℤ := f7 1858 1858 1323 1858 1595 1858 1858
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 (-2951) 0 (-266) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-15297)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 1798 1300 847 899 401 453 0
private def a7 : Fin 7 → ℤ := f7 1397 899 446 498 0 52 (-401)
private def a8 : Fin 7 → ℤ := f7 564 308 52 (-151) 0 (-289) (-840)
private def a9 : Fin 7 → ℤ := f7 0 (-203) (-1077) (-3506) (-1864) (-2416) (-11970)
private def a10 : Fin 7 → ℤ := f7 (-59) 92 (-493) (-749) (-1005) (-1207) (-1975)
private def a11 : Fin 7 → ℤ := f7 256 (-328) (-584) (-840) (-1096) (-892) (-1148)
private def b6 : Fin 7 → ℤ := f7 281 99 (-84) (-244) (-84) 150 (-11)
private def b7 : Fin 7 → ℤ := f7 292 109 (-51) (-212) (-51) 182 0
private def b8 : Fin 7 → ℤ := f7 (-16262) 0 62 0 62 0 62
private def b9 : Fin 7 → ℤ := f7 (-2234) (-2172) (-2110) (-124) (-62) 0 (-62)
private def b10 : Fin 7 → ℤ := f7 (-124) (-62) (-124) (-62) 0 (-62) (-124)
private def b11 : Fin 7 → ℤ := f7 0 (-62) (-124) (-62) (-1547) 62 0
private def a12 : Fin 7 → ℤ := f7 2561 2343 2297 0 (-10588) (-147) (-193)
private def a13 : Fin 7 → ℤ := f7 5239 3127 4975 4121 2577 2531 2485
private def a14 : Fin 7 → ℤ := f7 42196 41428 39946 39783 39015 39228 39442
private def a15 : Fin 7 → ℤ := f7 (-40859) (-41158) (-41414) (-41670) (-41414) (-40755) (-41011)
private def b12 : Fin 7 → ℤ := f7 42143 37971 43244 37971 43244 39071 44344
private def b13 : Fin 7 → ℤ := f7 (-6314) 0 5273 0 5273 1100 6374
private def b14 : Fin 7 → ℤ := f7 (-25052) (-25308) (-25052) (-24796) (-25235) (-23005) (-24025)
private def b15 : Fin 7 → ℤ := f7 12544 15360 15700 15120 16535 16562 15282
private def a16 : Fin 7 → ℤ := f7 (-9348) (-9348) (-9348) (-9348) (-9348) (-9348) (-22252)
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 (-771) (-514) (-257) 0 257 514 771
private def b17 : Fin 7 → ℤ := f7 (-514) (-257) 0 257 514 771 1027
private def b18 : Fin 7 → ℤ := f7 (-771) (-514) (-257) 0 257 514 (-257)
private def a19 : Fin 7 → ℤ := f7 555 229 (-97) 55 (-271) (-596) (-1364)
private def a20 : Fin 7 → ℤ := f7 1864 0 771 445 119 (-207) (-55)
private def a21 : Fin 7 → ℤ := f7 652 326 0 152 (-174) (-500) (-2804)
private def b19 : Fin 7 → ℤ := f7 (-486) (-160) (-321) (-160) 0 (-160) 0
private def b20 : Fin 7 → ℤ := f7 9284 9279 9605 9444 9605 9765 9605
private def b21 : Fin 7 → ℤ := f7 (-10085) (-9605) (-9765) (-9605) (-9444) (-9605) (-9444)
private def a22 : Fin 7 → ℤ := f7 (-12635) (-12702) (-12809) (-12917) (-12983) (-13091) (-13199)
private def a23 : Fin 7 → ℤ := f7 108 0 (-108) (-174) (-282) (-390) (-456)
private def a24 : Fin 7 → ℤ := f7 696 630 522 415 348 240 133
private def a25 : Fin 7 → ℤ := f7 (-66) (-174) (-282) (-348) (-456) (-564) (-630)
private def b22 : Fin 7 → ℤ := f7 486 365 243 122 0 (-122) (-243)
private def b23 : Fin 7 → ℤ := f7 17465 17344 17222 4492 11078 16858 16736
private def b24 : Fin 7 → ℤ := f7 (-12845) (-12967) (-13089) (-13210) (-13332) (-13453) (-13575)
private def b25 : Fin 7 → ℤ := f7 13210 13089 12967 12813 12724 12602 12481
private def a26 : Fin 7 → ℤ := f7 1073 387 (-150) (-686) (-1372) (-209) (-896)
private def a27 : Fin 7 → ℤ := f7 686 0 (-537) (-1073) (-1759) (-596) (-1283)
private def a28 : Fin 7 → ℤ := f7 1969 843 746 209 (-815) 686 0
private def b26 : Fin 7 → ℤ := f7 (-13505) (-12352) (-12477) (-12967) (-12477) (-11325) (-25027)
private def b27 : Fin 7 → ℤ := f7 (-656) 496 7 (-118) (-349) 1524 0
private def b28 : Fin 7 → ℤ := f7 (-372) 118 (-372) (-496) 656 1146 656
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a22 (xIdx s) + b22 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 9 => m3 s + a23 (xIdx s) + b23 (yIdx s)
  | 10 => m4 s
  | 12 => a26 (xIdx s) + b26 (yIdx s)
  | 15 => m6 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a24 (xIdx s) + b24 (yIdx s)
  | 25 => a27 (xIdx s) + b27 (yIdx s)
  | 26 => m2 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m7 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m5 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m9 s
  | 34 => a17 (xIdx s) + a20 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b20 (yIdx s) + b25 (yIdx s)
  | 37 => m11 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a28 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b28 (yIdx s)
  | 45 => m13 s
  | 48 => a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 34 && s.val != 45 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 64 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 167 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 5663 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 128 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 320 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -10990 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 234 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 35323 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 24 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 64 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 10 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 21 * s ^ 2), (7, a14, 0, fun s => 128 * s ^ 2), (3, a15, 2, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2334 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-4), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -9348 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, (-4), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 192 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a22, (-2), fun _ => 0), (9, a23, 0, fun _ => 0), (24, a24, 0, fun _ => 0), (34, a25, 0, fun s => 128 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -13090 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a26, 0, fun _ => 0), (25, a27, 0, fun _ => 0), (38, a28, 0, fun s => 384 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 24 * s ^ 2), (2, b8, (-2), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 15 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 10 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 21 * s ^ 2), (7, b14, 2, fun s => 128 * s ^ 2), (3, b15, 8, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 39092 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, 2, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 64 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, 2, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 40 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -159 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b22, 0, fun _ => 0), (9, b23, 0, fun _ => 0), (24, b24, 0, fun _ => 0), (34, b25, 0, fun s => 128 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 16859 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b26, 0, fun _ => 0), (25, b27, 0, fun _ => 0), (38, b28, 0, fun s => 384 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -11324 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 4717576 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2555239 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 45) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk13 : i = 13
    · subst hk13; rw [hq13]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7272815 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 64 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 167 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 5663 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -10990 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 234 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 35323 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (24 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList xq sx1 10 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_45, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (21 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ 2334 := by
    convert chainVal_zero_le_dpList xq sx2 2334 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (0) ≤ -9348 := by
    convert chainVal_zero_le_dpList xq sx3 (-9348) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (192 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a22 (xq 4) + a23 (xq 9) + a24 (xq 24) + a25 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ -13090 := by
    convert chainVal_zero_le_dpList xq sx5 (-13090) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_45, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (24 * Sy q 9 ^ 2 + 15 * Sy q 3 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList yq sy1 10 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_45, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (21 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 39092 := by
    convert chainVal_zero_le_dpList yq sy2 39092 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (64 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) - (40 * Sy q 7 ^ 2) ≤ -159 := by
    convert chainVal_zero_le_dpList yq sy4 (-159) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b22 (yq 4) + b23 (yq 9) + b24 (yq 24) + b25 (yq 34)) - (128 * Sy q 5 ^ 2) ≤ 16859 := by
    convert chainVal_zero_le_dpList yq sy5 16859 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_45, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ -11324 := by
    convert chainVal_zero_le_dpList yq sy6 (-11324) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
  have hz_15 : 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) = 32 := by
    rw [Sx_15, Sy_15, hq14, hq29, hq44, Xf_45, Xf_13, Xf_7, Yf_45, Yf_13, Yf_7]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 4) + a23 (xq 9) + a24 (xq 24) + a25 (xq 34)) + (a26 (xq 12) + a27 (xq 25) + a28 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 6) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 4) + b23 (yq 9) + b24 (yq 24) + b25 (yq 34)) + (b26 (yq 12) + b27 (yq 25) + b28 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a22 (xq 4) + b22 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a16 (xq 6) + a19 (xq 6) + b16 (yq 6) + b19 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + (m3 (q 9) + a23 (xq 9) + b23 (yq 9)) + (m4 (q 10)) + 0 + (a26 (xq 12) + b26 (yq 12)) + 0 + 0 + (m6 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a24 (xq 24) + b24 (yq 24)) + (a27 (xq 25) + b27 (yq 25)) + (m2 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m5 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m9 (q 33)) + (a17 (xq 34) + a20 (xq 34) + a25 (xq 34) + b17 (yq 34) + b20 (yq 34) + b25 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a28 (xq 38) + b5 (yq 38) + b11 (yq 38) + b28 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a18 (xq 48) + a21 (xq 48) + b18 (yq 48) + b21 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 167 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 128 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 234 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 24 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2 + 21 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 192 * Sx q 7 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 24 * Sy q 9 ^ 2 + 15 * Sy q 3 ^ 2 + 21 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 64 * Sy q 7 ^ 2 + 40 * Sy q 7 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 6656 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L8

namespace L9
private def U : Fin 49 → ℤ := f49 (f7 (-1932) (-1548) (-1270) (-1078) 0 0 1) (f7 974 0 0 (-965) 16744 1 10640) (f7 1 2207 (-1317) 16952 (-1149) 17160 15288) (f7 10640 (-1042) 28944 (-1401) 1 1 12560) (f7 (-1932) 20488 (-1932) 1961 337 (-690) 0) (f7 29232 (-1932) (-538) 146 19656 (-1932) 29520) (f7 (-1932) 16328 17784 148 (-1932) 32400 (-1101))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 8077 9082 0 0) (f7 0 7230 4694 3961 4673 7165 0) (f7 0 4722 2716 2324 2716 4685 9160) (f7 8222 4007 2324 1932 2324 4014 8128) (f7 9207 4763 2716 2324 2716 4726 0) (f7 0 7390 4774 4042 4754 7234 0) (f7 0 0 9294 8337 9751 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 182 136 0 0) (f7 0 146 10 (-35) 0 45 0) (f7 0 10 (-126) (-171) (-126) 0 (-35)) (f7 192 (-35) (-1285) (-217) (-171) (-35) 10) (f7 79 (-57) (-126) (-171) (-126) 10 0) (f7 0 (-103) (-148) (-103) (-57) 79 0) (f7 0 0 (-212) (-146) (-100) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 280 237 0 0) (f7 0 239 103 57 100 146 0) (f7 0 103 (-592) (-79) (-33) 100 146) (f7 85 (-213) (-79) (-124) (-79) 57 103) (f7 104 35 (-33) (-79) (-33) 103 0) (f7 0 (-10) (-55) (-10) 35 171 0) (f7 0 0 (-10) (-45) 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 1891 2115 0 0) (f7 0 1347 1443 1603 1827 2115 0) (f7 0 1123 1219 1379 1603 1891 2243) (f7 931 963 1059 1219 1443 1731 2083) (f7 835 867 963 1123 1347 1635 0) (f7 0 835 931 1091 1315 1603 0) (f7 0 0 963 1123 1347 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-704) (-388) 0 0) (f7 0 (-158) (-78) (-148) (-148) (-134) 0) (f7 0 (-197) 3 83 80 (-160) (-1075)) (f7 (-237) (-157) (-237) (-157) (-40) (-120) (-755)) (f7 (-1121) (-237) (-317) (-237) (-327) (-200) 0) (f7 0 (-169) (-249) (-169) (-229) (-573) 0) (f7 0 0 (-1209) (-89) 151 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 9 249 0 0) (f7 0 200 (-167) (-412) 317 237 0) (f7 0 80 0 0 77 157 237) (f7 240 0 (-80) (-83) (-3) 77 277) (f7 214 80 0 (-3) 77 157 0) (f7 0 110 228 228 (-177) 238 0) (f7 0 0 468 468 398 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-1348) 0 (-871) 0 0) (f7 0 (-1466) (-3058) (-3623) 0 0 0) (f7 (-422) (-1795) (-3710) 0 0 0 0) (f7 0 (-1311) 0 (-3427) (-2405) (-1052) 0) (f7 0 0 (-1360) (-1585) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-409) 0 0 0) (f7 0 0 0 0 (-871) 0 0) (f7 0 0 (-3058) 0 (-2601) (-1208) 0) (f7 (-422) (-1795) 0 (-4275) (-3253) 0 0) (f7 0 (-1144) 0 0 0 (-886) 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-116) 12 0 0) (f7 0 (-729) (-136) (-52) (-116) (-244) 0) (f7 0 (-165) (-103) 25 0 (-128) 0) (f7 (-122) (-77) (-359) (-615) (-128) (-44) (-29)) (f7 (-1409) (-205) (-89) (-359) (-103) (-168) 0) (f7 0 (-333) (-217) (-89) (-197) (-733) 0) (f7 0 0 (-1497) (-217) (-1954) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 217 8 0 0) (f7 0 296 197 89 217 333 0) (f7 0 168 (-346) (-794) 89 205 (-70)) (f7 29 44 128 (-1242) (-794) 77 122) (f7 0 128 (-346) (-794) 103 165 0) (f7 0 244 116 52 136 264 0) (f7 0 0 (-204) 116 244 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-808) (-1133) 0 0) (f7 0 (-280) (-144) 0 (-124) (-575) 0) (f7 0 (-173) (-29) (-495) 8 (-136) (-1210)) (f7 (-952) (-114) (-495) (-783) (-495) (-144) (-288)) (f7 (-1257) (-213) (-81) (-495) (-207) (-176) 0) (f7 0 (-801) (-225) (-173) (-205) (-320) 0) (f7 0 0 (-1345) (-1068) (-1802) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 317 369 0 0) (f7 0 320 205 65 225 349 0) (f7 0 176 (-434) (-914) (-434) 213 357) (f7 288 144 (-914) (-1394) (-914) 13 258) (f7 280 136 (-8) (-914) (-434) 173 0) (f7 0 268 124 0 144 280 0) (f7 0 0 268 144 288 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-339) (-87) 0 0) (f7 0 (-107) 69 237 89 (-170) 0) (f7 0 69 237 (-538) (-186) 77 (-99)) (f7 (-483) 27 (-538) (-890) 89 121 (-55)) (f7 (-724) 0 176 (-538) (-87) 37 0) (f7 0 (-396) 0 (-24) 37 (-139) 0) (f7 0 0 (-176) (-599) (-1269) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 200 176 0 0) (f7 0 139 (-37) (-365) (-141) 176 0) (f7 0 (-37) 87 (-1535) (-991) 0 176) (f7 55 (-410) (-89) 87 (-1535) (-27) 149) (f7 99 (-77) 87 (-61) (-991) (-69) 0) (f7 0 87 (-241) (-237) (-221) 107 0) (f7 0 0 87 (-61) (-538) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 16 64 144 256 400 576
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-162) (-162) (-162) (-162) (-162) (-162) (-162)
private def a3 : Fin 7 → ℤ := f7 428 428 428 428 428 314 428
private def a4 : Fin 7 → ℤ := f7 (-443) (-266) (-386) (-266) (-359) (-266) (-266)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 442 302 195 154 111 100 16
private def b1 : Fin 7 → ℤ := f7 (-135) (-95) (-91) (-86) (-82) (-104) (-974)
private def b2 : Fin 7 → ℤ := f7 (-35) 5 9 14 (-58) 23 27
private def b3 : Fin 7 → ℤ := f7 (-53) (-49) (-754) (-5) 0 5 9
private def b4 : Fin 7 → ℤ := f7 (-84) (-9) (-5) 0 (-66) 9 14
private def b5 : Fin 7 → ℤ := f7 (-32) (-27) (-23) (-18) (-14) (-9) (-5)
private def b6 : Fin 7 → ℤ := f7 (-23) (-27) (-23) (-9) (-5) 0 5
private def a7 : Fin 7 → ℤ := f7 53 42 (-97) 0 (-16) (-35) (-51)
private def a8 : Fin 7 → ℤ := f7 73 55 36 20 (-4) (-15) (-39)
private def a9 : Fin 7 → ℤ := f7 (-893) (-17) (-36) (-52) (-68) (-98) (-1153)
private def a10 : Fin 7 → ℤ := f7 99 80 61 45 29 12 (-6)
private def a11 : Fin 7 → ℤ := f7 70 52 0 19 (-33) (-16) (-32)
private def a12 : Fin 7 → ℤ := f7 35 19 0 (-16) (-35) (-51) (-67)
private def a13 : Fin 7 → ℤ := f7 16 (-3) (-19) (-38) (-54) (-70) (-88)
private def b7 : Fin 7 → ℤ := f7 11 9 2 0 (-2) (-9) (-11)
private def b8 : Fin 7 → ℤ := f7 15 14 6 5 (-3) (-5) (-6)
private def b9 : Fin 7 → ℤ := f7 (-1) 3 9 5 0 5 1
private def b10 : Fin 7 → ℤ := f7 377 116 377 382 388 383 379
private def b11 : Fin 7 → ℤ := f7 (-392) (-397) (-392) (-1442) (-382) (-386) (-391)
private def b12 : Fin 7 → ℤ := f7 (-10) (-15) (-19) (-15) (-9) (-5) (-9)
private def b13 : Fin 7 → ℤ := f7 (-1) (-6) (-10) (-6) (-1) 5 0
private def a14 : Fin 7 → ℤ := f7 429 (-91) 116 0 (-80) (-160) (-240)
private def a15 : Fin 7 → ℤ := f7 537 17 224 108 (-138) (-52) (-132)
private def a16 : Fin 7 → ℤ := f7 144 0 (-120) (-173) (-221) (-201) (-89)
private def a17 : Fin 7 → ℤ := f7 121 233 221 196 180 196 180
private def b14 : Fin 7 → ℤ := f7 433 222 339 136 (-118) 0 118
private def b15 : Fin 7 → ℤ := f7 572 360 478 275 21 138 256
private def b16 : Fin 7 → ℤ := f7 (-280) (-419) (-499) (-483) (-520) (-263) 47
private def b17 : Fin 7 → ℤ := f7 (-128) 16 32 48 96 176 (-262)
private def a18 : Fin 7 → ℤ := f7 (-488) 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-522)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 (-1041) (-1054) (-1081) (-1094) (-1122) (-1134) (-1162)
private def a22 : Fin 7 → ℤ := f7 1069 1042 1029 1001 989 961 948
private def a23 : Fin 7 → ℤ := f7 (-408) 68 40 28 0 (-13) (-96)
private def b21 : Fin 7 → ℤ := f7 (-5) (-1) 0 4 20 36 40
private def b22 : Fin 7 → ℤ := f7 (-20) (-19) (-15) (-11) 5 21 22
private def b23 : Fin 7 → ℤ := f7 (-37) (-21) (-20) (-16) 0 16 (-502)
private def a24 : Fin 7 → ℤ := f7 4620 3756 3043 2447 1991 1651 1450
private def a25 : Fin 7 → ℤ := f7 (-1265) (-1273) (-1305) (-1314) (-1346) (-1354) (-1386)
private def a26 : Fin 7 → ℤ := f7 (-116) (-125) (-145) (-153) (-185) (-193) (-225)
private def a27 : Fin 7 → ℤ := f7 121 113 81 72 40 32 0
private def a28 : Fin 7 → ℤ := f7 89 81 49 40 8 0 (-32)
private def b24 : Fin 7 → ℤ := f7 588 236 64 (-32) 64 224 564
private def b25 : Fin 7 → ℤ := f7 12 32 (-10) 32 0 20 (-12)
private def b26 : Fin 7 → ℤ := f7 0 (-32) (-12) (-44) (-24) (-643) (-35)
private def b27 : Fin 7 → ℤ := f7 27 47 15 47 15 35 3
private def b28 : Fin 7 → ℤ := f7 (-24) (-56) (-35) (-67) (-47) (-79) (-47)
private def a29 : Fin 7 → ℤ := f7 (-651) 65 20 0 (-45) (-16) (-911)
private def a30 : Fin 7 → ℤ := f7 (-132) (-177) (-285) (-241) (-325) (-246) (-290)
private def a31 : Fin 7 → ℤ := f7 142 97 77 33 0 29 (-16)
private def b29 : Fin 7 → ℤ := f7 (-2102) (-1287) (-1312) (-1306) (-1312) (-1239) (-1227)
private def b30 : Fin 7 → ℤ := f7 (-133) (-78) (-103) (-97) (-85) (-12) (-18)
private def b31 : Fin 7 → ℤ := f7 85 79 65 60 (-20) 145 150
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
  | 14 => a3 (xIdx s) + a11 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 15 => m5 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m6 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m4 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m8 s
  | 34 => a19 (xIdx s) + a22 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b22 (yIdx s) + b28 (yIdx s)
  | 37 => m10 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b31 (yIdx s)
  | 45 => m12 s
  | 48 => a20 (xIdx s) + a23 (xIdx s) + b20 (yIdx s) + b23 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 34 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 14 && s.val == 44)) && (!(i.val == 14 && s.val == 45)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 11 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -33 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 803 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 20 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 4 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun _ => 0), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -39 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 16 * s ^ 2), (7, a16, 0, fun s => 8 * s ^ 2), (3, a17, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -79 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-4), fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a21, (-4), fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun s => 6 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -101 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a24, (-8), fun s => 16 * s ^ 2), (4, a25, 0, fun _ => 0), (9, a26, 0, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -147 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 4 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 3 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun _ => 0), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 1 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 36 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 16 * s ^ 2), (7, b16, 2, fun s => 8 * s ^ 2), (3, b17, 8, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 2, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b21, 2, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 4 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b24, 0, fun s => 16 * s ^ 2), (4, b25, 0, fun _ => 0), (9, b26, 0, fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -1239 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 274491 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 184184 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_14_44 : q 14 ≠ 44) (hne_14_45 : q 14 ≠ 45) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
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
    have hc2 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 14 && (q i).val == 45)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 45) = false := beq_false_of_ne (fun e => hne_14_45 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 458675 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -33 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 803 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m3 (q 10) + m4 (q 32)) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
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
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (4 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (4 * Sx q 3 ^ 2) ≤ -39 := by
    convert chainVal_zero_le_dpList xq sx1 (-39) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (16 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ -79 := by
    convert chainVal_zero_le_dpList xq sx2 (-79) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a21 (xq 6) + a22 (xq 34) + a23 (xq 48)) - (6 * Sx q 7 ^ 2) ≤ -101 := by
    convert chainVal_zero_le_dpList xq sx4 (-101) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) - (16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -147 := by
    convert chainVal_zero_le_dpList xq sx6 (-147) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (4 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy0 3 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ 36 := by
    convert chainVal_zero_le_dpList yq sy1 36 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (16 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) - (4 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b24 (yq 14) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -1239 := by
    convert chainVal_zero_le_dpList yq sy6 (-1239) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_34, Xf_2, Xf_42, Yf_34, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10) + m4 (q 32)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 6) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 14) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a25 (xq 4) + b25 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a21 (xq 6) + b18 (yq 6) + b21 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a26 (xq 9) + b26 (yq 9)) + (m3 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + 0 + (a3 (xq 14) + a11 (xq 14) + a24 (xq 14) + b3 (yq 14) + b11 (yq 14) + b24 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m4 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m8 (q 33)) + (a19 (xq 34) + a22 (xq 34) + a28 (xq 34) + b19 (yq 34) + b22 (yq 34) + b28 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a20 (xq 48) + a23 (xq 48) + b20 (yq 48) + b23 (yq 48)) = _; abel
  have hbud : (11 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 6 ^ 2 + 4 * Sx q 3 ^ 2 + 16 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 6 * Sx q 7 ^ 2 + 16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 4 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2 + 1 * Sy q 3 ^ 2 + 16 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 4 * Sy q 7 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 352 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L9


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
  g 13 = (4, 6) → g 9 = (4, 0) → g 32 ≠ (0, 3) → g 32 ≠ (1, 1) →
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
  g 13 = (4, 6) → g 9 = (4, 0) → g 32 = (1, 1) → g 5 = (0, 4) → g 7 = (3, 0) → g 32 ≠ (0, 3) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 hn_32_3 he_13_34
  by_cases hg_9_28 : g 9 = (4, 0)
  · by_cases hg_32_8 : g 32 = (1, 1)
    · by_cases hg_5_4 : g 5 = (0, 4)
      · by_cases hg_7_21 : g 7 = (3, 0)
        · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_13_34 hg_9_28 hg_32_8 hg_5_4 hg_7_21 hn_32_3
        ·
          by_cases hg_7_36 : g 7 = (5, 1)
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
            have hq_13_34 : q 13 = 34 := Fin.ext (by simp [hq, he_13_34])
            have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
            have hq_32_8 : q 32 = 8 := Fin.ext (by simp [hq, hg_32_8])
            have hq_5_4 : q 5 = 4 := Fin.ext (by simp [hq, hg_5_4])
            have hq_7_36 : q 7 = 36 := Fin.ext (by simp [hq, hg_7_36])
            have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
              have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
              have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
            have hne_7_21 : q 7 ≠ 21 := fun e => hg_7_21 (by
              have hv : 7 * (g 7).1.val + (g 7).2.val = 21 := congrArg Fin.val e
              have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
            exact L0.bound q hq_5_4 hq_7_36 hq_9_28 hq11 hq_13_34 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_8 hq35 hq39 hq41 hq43 hq44 hq47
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
            have hq_13_34 : q 13 = 34 := Fin.ext (by simp [hq, he_13_34])
            have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
            have hq_32_8 : q 32 = 8 := Fin.ext (by simp [hq, hg_32_8])
            have hq_5_4 : q 5 = 4 := Fin.ext (by simp [hq, hg_5_4])
            have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
              have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
              have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
            have hne_7_21 : q 7 ≠ 21 := fun e => hg_7_21 (by
              have hv : 7 * (g 7).1.val + (g 7).2.val = 21 := congrArg Fin.val e
              have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
            have hne_7_36 : q 7 ≠ 36 := fun e => hg_7_36 (by
              have hv : 7 * (g 7).1.val + (g 7).2.val = 36 := congrArg Fin.val e
              have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
            exact L1.bound q hq_5_4 hq_9_28 hq11 hq_13_34 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_8 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 hne_7_36
      ·
        by_cases hg_5_12 : g 5 = (1, 5)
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
          have hq_13_34 : q 13 = 34 := Fin.ext (by simp [hq, he_13_34])
          have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
          have hq_32_8 : q 32 = 8 := Fin.ext (by simp [hq, hg_32_8])
          have hq_5_12 : q 5 = 12 := Fin.ext (by simp [hq, hg_5_12])
          have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
            have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
            have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
          have hne_5_4 : q 5 ≠ 4 := fun e => hg_5_4 (by
            have hv : 7 * (g 5).1.val + (g 5).2.val = 4 := congrArg Fin.val e
            have hlt := (g 5).2.isLt; ext <;> (try simp) <;> omega)
          exact L2.bound q hq_5_12 hq_9_28 hq11 hq_13_34 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_8 hq35 hq39 hq41 hq43 hq44 hq47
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
          have hq_13_34 : q 13 = 34 := Fin.ext (by simp [hq, he_13_34])
          have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, hg_9_28])
          have hq_32_8 : q 32 = 8 := Fin.ext (by simp [hq, hg_32_8])
          have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
            have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
            have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
          have hne_5_4 : q 5 ≠ 4 := fun e => hg_5_4 (by
            have hv : 7 * (g 5).1.val + (g 5).2.val = 4 := congrArg Fin.val e
            have hlt := (g 5).2.isLt; ext <;> (try simp) <;> omega)
          have hne_5_12 : q 5 ≠ 12 := fun e => hg_5_12 (by
            have hv : 7 * (g 5).1.val + (g 5).2.val = 12 := congrArg Fin.val e
            have hlt := (g 5).2.isLt; ext <;> (try simp) <;> omega)
          exact L3.bound q hq_9_28 hq11 hq_13_34 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_8 hq35 hq39 hq41 hq43 hq44 hq47 hne_5_4 hne_5_12
    · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_13_34 hg_9_28 hn_32_3 hg_32_8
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
    have hq_13_34 : q 13 = 34 := Fin.ext (by simp [hq, he_13_34])
    have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
      have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
      have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
    have hne_9_28 : q 9 ≠ 28 := fun e => hg_9_28 (by
      have hv : 7 * (g 9).1.val + (g 9).2.val = 28 := congrArg Fin.val e
      have hlt := (g 9).2.isLt; ext <;> (try simp) <;> omega)
    by_cases heq_14_44 : q 14 = 44
    · by_cases heq_7_28 : q 7 = 28
      · by_cases heq_34_45 : q 34 = 45
        · exact L4.bound q heq_7_28 hq11 hq_13_34 heq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_34_45 hq35 hq39 hq41 hq43 hq44 hq47 hne_9_28 hne_32_3
        ·
          by_cases heq_34_27 : q 34 = 27
          · exact L5.bound q heq_7_28 hq11 hq_13_34 heq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_34_27 hq35 hq39 hq41 hq43 hq44 hq47 hne_9_28 hne_32_3
          · exact L6.bound q heq_7_28 hq11 hq_13_34 heq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_9_28 hne_32_3 heq_34_27 heq_34_45
      · exact L7.bound q hq11 hq_13_34 heq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_7_28 hne_9_28 hne_32_3
    ·
      by_cases heq_14_45 : q 14 = 45
      · exact L8.bound q hq11 hq_13_34 heq_14_45 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_9_28 hne_32_3
      · exact L9.bound q hq11 hq_13_34 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_9_28 heq_14_44 heq_14_45 hne_32_3

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
