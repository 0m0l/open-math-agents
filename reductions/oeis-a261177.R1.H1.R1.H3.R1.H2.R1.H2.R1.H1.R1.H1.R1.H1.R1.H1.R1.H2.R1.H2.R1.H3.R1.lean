import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1: splits 7x7 Delacorte subcase with 6 LP leaves. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-10468) (-8932) 0 (-1828) 0 30976 (-7332)) (f7 0 1 0 0 66976 (-10992) 0) (f7 1 1 (-8292) 67808 (-8228) 68640 61152) (f7 42560 (-6948) 115776 (-7869) (-1363) 1 50240) (f7 (-10468) 81952 (-10468) 0 34848 (-5604) 36576) (f7 116928 (-10468) (-4388) (-1773) 78624 (-10468) 118080) (f7 (-10468) 65312 71136 (-2535) (-10468) 129600 (-7395))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 39207 0 0) (f7 0 31847 21828 18858 21764 0 0) (f7 0 21892 13604 12036 13604 21764 39588) (f7 35758 18852 12036 10468 12036 18916 35716) (f7 39822 21892 13604 12036 13604 21764 39652) (f7 0 32022 21892 19050 21828 31783 0) (f7 0 0 39911 0 40257 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 4702 0 0) (f7 0 4592 4426 4371 4426 0 0) (f7 0 4426 2359 913 4261 4426 4371) (f7 4647 3379 0 4150 4206 4371 4316) (f7 4592 4426 2423 4206 4261 4426 4371) (f7 0 4482 4426 4371 4426 4592 0) (f7 0 0 4371 0 4371 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 386 0 0) (f7 0 386 221 166 221 0 0) (f7 0 221 (-2106) 0 (-1900) 221 166) (f7 442 166 0 (-55) 0 166 110) (f7 386 221 (-2042) 0 55 221 166) (f7 0 276 221 166 221 386 0) (f7 0 0 166 0 26 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-3288) 0 0) (f7 0 (-6360) (-5976) (-5336) (-4440) 0 0) (f7 0 (-7256) (-6872) (-6232) (-5336) (-4184) (-2776)) (f7 (-8024) (-7896) (-7512) (-6872) (-5976) (-4824) (-3416)) (f7 (-8408) (-8280) (-7896) (-7256) (-6360) (-5208) (-3800)) (f7 0 (-8408) (-8024) (-7384) (-6488) (-5336) 0) (f7 0 0 (-7896) 0 (-6360) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 662 0 0) (f7 0 (-1258) (-2218) (-2538) (-2218) 0 0) (f7 0 (-3498) (-4458) (-4778) (-4458) (-3498) (-1898)) (f7 (-3498) (-5098) (-6058) (-6378) (-6058) (-5098) (-3498)) (f7 (-4458) (-6058) (-7018) (-7338) (-7018) (-6058) (-4458)) (f7 0 (-6378) (-7338) (-7658) (-7338) (-6378) 0) (f7 0 0 (-7018) 0 (-7018) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 6044 0 0) (f7 0 10268 8156 6428 5084 0 0) (f7 0 9692 7580 5852 4508 3548 2972) (f7 11996 9500 7388 5660 4316 3356 2780) (f7 12188 9692 7580 5852 4508 3548 2972) (f7 0 10268 8156 6428 5084 4124 0) (f7 0 0 9116 0 6044 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 6712 0 0) (f7 0 8008 6928 6280 5632 0 0) (f7 0 1301 (-5986) 5200 4984 (-64) 4984) (f7 5085 (-67) (-8826) 4552 4336 (-1624) 4768) (f7 5493 5603 4955 4336 4120 0 4984) (f7 0 5387 (-58) (-1496) 4336 5387 0) (f7 0 0 4955 0 4955 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2189 0 0) (f7 0 3485 (-816) 1757 1109 0 0) (f7 0 (-4477) (-10509) (-13221) (-10163) 245 461) (f7 2808 1728 (-13029) (-15741) (-12683) 29 245) (f7 2160 1080 (-10445) (-187) (-10099) (-187) 461) (f7 0 864 216 0 (-187) 864 0) (f7 0 0 432 0 432 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-701) (-576) (-64) (-512) 0 0) (f7 0 (-640) (-128) 448 0 (-512) (-5376)) (f7 (-4138) (-128) 0 (-2176) (-1152) (-192) (-4096)) (f7 (-5610) (-640) (-128) 122 (-128) (-512) 0) (f7 0 (-2994) (-640) (-390) (-576) (-2755) 0) (f7 0 0 (-128) 0 (-64) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 128 0 0) (f7 0 1024 576 390 640 0 0) (f7 0 512 (-1280) (-3072) (-1280) 640 (-384)) (f7 86 192 (-3072) (-4864) (-3072) 128 128) (f7 1024 512 (-1280) (-3072) 64 640 1152) (f7 0 462 512 64 576 701 0) (f7 0 0 (-707) 0 1088 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 640 0 0) (f7 0 (-509) 0 576 64 0 0) (f7 0 (-64) 512 0 64 64 (-512)) (f7 (-64) 512 1088 2816 1088 512 (-3008)) (f7 (-640) (-64) 512 0 576 64 512) (f7 0 (-2034) (-64) 512 0 (-1795) 0) (f7 0 0 (-640) 0 (-4829) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 640 0 0) (f7 0 512 0 (-512) 64 0 0) (f7 0 (-64) (-1664) (-4160) (-1664) 64 640) (f7 64 (-512) (-4160) (-6080) (-4160) (-512) 64) (f7 512 (-64) (-2240) (-4160) (-2240) 64 (-384)) (f7 0 512 (-64) (-576) 0 509 0) (f7 0 0 (-640) 0 (-989) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-64) 0 0) (f7 0 (-1091) 0 (-6) 64 0 0) (f7 0 (-64) 640 (-2112) (-640) 64 (-640)) (f7 (-2026) 0 (-2112) 768 (-2112) (-64) (-1984)) (f7 (-387) 317 768 (-2112) (-704) 64 (-2944)) (f7 0 (-1266) (-64) 640 0 (-1027) 0) (f7 0 0 (-3203) 0 704 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 768 0 0) (f7 0 640 0 (-1347) (-64) 0 0) (f7 0 (-637) (-3581) (-5757) (-768) (-317) 387) (f7 474 (-1341) (-5757) 640 (-64) (-1405) 515) (f7 640 (-64) 640 (-64) (-640) 64 323) (f7 0 640 (-637) 6 0 704 0) (f7 0 0 64 0 0 0 0)
private def a0 : Fin 7 → ℤ := f7 7968 7917 7968 7917 7968 7802 2525
private def a1 : Fin 7 → ℤ := f7 (-8636) (-8774) (-9088) (-8710) (-9088) (-8710) (-8863)
private def a2 : Fin 7 → ℤ := f7 4537 4588 4639 4588 4639 3135 4639
private def a3 : Fin 7 → ℤ := f7 (-3773) (-3846) (-4225) (-3846) (-4225) (-3846) (-4260)
private def a4 : Fin 7 → ℤ := f7 154 0 (-51) 0 (-51) 0 (-74)
private def b0 : Fin 7 → ℤ := f7 (-16081) (-16081) (-16113) (-16113) (-16113) (-16145) (-20017)
private def b1 : Fin 7 → ℤ := f7 0 0 (-292) (-661) (-64) (-64) (-64)
private def b2 : Fin 7 → ℤ := f7 (-32) (-32) (-32) (-4701) (-64) (-96) (-96)
private def b3 : Fin 7 → ℤ := f7 96 96 64 32 32 32 32
private def b4 : Fin 7 → ℤ := f7 64 32 0 (-32) 0 0 (-32)
private def a5 : Fin 7 → ℤ := f7 458 445 384 381 320 317 256
private def a6 : Fin 7 → ℤ := f7 202 189 128 125 64 61 0
private def a7 : Fin 7 → ℤ := f7 (-198) (-237) (-275) (-288) (-275) (-339) (-403)
private def a8 : Fin 7 → ℤ := f7 154 141 77 38 0 (-13) 0
private def a9 : Fin 7 → ℤ := f7 13 (-51) (-115) (-154) (-166) (-154) (-192)
private def b5 : Fin 7 → ℤ := f7 (-108) 306 137 (-32) (-38) 498 329
private def b6 : Fin 7 → ℤ := f7 (-606) (-192) (-361) (-530) (-535) 0 (-169)
private def b7 : Fin 7 → ℤ := f7 (-3978) (-32) 0 (-32) 0 (-32) 0
private def b8 : Fin 7 → ℤ := f7 32 0 32 0 32 0 32
private def b9 : Fin 7 → ℤ := f7 0 (-32) 0 (-32) 0 (-32) 0
private def a10 : Fin 7 → ℤ := f7 826 1654 1662 1430 1598 1366 1534
private def a11 : Fin 7 → ℤ := f7 192 (-3869) 128 (-424) 64 (-1422) 0
private def a12 : Fin 7 → ℤ := f7 5248 5056 4864 4992 4800 4928 5056
private def a13 : Fin 7 → ℤ := f7 (-7171) (-4800) (-4800) (-4864) (-4800) (-4736) (-4672)
private def b10 : Fin 7 → ℤ := f7 (-512) (-1654) 0 (-360) (-346) (-162) 166
private def b11 : Fin 7 → ℤ := f7 4354 5657 6057 5697 5711 5895 6223
private def b12 : Fin 7 → ℤ := f7 (-5902) (-5927) (-6247) (-6183) (-5735) (-5569) (-5121)
private def b13 : Fin 7 → ℤ := f7 (-576) 256 320 512 832 1280 1856
private def a14 : Fin 7 → ℤ := f7 64 192 0 128 0 128 (-64)
private def a15 : Fin 7 → ℤ := f7 0 (-128) 0 (-192) (-64) (-1667) (-64)
private def a16 : Fin 7 → ℤ := f7 0 192 0 128 0 128 (-3466)
private def b14 : Fin 7 → ℤ := f7 (-192) 0 6 (-70) (-64) 128 320
private def b15 : Fin 7 → ℤ := f7 (-512) (-320) (-314) (-390) (-384) (-192) 0
private def b16 : Fin 7 → ℤ := f7 (-128) 64 70 (-6) 0 192 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 (-2755) 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 (-2307) 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 11392 8192 5696 3520 (-842) 704 256
private def a21 : Fin 7 → ℤ := f7 (-320) 0 128 256 384 704 (-4861)
private def a22 : Fin 7 → ℤ := f7 (-1856) (-1536) (-1408) (-1280) (-960) (-832) (-960)
private def a23 : Fin 7 → ℤ := f7 512 832 960 1088 1408 768 (-896)
private def b20 : Fin 7 → ℤ := f7 2618 1210 314 (-128) 0 582 1734
private def b21 : Fin 7 → ℤ := f7 (-7537) (-7722) (-7850) (-7978) (-8164) (-8292) (-8478)
private def b22 : Fin 7 → ℤ := f7 9546 9361 9233 9047 8919 8791 8606
private def b23 : Fin 7 → ℤ := f7 (-2093) (-685) (-813) (-941) (-1126) (-1254) (-1440)
private def a24 : Fin 7 → ℤ := f7 (-3843) 102 0 (-243) 0 (-64) 51
private def a25 : Fin 7 → ℤ := f7 90 333 (-51) (-13) 0 166 0
private def a26 : Fin 7 → ℤ := f7 51 218 (-166) (-51) (-115) 128 (-115)
private def b24 : Fin 7 → ℤ := f7 2893 3264 2922 2912 2829 3200 0
private def b25 : Fin 7 → ℤ := f7 (-2989) (-2912) (-3254) (-3264) (-3053) (-2682) (-2947)
private def b26 : Fin 7 → ℤ := f7 (-147) (-230) (-317) (-2211) (-211) 0 (-10)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a21 (xIdx s) + b21 (yIdx s)
  | 6 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 9 => m2 s + a22 (xIdx s) + b22 (yIdx s)
  | 10 => m3 s
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a15 (xIdx s) + a17 (xIdx s) + b15 (yIdx s) + b17 (yIdx s)
  | 14 => a2 (xIdx s) + a8 (xIdx s) + a20 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b20 (yIdx s)
  | 15 => m5 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a23 (xIdx s) + b23 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m6 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m8 s
  | 37 => m10 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a26 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b26 (yIdx s)
  | 45 => m12 s
  | 48 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 13 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 4568 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -8536 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 80 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -7658 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 2588 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 54 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 4984 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-14), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun s => 12 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 13 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 4 * s ^ 2), (2, a7, (-10), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun s => 3 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 8 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 10 * s ^ 2), (7, a12, 0, fun s => 32 * s ^ 2), (3, a13, 2, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1622 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, 0, fun _ => 0), (13, a15, 0, fun _ => 0), (48, a16, 0, fun s => 48 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 128 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 0, fun _ => 0), (6, a18, 0, fun _ => 0), (48, a19, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a20, (-8), fun s => 64 * s ^ 2), (4, a21, 6, fun _ => 0), (9, a22, 0, fun _ => 0), (24, a23, 0, fun s => 32 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 96 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 218 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -16113 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 34 * s ^ 2), (2, b7, 2, fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 10 * s ^ 2), (7, b12, 2, fun s => 32 * s ^ 2), (3, b13, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, (-4), fun _ => 0), (13, b15, 0, fun _ => 0), (48, b16, 0, fun s => 48 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-8), fun _ => 0), (6, b18, 4, fun _ => 0), (48, b19, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b20, 0, fun s => 64 * s ^ 2), (4, b21, 0, fun _ => 0), (9, b22, 0, fun _ => 0), (24, b23, 0, fun s => 32 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 59 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 96 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1080433 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 768891 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1849324 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 13 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 4568 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -8536 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -7658 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 2588 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 54 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 4984 := by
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
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (12 * Sx q 3 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList xq sx0 13 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (4 * Sx q 9 ^ 2 + 3 * Sx q 3 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList xq sx1 8 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (10 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 1622 := by
    convert chainVal_zero_le_dpList xq sx2 1622 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a14 (xq 6) + a15 (xq 13) + a16 (xq 48)) - (48 * Sx q 7 ^ 2) ≤ 128 := by
    convert chainVal_zero_le_dpList xq sx3 128 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq34, hq41, Xf_5, Xf_2, Xf_45, Xf_42]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 6) + a19 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a20 (xq 14) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq19, hq29, hq34, hq39, hq44, Xf_47, Xf_13, Xf_45, Xf_1, Xf_7]; ring
  have hcx_6 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 218 := by
    convert chainVal_zero_le_dpList xq sx6 218 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (8 * Sy q 3 ^ 2) ≤ -16113 := by
    convert chainVal_zero_le_dpList yq sy0 (-16113) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (34 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (10 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b14 (yq 6) + b15 (yq 13) + b16 (yq 48)) - (48 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq34, hq41, Yf_5, Yf_2, Yf_45, Yf_42]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 6) + b19 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b20 (yq 14) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 59 := by
    convert chainVal_zero_le_dpList yq sy5 59 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq34, hq39, hq44, Yf_47, Yf_13, Yf_45, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 6) + a15 (xq 13) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 6) + a19 (xq 48)) + (a20 (xq 14) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 13) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 6) + b19 (yq 48)) + (b20 (yq 14) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a21 (xq 4) + b21 (yq 4)) + 0 + (a14 (xq 6) + a18 (xq 6) + b14 (yq 6) + b18 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + (m2 (q 9) + a22 (xq 9) + b22 (yq 9)) + (m3 (q 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a15 (xq 13) + a17 (xq 13) + b15 (yq 13) + b17 (yq 13)) + (a2 (xq 14) + a8 (xq 14) + a20 (xq 14) + b2 (yq 14) + b8 (yq 14) + b20 (yq 14)) + (m5 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a23 (xq 24) + b23 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m8 (q 33)) + 0 + 0 + 0 + (m10 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a26 (xq 38) + b4 (yq 38) + b9 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a16 (xq 48) + a19 (xq 48) + b16 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (13 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 54 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 12 * Sx q 3 ^ 2 + 4 * Sx q 9 ^ 2 + 3 * Sx q 3 ^ 2 + 10 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 48 * Sx q 7 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 8 * Sy q 3 ^ 2 + 34 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 10 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 48 * Sy q 7 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 1088 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-7483) (-5947) 0 (-739) 0 30976 (-2738)) (f7 (-513) 1 0 0 66976 0 0) (f7 1 9650 (-5434) 67808 (-4666) 68640 61152) (f7 42560 (-3514) 115776 (-4755) 2014 2 50240) (f7 (-7483) 81952 (-7483) 10025 34848 (-2042) 32512) (f7 116928 (-7483) (-1530) 1246 78624 (-7483) 118080) (f7 (-7483) 65312 71136 478 (-7483) 129600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 35682 0 0) (f7 0 28770 18843 15739 18331 0 0) (f7 0 18843 10619 9051 10619 18395 36268) (f7 32475 15883 9051 7483 9051 15763 32268) (f7 36618 18843 10619 9051 10619 18395 36332) (f7 0 28834 18971 15867 18395 0 0) (f7 0 0 36594 32411 36731 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 107 0 0) (f7 0 76 (-28) (-1100) 84 0 0) (f7 0 38 (-2465) (-5073) 46 69 76) (f7 38 15 (-4584) 15 (-5070) 46 84) (f7 30 8 0 8 15 69 76) (f7 0 0 (-8) 0 23 0 0) (f7 0 0 0 8 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 30 0 0) (f7 0 0 (-8) (-1176) 8 0 0) (f7 0 (-733) (-46) (-5149) (-3026) (-8) 0) (f7 (-38) (-1461) (-5100) (-61) (-5146) (-30) 8) (f7 (-46) (-733) (-76) (-69) (-61) (-8) 0) (f7 0 (-76) (-84) (-76) (-53) 0 0) (f7 0 0 (-76) (-69) (-76) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 5248 0 0) (f7 0 2176 2560 3200 4096 0 0) (f7 0 1280 1664 2304 3200 4352 5760) (f7 512 640 1024 1664 2560 3712 5120) (f7 128 256 640 1280 2176 3328 4736) (f7 0 128 512 1152 2048 0 0) (f7 0 0 640 1280 2176 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 3845 0 0) (f7 0 1925 965 645 965 0 0) (f7 0 (-315) (-1275) (-1595) (-1275) (-315) 1285) (f7 (-315) (-1915) (-2875) (-3195) (-2875) (-1915) (-315)) (f7 (-1275) (-2875) (-3835) (-4155) (-3835) (-2875) (-1275)) (f7 0 (-3195) (-4155) (-4475) (-4155) 0 0) (f7 0 0 (-3835) (-4155) (-3835) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 3456 0 0) (f7 0 7680 5568 3840 2496 0 0) (f7 0 7104 4992 3264 1920 960 384) (f7 9408 6912 4800 3072 1728 768 192) (f7 9600 7104 4992 3264 1920 960 384) (f7 0 7680 5568 3840 2496 0 0) (f7 0 0 6528 4800 3456 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 12800 0 0) (f7 0 10240 9472 9216 9472 0 0) (f7 0 7424 6656 6400 6656 7424 8704) (f7 6400 5120 4352 4096 4352 5120 6400) (f7 4608 3328 2560 2304 2560 3328 4608) (f7 0 2048 1280 1024 1280 0 0) (f7 0 0 512 256 512 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1675 0 0) (f7 0 3770 (-1967) 1257 628 0 0) (f7 0 (-3812) (-11253) 628 (-11116) (-209) 0) (f7 (-35) (-5254) (-14086) 419 (-209) (-6789) (-209)) (f7 1675 628 0 (-209) (-11052) (-209) 0) (f7 0 419 (-209) (-6671) (-209) 0 0) (f7 0 0 0 (-209) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 896 0 0) (f7 0 375 2304 (-6651) (-4714) 0 0) (f7 0 2304 (-11253) (-14078) (-11116) (-209) 0) (f7 (-35) (-5254) 628 (-16911) (-209) (-2043) (-209)) (f7 287 (-3748) (-11189) (-209) 0 (-209) 0) (f7 0 419 (-209) (-419) (-209) 0 0) (f7 0 0 0 (-209) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-4328) 0 0) (f7 0 (-2600) (-448) 64 128 0 0) (f7 0 (-448) 64 0 512 0 (-512)) (f7 (-3712) 64 (-1024) 2048 552 40 0) (f7 (-5263) (-448) 0 512 0 0 (-4977)) (f7 0 0 (-512) 0 0 0 0) (f7 0 0 (-5240) 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 512 0 0) (f7 0 512 0 0 512 0 0) (f7 0 0 (-1024) (-3648) (-1856) 448 (-625)) (f7 0 (-40) (-3648) (-5440) (-3648) (-64) 448) (f7 512 0 (-1856) (-3648) (-1856) 448 (-689)) (f7 0 384 (-128) (-64) 448 0 0) (f7 0 0 (-952) (-128) 960 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-3816) 0 0) (f7 0 (-2344) (-576) 0 (-24) 0 0) (f7 0 (-576) (-512) 576 0 (-128) (-4401)) (f7 (-655) (-79) (-1664) (-2816) 576 0 (-3121)) (f7 (-4751) (-576) (-512) 448 (-512) (-128) (-4465)) (f7 0 (-128) (-704) (-128) (-128) 0 0) (f7 0 0 (-4728) (-3264) (-4864) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1280 0 0) (f7 0 704 128 128 704 0 0) (f7 0 128 (-2112) (-4032) (-2112) 576 1152) (f7 576 0 (-4032) (-5952) 0 79 655) (f7 704 128 0 (-4032) (-2112) 576 1152) (f7 0 600 24 0 576 0 0) (f7 0 0 (-184) 576 1152 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-368) 0 0) (f7 0 777 (-448) (-104) 64 0 0) (f7 0 73 (-1152) (-808) (-1152) 64 (-2993)) (f7 (-951) (-247) 73 (-3968) 0 (-344) (-1048)) (f7 (-1152) (-448) 256 960 704 0 (-3057)) (f7 0 128 (-576) 128 0 0 0) (f7 0 0 (-3320) (-2112) (-3456) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1280 0 0) (f7 0 704 0 (-256) 448 0 0) (f7 0 0 (-704) (-960) (-256) 448 1152) (f7 1048 (-1384) 0 (-7960) (-5784) (-1265) 951) (f7 640 (-600) 0 808 631 (-152) 631) (f7 0 640 (-64) 0 (-73) 0 0) (f7 0 0 368 808 232 0 0)
private def a0 : Fin 7 → ℤ := f7 543 543 543 543 543 543 (-2913)
private def a1 : Fin 7 → ℤ := f7 (-543) (-708) (-671) (-543) (-543) (-543) (-543)
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-3385) 367 367 367 367 367 (-3178)
private def b1 : Fin 7 → ℤ := f7 0 0 (-440) 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 (-6700) 0
private def b3 : Fin 7 → ℤ := f7 (-367) (-367) (-367) (-367) (-367) (-367) (-367)
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 136 0 (-32) (-24) (-160) (-152) (-184)
private def a6 : Fin 7 → ℤ := f7 312 12 17 152 17 24 (-8)
private def a7 : Fin 7 → ℤ := f7 (-6217) (-6281) (-6345) (-6305) (-6345) (-6345) (-6537)
private def a8 : Fin 7 → ℤ := f7 6148 6409 6345 6281 6261 6241 6281
private def a9 : Fin 7 → ℤ := f7 384 192 128 64 0 0 64
private def b5 : Fin 7 → ℤ := f7 23 277 93 277 139 0 184
private def b6 : Fin 7 → ℤ := f7 553 0 (-184) 0 (-139) (-277) (-93)
private def b7 : Fin 7 → ℤ := f7 0 (-120) 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 0 0 (-351) 0 0 0 0
private def a10 : Fin 7 → ℤ := f7 108 (-3525) 64 (-175) 0 (-239) (-44)
private def a11 : Fin 7 → ℤ := f7 152 (-86) 108 (-130) 44 (-194) 0
private def a12 : Fin 7 → ℤ := f7 3577 3352 3160 3288 3096 3224 3425
private def a13 : Fin 7 → ℤ := f7 (-3096) (-3160) (-3160) (-3224) (-3160) (-3001) (-3065)
private def b10 : Fin 7 → ℤ := f7 (-155) (-1544) 200 (-46) 64 111 419
private def b11 : Fin 7 → ℤ := f7 (-574) (-1963) (-219) (-466) (-355) (-5054) 0
private def b12 : Fin 7 → ℤ := f7 (-402) (-338) (-538) (-474) (-26) 50 (-43)
private def b13 : Fin 7 → ℤ := f7 256 576 760 576 1272 1720 1528
private def a14 : Fin 7 → ℤ := f7 (-2565) (-2565) (-2565) (-2565) (-2565) (-2565) (-2565)
private def a15 : Fin 7 → ℤ := f7 2565 2565 2565 2565 2565 2565 2565
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 (-272) 112 0 192 576 960 848
private def b15 : Fin 7 → ℤ := f7 (-1808) (-1424) (-1040) (-1152) (-960) (-576) (-192)
private def b16 : Fin 7 → ℤ := f7 (-192) 192 80 272 656 1040 848
private def a17 : Fin 7 → ℤ := f7 64 16 0 (-64) (-64) (-112) (-128)
private def a18 : Fin 7 → ℤ := f7 192 176 128 112 64 48 0
private def a19 : Fin 7 → ℤ := f7 32 16 (-32) (-48) (-96) (-112) (-160)
private def b17 : Fin 7 → ℤ := f7 3535 3535 3535 3535 3535 0 3535
private def b18 : Fin 7 → ℤ := f7 844 844 844 844 844 844 (-1717)
private def b19 : Fin 7 → ℤ := f7 (-4379) (-4379) (-4379) (-4379) (-4379) (-4379) (-6860)
private def a20 : Fin 7 → ℤ := f7 1365 1237 1084 1212 1340 1468 1596
private def a21 : Fin 7 → ℤ := f7 (-1340) (-1212) (-1365) (-1493) (-1365) (-1237) (-1109)
private def a22 : Fin 7 → ℤ := f7 (-256) (-384) (-256) (-128) 0 (-152) (-280)
private def a23 : Fin 7 → ℤ := f7 (-488) (-104) (-256) (-384) (-256) (-128) 0
private def b20 : Fin 7 → ℤ := f7 (-120) 8 136 64 0 (-64) 64
private def b21 : Fin 7 → ℤ := f7 (-6502) (-3510) (-3582) (-3646) (-3518) (-3390) (-3463)
private def b22 : Fin 7 → ℤ := f7 3254 3190 3118 3054 3182 3310 3237
private def b23 : Fin 7 → ℤ := f7 8 136 8 0 128 256 184
private def a24 : Fin 7 → ℤ := f7 64 152 0 (-88) 0 88 (-2959)
private def a25 : Fin 7 → ℤ := f7 (-2871) (-2959) (-3112) (-3023) (-3112) (-3023) (-2935)
private def a26 : Fin 7 → ℤ := f7 64 (-24) (-408) (-88) (-177) (-88) 0
private def b24 : Fin 7 → ℤ := f7 (-4947) (-4859) (-5026) (-4972) (-4883) (-4795) (-4740)
private def b25 : Fin 7 → ℤ := f7 (-9) 79 (-88) 0 55 143 232
private def b26 : Fin 7 → ℤ := f7 0 55 (-113) (-24) 64 119 207
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a21 (xIdx s) + b21 (yIdx s)
  | 6 => a14 (xIdx s) + a18 (xIdx s) + b14 (yIdx s) + b18 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 9 => m2 s + a22 (xIdx s) + b22 (yIdx s)
  | 10 => m3 s
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a15 (xIdx s) + a17 (xIdx s) + b15 (yIdx s) + b17 (yIdx s)
  | 14 => m5 s + a2 (xIdx s) + a8 (xIdx s) + a20 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b20 (yIdx s)
  | 15 => m6 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a23 (xIdx s) + b23 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m7 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m9 s
  | 37 => m11 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a26 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b26 (yIdx s)
  | 45 => m13 s
  | 48 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 40 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 1 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 37 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 80 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -4475 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 52 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -390 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-14), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 8 * s ^ 2), (2, a7, (-10), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 11 * s ^ 2), (7, a12, 0, fun s => 32 * s ^ 2), (3, a13, 2, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -23 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, (-2), fun _ => 0), (13, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a17, 0, fun _ => 0), (6, a18, (-2), fun _ => 0), (48, a19, 0, fun s => 4 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a20, (-8), fun _ => 0), (4, a21, 4, fun _ => 0), (9, a22, 0, fun _ => 0), (24, a23, 0, fun s => 32 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 96 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -2959 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 46 * s ^ 2), (2, b7, 2, fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 11 * s ^ 2), (7, b12, 2, fun s => 32 * s ^ 2), (3, b13, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 10 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, 0, fun _ => 0), (13, b15, 0, fun _ => 0), (48, b16, 0, fun s => 48 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b17, (-8), fun _ => 0), (6, b18, 8, fun _ => 0), (48, b19, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b20, 0, fun _ => 0), (4, b21, 4, fun _ => 0), (9, b22, 0, fun _ => 0), (24, b23, 0, fun s => 32 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 96 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -4739 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1172278 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 671414 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 40) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
    by_cases hk32 : i = 32
    · subst hk32; rw [hq32]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1843692 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 37 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -4475 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 52 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -390 := by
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
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (8 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (11 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ -23 := by
    convert chainVal_zero_le_dpList xq sx2 (-23) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a14 (xq 6) + a15 (xq 13) + a16 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 13) + a18 (xq 6) + a19 (xq 48)) - (4 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq34, hq41, Xf_5, Xf_2, Xf_40, Xf_42]; ring
  have hcx_5 : (a20 (xq 14) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24)) - (32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq34, hq39, hq44, Xf_47, Xf_13, Xf_40, Xf_1, Xf_7]; ring
  have hcx_6 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -2959 := by
    convert chainVal_zero_le_dpList xq sx6 (-2959) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (46 * Sy q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (11 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList yq sy2 10 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b14 (yq 6) + b15 (yq 13) + b16 (yq 48)) - (48 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq34, hq41, Yf_5, Yf_2, Yf_40, Yf_42]; ring
  have hcy_4 : (b17 (yq 13) + b18 (yq 6) + b19 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b20 (yq 14) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24)) - (32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq34, hq39, hq44, Yf_47, Yf_13, Yf_40, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -4739 := by
    convert chainVal_zero_le_dpList yq sy6 (-4739) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 6) + a15 (xq 13) + a16 (xq 48)) + (a17 (xq 13) + a18 (xq 6) + a19 (xq 48)) + (a20 (xq 14) + a21 (xq 4) + a22 (xq 9) + a23 (xq 24)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 13) + b16 (yq 48)) + (b17 (yq 13) + b18 (yq 6) + b19 (yq 48)) + (b20 (yq 14) + b21 (yq 4) + b22 (yq 9) + b23 (yq 24)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a21 (xq 4) + b21 (yq 4)) + 0 + (a14 (xq 6) + a18 (xq 6) + b14 (yq 6) + b18 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + (m2 (q 9) + a22 (xq 9) + b22 (yq 9)) + (m3 (q 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a15 (xq 13) + a17 (xq 13) + b15 (yq 13) + b17 (yq 13)) + (m5 (q 14) + a2 (xq 14) + a8 (xq 14) + a20 (xq 14) + b2 (yq 14) + b8 (yq 14) + b20 (yq 14)) + (m6 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a23 (xq 24) + b23 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m9 (q 33)) + 0 + 0 + 0 + (m11 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a26 (xq 38) + b4 (yq 38) + b9 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a16 (xq 48) + a19 (xq 48) + b16 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 52 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2 + 11 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 4 * Sx q 7 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 46 * Sy q 9 ^ 2 + 11 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 48 * Sy q 7 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 1088 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-6415) (-3343) (-2190) 15274 (-994) 61952 241) (f7 0 5583 0 0 133952 (-1777) 1) (f7 81216 0 (-2318) 135616 (-2062) 137280 122304) (f7 85120 498 231552 (-566) 6233 7710 100480) (f7 (-6415) 163904 (-6415) 13542 69696 3900 15696) (f7 233856 (-6415) 6204 11425 157248 (-6415) 236160) (f7 (-6415) 130624 142272 10718 (-6415) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 63429 0 0) (f7 0 48837 28898 23094 28677 0 0) (f7 0 29061 12687 9551 12687 28879 65196) (f7 56709 23055 9551 6415 9551 23183 57250) (f7 64837 29061 12687 9551 12687 28879 65196) (f7 0 49236 29263 23985 29041 48817 0) (f7 0 0 64610 0 64816 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1601 0 0) (f7 0 1703 1065 852 962 0 0) (f7 0 1065 426 213 426 809 596) (f7 1916 (-788) 213 0 213 852 636) (f7 2129 1065 426 (-7506) 426 1065 849) (f7 0 1703 1065 852 1065 2127 0) (f7 0 0 1531 0 1423 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-148) 0 0) (f7 0 0 (-1060) (-852) (-786) 0 0) (f7 0 (-639) (-5593) (-8053) (-5541) (-895) (-1108)) (f7 (-720) (-852) (-1490) (-12332) (-1490) (-852) (-1067)) (f7 426 (-639) (-1278) (-1490) (-5285) (-639) (-854)) (f7 0 0 (-639) (-1231) (-639) 423 0) (f7 0 0 (-172) 0 (-326) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 25118 0 0) (f7 0 18974 19742 21022 22814 0 0) (f7 0 17182 17950 19230 21022 23326 26142) (f7 15646 15902 16670 17950 19742 22046 24862) (f7 14878 15134 15902 17182 18974 21278 24094) (f7 0 14878 15646 16926 18718 21022 0) (f7 0 0 15902 0 18974 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 15439 0 0) (f7 0 11599 9679 9039 9679 0 0) (f7 0 7119 5199 4559 5199 7119 10319) (f7 7119 3919 1999 1359 1999 3919 7119) (f7 5199 1999 79 (-561) 79 1999 5199) (f7 0 1359 (-561) (-1201) (-561) 1359 0) (f7 0 0 79 0 79 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 25905 0 0) (f7 0 34353 30129 26673 23985 0 0) (f7 0 33201 28977 25521 22833 20913 19761) (f7 37809 32817 28593 25137 22449 20529 19377) (f7 38193 33201 28977 25521 22833 20913 19761) (f7 0 34353 30129 26673 23985 22065 0) (f7 0 0 32049 0 25905 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 3945 0 0) (f7 0 2487 (-9018) 3068 1753 0 0) (f7 0 (-5403) (-20473) (-26210) (-20268) 0 438) (f7 6664 (-8220) 3158 1315 0 (-12095) 0) (f7 2640 (-5403) (-20473) (-26210) 438 0 438) (f7 0 2719 (-8752) (-12347) 1404 438 0) (f7 0 0 1843 0 1843 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 16292 0 0) (f7 0 20676 17607 260 3756 0 0) (f7 0 19012 (-8126) (-13863) (-7921) 12347 12786) (f7 19012 16820 15505 13662 (-13607) 11909 12347) (f7 17697 15505 14190 13752 (-7921) 12347 12786) (f7 0 15067 13752 0 13752 12786 0) (f7 0 0 14190 0 14190 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-9270) 0 0) (f7 0 (-5046) (-660) 0 (-438) 0 0) (f7 0 (-822) 0 (-2048) 0 (-640) (-11038)) (f7 (-7734) 202 1024 (-4096) 896 (-128) (-8276)) (f7 202 (-822) 0 (-2048) 0 (-640) (-11038)) (f7 0 0 (-1024) 0 (-802) (-5026) 0) (f7 0 0 (-10452) 0 (-10657) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2048 0 0) (f7 0 1664 802 (-113) 1024 0 0) (f7 0 640 (-3146) (-6730) (-3146) 822 (-1895)) (f7 (-128) 128 (-896) 0 (-6730) (-202) (-670)) (f7 1664 640 0 1024 0 822 1846) (f7 0 625 438 0 660 1044 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1054 0 0) (f7 0 (-3254) 364 729 586 0 0) (f7 0 202 256 (-2048) 1536 384 (-8734)) (f7 (-5686) 1354 2506 (-4352) 2506 640 (-6228)) (f7 (-8374) 202 1152 (-2048) 256 384 (-8734)) (f7 0 (-3653) 0 (-162) 222 (-768) 0) (f7 0 0 (-8148) 0 1374 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1152 0 0) (f7 0 768 (-222) 162 0 0 0) (f7 0 (-384) (-4938) (-8778) (-4938) (-202) 950) (f7 512 (-1354) (-8778) (-12618) (-8778) (-1354) (-670)) (f7 768 (-384) (-4938) (-8778) (-4938) (-202) (-1639)) (f7 0 566 (-586) (-729) (-364) 788 0) (f7 0 0 (-1054) 0 (-1259) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-625) 0 0) (f7 0 (-1718) 364 2191 783 0 0) (f7 0 364 0 0 (-1280) 384 (-6174)) (f7 (-3638) 256 4298 4608 3200 768 (-640)) (f7 (-5814) 202 (-1280) 0 (-1280) 384 768) (f7 0 1408 0 (-674) 222 (-1698) 0) (f7 0 0 (-1408) 0 1792 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 734 0 0) (f7 0 350 (-1058) 0 (-1954) 0 0) (f7 0 (-1058) (-8428) (-12780) (-8428) (-2156) 532) (f7 (-34) (-3820) (-12780) (-17132) (-12780) (-3948) 478) (f7 350 (-1058) (-2466) (-12780) (-8428) (-2156) (-1034)) (f7 0 (-49) (-1457) (-4751) (-2319) 369 0) (f7 0 0 (-49) 0 (-653) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-9782) (-39) 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 (-150) 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-8020)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 (-1413) 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 907 823 256 567 0 311 (-256)
private def a5 : Fin 7 → ℤ := f7 129 0 (-567) (-256) (-823) (-512) (-1079)
private def a6 : Fin 7 → ℤ := f7 384 0 (-128) 0 (-128) (-512) (-640)
private def a7 : Fin 7 → ℤ := f7 1152 768 640 256 128 0 128
private def b4 : Fin 7 → ℤ := f7 (-838) 0 (-427) (-522) (-479) (-5) (-100)
private def b5 : Fin 7 → ℤ := f7 494 399 (-28) (-123) (-80) 394 299
private def b6 : Fin 7 → ℤ := f7 0 (-128) 0 (-128) 0 (-256) (-384)
private def b7 : Fin 7 → ℤ := f7 256 0 (-128) 0 (-128) 0 (-128)
private def a8 : Fin 7 → ℤ := f7 25096 25985 25812 25354 25812 25354 25812
private def a9 : Fin 7 → ℤ := f7 (-258) 631 458 0 458 0 458
private def a10 : Fin 7 → ℤ := f7 14011 13806 13422 13806 13422 13470 13854
private def a11 : Fin 7 → ℤ := f7 (-17572) (-13550) (-13422) (-13550) (-13422) (-13038) (-13166)
private def b8 : Fin 7 → ℤ := f7 (-489) (-3069) 535 128 330 679 1354
private def b9 : Fin 7 → ℤ := f7 (-1024) (-1431) 0 (-407) (-205) 144 819
private def b10 : Fin 7 → ℤ := f7 (-819) (-691) (-1024) (-896) 0 (-335) (-1178)
private def b11 : Fin 7 → ℤ := f7 (-1024) 128 512 15 950 310 (-3102)
private def a12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 0 (-20) 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-4423) 0 (-130) (-261) (-130) (-261) (-391)
private def b13 : Fin 7 → ℤ := f7 130 0 (-130) 0 (-130) (-261) (-130)
private def b14 : Fin 7 → ℤ := f7 0 130 0 (-130) 0 (-130) (-261)
private def b15 : Fin 7 → ℤ := f7 (-3810) 391 261 130 261 130 (-5017)
private def a16 : Fin 7 → ℤ := f7 546 364 182 0 182 (-2526) (-384)
private def a17 : Fin 7 → ℤ := f7 182 0 (-182) 0 (-182) (-364) (-6592)
private def a18 : Fin 7 → ℤ := f7 930 546 364 182 0 (-182) 0
private def a19 : Fin 7 → ℤ := f7 (-202) 182 0 182 0 (-182) (-1334)
private def b16 : Fin 7 → ℤ := f7 (-554) (-443) (-332) (-222) (-111) 0 111
private def b17 : Fin 7 → ℤ := f7 (-111) 0 111 222 332 443 (-4684)
private def b18 : Fin 7 → ℤ := f7 (-443) (-332) (-222) (-111) 0 111 222
private def b19 : Fin 7 → ℤ := f7 (-665) (-332) (-222) (-111) 0 111 0
private def a20 : Fin 7 → ℤ := f7 (-453) (-197) (-256) 0 (-256) (-512) (-768)
private def a21 : Fin 7 → ℤ := f7 (-965) (-4524) (-768) (-827) (-571) (-827) (-1083)
private def a22 : Fin 7 → ℤ := f7 (-453) (-197) (-256) 0 (-256) (-512) (-9136)
private def a23 : Fin 7 → ℤ := f7 1083 463 207 315 571 512 768
private def b20 : Fin 7 → ℤ := f7 286 143 0 (-143) (-286) (-428) (-7296)
private def b21 : Fin 7 → ℤ := f7 857 714 571 428 286 143 0
private def b22 : Fin 7 → ℤ := f7 (-143) (-286) (-428) (-571) (-714) (-857) (-999)
private def b23 : Fin 7 → ℤ := f7 714 571 428 172 143 0 (-143)
private def a24 : Fin 7 → ℤ := f7 (-7222) 525 0 (-319) 0 162 481
private def a25 : Fin 7 → ℤ := f7 0 319 (-205) (-525) (-205) (-44) 276
private def a26 : Fin 7 → ℤ := f7 44 (-405) (-1173) (-481) (-319) 0 (-319)
private def b24 : Fin 7 → ℤ := f7 239 802 0 (-82) (-30) 674 (-6194)
private def b25 : Fin 7 → ℤ := f7 367 419 128 (-464) 98 802 0
private def b26 : Fin 7 → ℤ := f7 (-772) (-720) (-836) (-1604) (-1041) (-338) (-930)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 6 => a12 (xIdx s) + a17 (xIdx s) + b12 (yIdx s) + b17 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a21 (xIdx s) + b21 (yIdx s)
  | 10 => m3 s
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a13 (xIdx s) + a16 (xIdx s) + b13 (yIdx s) + b16 (yIdx s)
  | 15 => m5 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m6 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m8 s
  | 34 => a14 (xIdx s) + a18 (xIdx s) + a23 (xIdx s) + b14 (yIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 37 => m10 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b26 (yIdx s)
  | 45 => m12 s
  | 48 => a15 (xIdx s) + a19 (xIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 35 && s.val != 45 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 34 && s.val == 40)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 53 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 433 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 14622 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 160 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -1201 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 96 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 18993 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 109 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 13799 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -674 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-8), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 16 * s ^ 2), (2, a6, (-4), fun _ => 0), (38, a7, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 55 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 18 * s ^ 2), (7, a10, 0, fun s => 64 * s ^ 2), (3, a11, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 26211 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-6), fun _ => 0), (13, a13, 0, fun _ => 0), (34, a14, 0, fun _ => 0), (48, a15, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a16, 0, fun _ => 0), (6, a17, (-6), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun s => 96 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 182 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -256 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 42 * s ^ 2), (2, b6, 2, fun _ => 0), (38, b7, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 18 * s ^ 2), (7, b10, 2, fun s => 64 * s ^ 2), (3, b11, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 7 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, (-4), fun _ => 0), (13, b13, 0, fun _ => 0), (34, b14, 0, fun _ => 0), (48, b15, 0, fun s => 32 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b16, (-8), fun _ => 0), (6, b17, 4, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun s => 27 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 4 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b20, 0, fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2521303 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1069376 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 35) (hq14 : q 14 = 45) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_34_40 : q 34 ≠ 40) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 34 && (q i).val == 40)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 40) = false := beq_false_of_ne (fun e => hne_34_40 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3590679 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 53 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 433 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 14622 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -1201 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 18993 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 109 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 13799 := by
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
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -674 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (16 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ 55 := by
    convert chainVal_zero_le_dpList xq sx1 55 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_45, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (18 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 26211 := by
    convert chainVal_zero_le_dpList xq sx2 26211 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ 182 := by
    convert chainVal_zero_le_dpList xq sx4 182 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ -256 := by
    convert chainVal_zero_le_dpList xq sx5 (-256) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_45, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (42 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy1 3 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_45, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (18 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy2 7 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 13) + b14 (yq 34) + b15 (yq 48)) - (32 * Sy q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy3 3 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b16 (yq 13) + b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (27 * Sy q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy4 4 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_45, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) + (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 13) + b14 (yq 34) + b15 (yq 48)) + (b16 (yq 13) + b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a20 (xq 4) + b20 (yq 4)) + 0 + (a12 (xq 6) + a17 (xq 6) + b12 (yq 6) + b17 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a21 (xq 9) + b21 (yq 9)) + (m3 (q 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a13 (xq 13) + a16 (xq 13) + b13 (yq 13) + b16 (yq 13)) + 0 + (m5 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m8 (q 33)) + (a14 (xq 34) + a18 (xq 34) + a23 (xq 34) + b14 (yq 34) + b18 (yq 34) + b23 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a26 (xq 38) + b3 (yq 38) + b7 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a15 (xq 48) + a19 (xq 48) + b15 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (53 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 109 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 18 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 42 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 18 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 32 * Sy q 7 ^ 2 + 27 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 2688 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-11907) (-8835) (-7165) (-1927) 0 61952 1) (f7 6728 1 1 0 133952 0 0) (f7 90240 21667 (-8079) 135616 (-6531) 137280 122304) (f7 85120 (-5635) 231552 1 0 0 100480) (f7 (-11907) 163904 (-11907) 20925 69696 (-1142) 1) (f7 233856 (-11907) (-131) 1 157248 (-11907) 236160) (f7 (-11907) 130624 142272 5373 (-11907) 259200 (-6302))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 68566 0 0) (f7 0 54117 34000 28291 33987 0 0) (f7 0 34341 18179 15043 18179 34265 70512) (f7 61836 28401 15043 11907 15043 28705 62637) (f7 69964 34478 18179 15043 18179 34401 71018) (f7 0 54531 34929 29686 34742 54518 0) (f7 0 0 0 62104 71225 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 184 0 0) (f7 0 (-47) (-520) (-677) (-520) 0 0) (f7 0 (-520) (-992) (-1150) (-5969) (-603) (-446)) (f7 110 (-677) (-10237) (-13989) (-1150) (-677) (-288)) (f7 158 (-520) (-6130) (-1150) (-992) (-520) (-1426)) (f7 0 (-158) (-520) (-677) (-520) 704 0) (f7 0 0 0 0 (-158) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1717 0 0) (f7 0 1486 1013 (-534) 1013 0 0) (f7 0 1013 541 383 541 929 1087) (f7 1643 856 383 226 383 856 1244) (f7 1801 1013 541 383 541 1013 1402) (f7 0 1375 1013 856 1013 2236 0) (f7 0 0 0 1533 1375 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 18679 0 0) (f7 0 12535 13303 14583 16375 0 0) (f7 0 10743 11511 12791 14583 16887 19703) (f7 9207 9463 10231 11511 13303 15607 18423) (f7 8439 8695 9463 10743 12535 14839 17655) (f7 0 8439 9207 10487 12279 14583 0) (f7 0 0 0 10743 12535 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 9738 0 0) (f7 0 5898 3978 3338 3978 0 0) (f7 0 1418 (-502) (-1142) (-502) 1418 4618) (f7 1418 (-1782) (-3702) (-4342) (-3702) (-1782) 1418) (f7 (-502) (-3702) (-5622) (-6262) (-5622) (-3702) (-502)) (f7 0 (-4342) (-6262) (-6902) (-6262) (-4342) 0) (f7 0 0 0 (-6262) (-5622) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 19817 0 0) (f7 0 28265 24041 20585 17897 0 0) (f7 0 27113 22889 19433 16745 14825 13673) (f7 31721 26729 22505 19049 16361 14441 13289) (f7 32105 27113 22889 19433 16745 14825 13673) (f7 0 28265 24041 20585 17897 15977 0) (f7 0 0 0 22505 19817 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 3345 0 0) (f7 0 1201 4838 (-13038) (-9115) 0 0) (f7 0 5971 3345 (-27886) (-635) (-1133) (-635)) (f7 5971 (-10003) (-26066) 360 (-27090) (-12689) (-1133)) (f7 4478 (-6750) 498 (-27380) (-635) (-1133) (-635)) (f7 0 1493 0 (-498) 0 360 0) (f7 0 0 0 0 498 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 3980 0 0) (f7 0 8099 (-7469) (-12403) (-8480) 0 0) (f7 0 (-8289) (-19743) (-27251) (-20767) (-498) 0) (f7 1904 (-10722) (-24980) 138 (-498) (-11603) (-498)) (f7 5113 (-7920) (-19238) (-26745) (-20262) (-8420) 0) (f7 0 2128 635 (-13092) (-8529) 0 0) (f7 0 0 0 635 1133 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1037 0 0) (f7 0 (-384) 0 1024 13 0 0) (f7 0 (-341) 269 1783 759 (-265) (-10592)) (f7 (-7100) 546 (-1779) (-3827) (-1779) 110 (-7901)) (f7 546 (-478) 269 (-1779) 281 (-402) (-11098)) (f7 0 (-4979) (-755) 269 (-743) (-786) 0) (f7 0 0 0 (-7368) 281 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1779 0 0) (f7 0 786 743 (-269) 755 0 0) (f7 0 402 (-3597) (-7181) (-269) 478 (-2170)) (f7 914 (-110) (-7181) (-759) 265 (-546) (-1014)) (f7 1289 265 (-759) (-7181) (-3597) 341 (-2675)) (f7 0 1011 (-13) (-1024) 0 384 0) (f7 0 0 0 (-13) 1024 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 340 0 0) (f7 0 (-1421) (-269) 0 (-256) 0 0) (f7 0 (-610) 542 0 619 (-533) (-9581)) (f7 (-747) 405 (-3072) 0 1518 (-414) (-7146)) (f7 (-9033) (-747) (-768) (-3072) 141 (-670) (-10087)) (f7 0 128 (-1024) 128 (-1011) (-1822) 0) (f7 0 0 0 (-6612) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2176 0 0) (f7 0 1822 1011 (-128) 1024 0 0) (f7 0 670 (-4096) (-7936) (-4096) 747 1899) (f7 1566 (-366) (-7936) (-11776) (-7936) (-670) 747) (f7 1685 533 (-4096) (-7936) (-4096) 610 (-1127)) (f7 0 1408 256 (-1651) 269 1421 0) (f7 0 0 0 812 (-1334) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1152 0 0) (f7 0 (-866) 1395 1152 1408 0 0) (f7 0 1395 0 0 (-640) 1408 0) (f7 618 1042 0 0 (-3456) 738 (-670)) (f7 789 2197 3328 4736 2402 994 (-5863)) (f7 0 (-1280) 467 1875 994 (-1267) 0) (f7 0 0 0 467 2402 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 941 0 0) (f7 0 414 (-1920) (-3712) (-1920) 0 0) (f7 0 (-994) (-8576) (-12928) (-3328) (-2197) (-789)) (f7 670 (-3822) (-12928) (-17280) (-12928) (-1042) (-618)) (f7 0 (-2411) (-8576) (-12928) (-8576) (-1395) (-1511)) (f7 0 0 (-1408) (-5107) (-2675) 13 0) (f7 0 0 0 256 13 0 0)
private def a0 : Fin 7 → ℤ := f7 (-8951) 165 110 55 0 (-55) (-110)
private def a1 : Fin 7 → ℤ := f7 2097 2042 1988 1933 1878 1823 1768
private def a2 : Fin 7 → ℤ := f7 219 165 110 55 (-27) (-55) (-110)
private def a3 : Fin 7 → ℤ := f7 55 0 (-55) (-110) (-165) (-219) (-274)
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-7884)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 183 0 0 0 (-84) (-84) (-84)
private def a5 : Fin 7 → ℤ := f7 183 0 0 0 (-84) (-84) (-84)
private def a6 : Fin 7 → ℤ := f7 (-37) (-110) (-183) (-110) (-73) (-377) (-596)
private def a7 : Fin 7 → ℤ := f7 670 366 146 73 0 37 110
private def b4 : Fin 7 → ℤ := f7 57 720 365 149 10 (-129) (-345)
private def b5 : Fin 7 → ℤ := f7 402 1065 710 494 355 217 0
private def b6 : Fin 7 → ℤ := f7 (-317) (-445) (-573) (-445) (-573) (-749) (-877)
private def b7 : Fin 7 → ℤ := f7 512 128 0 79 (-49) 79 (-49)
private def a8 : Fin 7 → ℤ := f7 657 201 456 0 (-49) (-506) (-250)
private def a9 : Fin 7 → ℤ := f7 201 (-256) 0 (-907) (-506) (-962) (-706)
private def a10 : Fin 7 → ℤ := f7 438 506 (-2532) 0 (-384) (-85) (-585)
private def a11 : Fin 7 → ℤ := f7 (-43) 341 384 256 384 (-478) 1036
private def b8 : Fin 7 → ℤ := f7 (-3259) (-2945) (-1363) 0 (-339) (-563) 800
private def b9 : Fin 7 → ℤ := f7 (-237) (-577) (-800) 563 224 0 1363
private def b10 : Fin 7 → ℤ := f7 1132 778 511 1802 1709 791 2733
private def b11 : Fin 7 → ℤ := f7 (-2654) (-1758) (-1374) (-1425) (-1297) (-1681) (-5094)
private def a12 : Fin 7 → ℤ := f7 1011 758 506 253 0 (-253) (-637)
private def a13 : Fin 7 → ℤ := f7 758 506 253 0 (-253) (-637) (-890)
private def a14 : Fin 7 → ℤ := f7 890 506 (-3) 0 (-253) (-506) (-758)
private def a15 : Fin 7 → ℤ := f7 (-4319) 1395 1011 890 637 384 0
private def b12 : Fin 7 → ℤ := f7 655 655 655 655 655 655 655
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 (-9830) 0 0 0 (-1960) 0
private def a17 : Fin 7 → ℤ := f7 (-6013) (-6013) (-6013) (-6013) (-6013) (-6013) (-9310)
private def a18 : Fin 7 → ℤ := f7 6013 6013 6013 6013 6013 6013 6013
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 (-76) (-274) 210 (-5504) 0 198 682
private def b17 : Fin 7 → ℤ := f7 (-484) 0 (-198) (-396) (-12) 76 (-5116)
private def b18 : Fin 7 → ℤ := f7 (-868) (-670) (-5150) (-1276) (-396) (-780) (-792)
private def b19 : Fin 7 → ℤ := f7 (-76) 308 110 (-88) 296 384 (-2304)
private def a20 : Fin 7 → ℤ := f7 256 256 0 0 (-256) (-499) (-755)
private def a21 : Fin 7 → ℤ := f7 768 512 512 512 512 256 0
private def a22 : Fin 7 → ℤ := f7 (-6689) (-6689) (-6945) (-6945) (-7201) (-7445) (-7701)
private def a23 : Fin 7 → ℤ := f7 7189 6933 6689 6433 6433 6177 6177
private def b20 : Fin 7 → ℤ := f7 (-6318) (-6629) (-6940) (-6787) (-7043) (-6945) (-7713)
private def b21 : Fin 7 → ℤ := f7 1084 774 6 (-762) (-1018) (-921) (-1177)
private def b22 : Fin 7 → ℤ := f7 627 316 60 158 (-98) 0 (-768)
private def b23 : Fin 7 → ℤ := f7 256 (-512) (-823) (-1079) (-981) (-5175) (-1139)
private def a24 : Fin 7 → ℤ := f7 97 863 95 214 0 119 552
private def a25 : Fin 7 → ℤ := f7 530 649 (-119) 0 (-259) 552 338
private def a26 : Fin 7 → ℤ := f7 (-552) (-766) (-1201) (-1414) (-649) (-863) (-743)
private def b24 : Fin 7 → ℤ := f7 (-7016) (-6855) (-7297) (-7394) (-7299) (-7159) (-7065)
private def b25 : Fin 7 → ℤ := f7 948 1042 600 503 665 738 899
private def b26 : Fin 7 → ℤ := f7 6495 6398 3840 6117 6190 6351 6254
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 6 => a12 (xIdx s) + a17 (xIdx s) + b12 (yIdx s) + b17 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a21 (xIdx s) + b21 (yIdx s)
  | 10 => m3 s
  | 12 => a24 (xIdx s) + b24 (yIdx s)
  | 13 => m4 s + a13 (xIdx s) + a16 (xIdx s) + b13 (yIdx s) + b16 (yIdx s)
  | 15 => m5 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m6 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m8 s
  | 34 => a14 (xIdx s) + a18 (xIdx s) + a23 (xIdx s) + b14 (yIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 37 => m10 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b26 (yIdx s)
  | 45 => m12 s
  | 48 => a15 (xIdx s) + a19 (xIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 34 && s.val == 40)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 39 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 945 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 8183 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 160 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -6902 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 96 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 12905 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 124 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -469 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-8), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun s => 13 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1717 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 18 * s ^ 2), (2, a6, (-4), fun _ => 0), (38, a7, 0, fun s => 18 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -147 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 3 * s ^ 2), (7, a10, 0, fun s => 64 * s ^ 2), (3, a11, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -242 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-6), fun _ => 0), (13, a13, 0, fun _ => 0), (34, a14, 0, fun _ => 0), (48, a15, 0, fun s => 96 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 385 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a16, 0, fun _ => 0), (6, a17, (-6), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-4), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 56 * s ^ 2), (2, b6, 0, fun _ => 0), (38, b7, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 3 * s ^ 2), (7, b10, 2, fun s => 64 * s ^ 2), (3, b11, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 22 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, (-4), fun _ => 0), (13, b13, 0, fun _ => 0), (34, b14, 0, fun _ => 0), (48, b15, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 655 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b16, (-8), fun _ => 0), (6, b17, 4, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun s => 96 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 198 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b20, (-2), fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -6939 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2417059 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1236049 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_34_40 : q 34 ≠ 40) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 34 && (q i).val == 40)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 40) = false := beq_false_of_ne (fun e => hne_34_40 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3653108 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 39 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 945 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 8183 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -6902 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 12905 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 124 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -469 := by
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
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (13 * Sx q 3 ^ 2) ≤ 1717 := by
    convert chainVal_zero_le_dpList xq sx0 1717 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (18 * Sx q 9 ^ 2 + 18 * Sx q 3 ^ 2) ≤ -147 := by
    convert chainVal_zero_le_dpList xq sx1 (-147) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (3 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ -242 := by
    convert chainVal_zero_le_dpList xq sx2 (-242) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ 385 := by
    convert chainVal_zero_le_dpList xq sx3 385 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (56 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy1 3 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (3 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 22 := by
    convert chainVal_zero_le_dpList yq sy2 22 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 13) + b14 (yq 34) + b15 (yq 48)) - (0) ≤ 655 := by
    convert chainVal_zero_le_dpList yq sy3 655 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b16 (yq 13) + b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (96 * Sy q 7 ^ 2) ≤ 198 := by
    convert chainVal_zero_le_dpList yq sy4 198 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ -6939 := by
    convert chainVal_zero_le_dpList yq sy5 (-6939) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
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
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 40 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) + (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 13) + b14 (yq 34) + b15 (yq 48)) + (b16 (yq 13) + b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a20 (xq 4) + b20 (yq 4)) + 0 + (a12 (xq 6) + a17 (xq 6) + b12 (yq 6) + b17 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a21 (xq 9) + b21 (yq 9)) + (m3 (q 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (m4 (q 13) + a13 (xq 13) + a16 (xq 13) + b13 (yq 13) + b16 (yq 13)) + 0 + (m5 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m8 (q 33)) + (a14 (xq 34) + a18 (xq 34) + a23 (xq 34) + b14 (yq 34) + b18 (yq 34) + b23 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a26 (xq 38) + b3 (yq 38) + b7 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a15 (xq 48) + a19 (xq 48) + b15 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (39 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 124 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 13 * Sx q 3 ^ 2 + 18 * Sx q 9 ^ 2 + 18 * Sx q 3 ^ 2 + 3 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 56 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 3 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 96 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 3200 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-5187) (-3651) 0 (-992) (-2621) 30976 (-1842)) (f7 4083 1 0 0 66976 0 0) (f7 0 49 (-3058) 67808 (-2882) 68640 61152) (f7 42560 (-2271) 115776 (-2621) 1377 1 50240) (f7 (-5187) 81952 (-5187) 13296 34848 (-13) 6063) (f7 116928 (-5187) 643 1 78624 (-5187) 118080) (f7 (-5187) 65312 71136 3680 (-5187) 129600 (-2067))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 33597 0 0) (f7 0 26272 16249 13373 16221 0 0) (f7 0 16384 8323 6755 8323 16384 34268) (f7 30013 13490 6755 5187 6755 13536 30340) (f7 34107 16447 8323 6755 8323 16447 34449) (f7 0 26581 16611 14055 16583 26471 0) (f7 0 0 34339 30254 35360 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 119 0 0) (f7 0 275 16 (-895) (-139) 0 0) (f7 0 16 (-242) (-4829) (-242) (-312) (-225)) (f7 361 (-1097) (-328) (-6863) (-4909) (-225) (-139)) (f7 275 16 (-242) (-328) (-242) 16 (-53)) (f7 0 86 0 (-70) (-463) 275 0) (f7 0 0 86 172 86 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 361 0 0) (f7 0 517 54 (-653) 102 0 0) (f7 0 258 0 (-86) 0 (-106) 16) (f7 586 (-856) (-86) (-172) (-86) 16 102) (f7 500 242 0 (-86) 0 258 172) (f7 0 328 242 172 258 517 0) (f7 0 0 328 414 (-1171) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 20471 0 0) (f7 0 17399 17783 18423 19319 0 0) (f7 0 16503 16887 17527 18423 19575 20983) (f7 15735 15863 16247 16887 17783 18935 20343) (f7 15351 15479 15863 16503 17399 18551 19959) (f7 0 15351 15735 16375 17271 18423 0) (f7 0 0 15863 16503 17399 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 5657 0 0) (f7 0 3737 2777 2457 2777 0 0) (f7 0 1497 537 217 537 1497 3097) (f7 1497 (-103) (-1063) (-1383) (-1063) (-103) 1497) (f7 537 (-1063) (-2023) (-2343) (-2023) (-1063) 537) (f7 0 (-1383) (-2343) (-2663) (-2343) (-1383) 0) (f7 0 0 (-2023) (-2343) (-2023) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 3456 0 0) (f7 0 7680 5568 3840 2496 0 0) (f7 0 7104 4992 3264 1920 960 384) (f7 9408 6912 4800 3072 1728 768 192) (f7 9600 7104 4992 3264 1920 960 384) (f7 0 7680 5568 3840 2496 1536 0) (f7 0 0 6528 4800 3456 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 12800 0 0) (f7 0 10240 9472 9216 9472 0 0) (f7 0 7424 6656 6400 6656 7424 8704) (f7 6400 5120 4352 4096 4352 5120 6400) (f7 4608 3328 2560 2304 2560 3328 4608) (f7 0 2048 1280 1024 1280 2048 0) (f7 0 0 512 256 512 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 12111 0 0) (f7 0 10027 5463 11715 6115 0 0) (f7 0 5720 (-806) (-3521) (-181) 6587 10129) (f7 10596 11619 (-3422) 10525 10327 10129 9930) (f7 10867 5838 (-625) 10231 0 10327 10129) (f7 0 9849 5232 3504 10231 10826 0) (f7 0 0 10429 10231 10429 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1784 0 0) (f7 0 97 (-4467) (-5875) (-3815) 0 0) (f7 0 (-4210) 991 (-13451) 198 (-4450) 198) (f7 2680 (-5442) (-13294) (-198) (-12670) (-5729) 0) (f7 937 (-4092) (-10555) (-397) (-9930) (-397) 198) (f7 0 (-81) 301 (-198) (-397) 102 0) (f7 0 0 499 301 102 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-4619) 0 0) (f7 0 (-2478) (-231) 53 (-203) 0 0) (f7 0 (-366) (-81) 512 146 (-366) (-5290)) (f7 86 (-64) (-1105) 1024 (-1105) (-110) (-3954)) (f7 (-5129) (-429) (-81) (-1105) (-53) (-429) (-5471)) (f7 0 (-2787) (-593) (-81) (-565) (-2677) 0) (f7 0 0 (-5361) (-3868) (-53) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1105 0 0) (f7 0 941 565 81 593 0 0) (f7 0 429 0 (-512) 0 429 426) (f7 622 110 (-512) 0 (-512) 64 (-86)) (f7 (-493) 366 (-1589) (-512) 0 366 426) (f7 0 715 203 (-53) 231 743 0) (f7 0 0 0 0 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 529 0 0) (f7 0 (-1630) 234 448 262 0 0) (f7 0 98 0 0 674 98 (-4185)) (f7 (-2650) 611 1187 2752 0 226 (-350)) (f7 479 35 0 1024 476 35 (-4366)) (f7 0 448 (-128) (-292) (-100) (-541) 0) (f7 0 0 (-704) (-128) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1152 0 0) (f7 0 989 548 0 576 0 0) (f7 0 413 (-1990) (-1728) (-1152) 413 (-31)) (f7 798 0 (-3910) (-5830) (-3910) (-163) 413) (f7 926 350 (-1990) (-1728) (-1990) 350 926) (f7 0 762 186 0 214 790 0) (f7 0 0 (-81) 495 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 226 0 0) (f7 0 199 903 839 930 0 0) (f7 0 903 1607 2951 1634 930 (-2237)) (f7 323 839 1543 3655 2112 639 (-65)) (f7 0 704 1885 1949 (-99) 704 639) (f7 0 (-502) 541 1245 568 0 0) (f7 0 0 (-163) 541 1408 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 163 0 0) (f7 0 0 (-704) (-1245) (-1181) 0 0) (f7 0 (-704) (-4514) (-6690) (-2247) (-1344) 0) (f7 65 (-2194) (-6690) (-2247) (-6690) (-839) (-323)) (f7 (-226) (-930) (-4514) (-2951) (-4514) (-903) (-689)) (f7 0 (-226) (-1543) (-2247) (-1543) (-199) 0) (f7 0 0 (-226) (-135) (-1599) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-5033) (-361) (-361) (-361) (-361) (-702) (-361)
private def a1 : Fin 7 → ℤ := f7 361 361 324 361 0 361 361
private def a2 : Fin 7 → ℤ := f7 0 0 (-6686) 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 (-204) 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 249 168 101 115 35 48 (-19)
private def a6 : Fin 7 → ℤ := f7 80 0 (-67) (-54) (-134) (-120) (-187)
private def a7 : Fin 7 → ℤ := f7 105 41 (-29) 6 (-29) (-172) (-3880)
private def a8 : Fin 7 → ℤ := f7 370 94 162 (-4758) 34 0 29
private def a9 : Fin 7 → ℤ := f7 341 198 134 70 6 (-29) 0
private def b5 : Fin 7 → ℤ := f7 1309 1340 1170 1200 1231 1262 1292
private def b6 : Fin 7 → ℤ := f7 1422 1627 1457 1488 1518 1549 1579
private def b7 : Fin 7 → ℤ := f7 (-2831) (-2767) (-2749) (-2685) (-2749) (-2813) (-6657)
private def b8 : Fin 7 → ℤ := f7 (-192) (-128) (-4312) (-46) 18 (-46) (-110)
private def b9 : Fin 7 → ℤ := f7 (-18) (-82) (-146) (-82) (-64) 0 64
private def a10 : Fin 7 → ℤ := f7 131 (-94) 181 (-275) 0 (-225) 50
private def a11 : Fin 7 → ℤ := f7 (-50) (-275) 0 (-513) (-181) (-406) (-131)
private def a12 : Fin 7 → ℤ := f7 529 309 (-498) 128 (-64) 0 448
private def a13 : Fin 7 → ℤ := f7 64 128 64 0 64 228 (-732)
private def b10 : Fin 7 → ℤ := f7 1378 866 1534 1177 910 0 1775
private def b11 : Fin 7 → ℤ := f7 (-1758) (-2270) (-1602) (-1959) (-2227) (-2029) (-1362)
private def b12 : Fin 7 → ℤ := f7 625 312 0 64 512 423 868
private def b13 : Fin 7 → ℤ := f7 (-384) 64 136 (-93) 256 64 (-1411)
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 (-28) 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 226 181 136 0 (-45) (-1731) (-4028)
private def a19 : Fin 7 → ℤ := f7 (-2635) 181 45 0 (-45) (-181) (-2204)
private def a20 : Fin 7 → ℤ := f7 362 226 90 45 (-90) (-136) (-181)
private def a21 : Fin 7 → ℤ := f7 452 407 271 226 181 45 (-181)
private def b14 : Fin 7 → ℤ := f7 7772 7772 5721 7772 7772 7772 7772
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-2290)
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-128) (-256) (-128) 0 (-128) 0 128
private def a23 : Fin 7 → ℤ := f7 (-3776) 0 (-128) 0 (-181) (-362) (-490)
private def a24 : Fin 7 → ℤ := f7 (-512) (-1002) (-693) (-384) (-256) (-437) (-618)
private def a25 : Fin 7 → ℤ := f7 0 128 0 128 (-53) (-234) (-362)
private def a26 : Fin 7 → ℤ := f7 490 309 128 0 128 0 128
private def b18 : Fin 7 → ℤ := f7 9145 7595 8981 3015 9074 8946 8911
private def b19 : Fin 7 → ℤ := f7 163 35 0 128 0 (-35) (-3239)
private def b20 : Fin 7 → ℤ := f7 (-9202) (-9330) (-9365) (-9493) (-9529) (-9657) (-14152)
private def b21 : Fin 7 → ℤ := f7 35 0 (-128) 0 (-128) (-163) (-291)
private def b22 : Fin 7 → ℤ := f7 455 327 291 163 128 0 128
private def a27 : Fin 7 → ℤ := f7 847 903 641 698 641 796 740
private def a28 : Fin 7 → ℤ := f7 107 163 (-98) (-42) (-98) 56 0
private def a29 : Fin 7 → ℤ := f7 369 312 (-202) 107 (-179) 205 262
private def b23 : Fin 7 → ℤ := f7 (-3310) (-3262) (-3268) (-3396) (-3524) (-3354) (-6557)
private def b24 : Fin 7 → ℤ := f7 44 92 (-36) (-42) (-170) 0 (-128)
private def b25 : Fin 7 → ℤ := f7 3524 3396 3268 3262 3310 3304 3176
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a7 (xIdx s) + b0 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a23 (xIdx s) + b19 (yIdx s)
  | 6 => a14 (xIdx s) + a19 (xIdx s) + b15 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a5 (xIdx s) + b1 (yIdx s) + b5 (yIdx s)
  | 9 => m2 s + a24 (xIdx s) + b20 (yIdx s)
  | 10 => m3 s
  | 12 => a27 (xIdx s) + b23 (yIdx s)
  | 13 => m4 s + a15 (xIdx s) + a18 (xIdx s) + b14 (yIdx s)
  | 14 => m5 s + a2 (xIdx s) + a8 (xIdx s) + a22 (xIdx s) + b2 (yIdx s) + b8 (yIdx s) + b18 (yIdx s)
  | 15 => m6 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a25 (xIdx s) + b21 (yIdx s)
  | 25 => a28 (xIdx s) + b24 (yIdx s)
  | 26 => m1 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m7 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m9 s
  | 34 => a16 (xIdx s) + a20 (xIdx s) + a26 (xIdx s) + b16 (yIdx s) + b22 (yIdx s)
  | 37 => m11 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a29 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b25 (yIdx s)
  | 45 => m13 s
  | 48 => a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 12 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 14 && s.val == 45)) && (!(i.val == 34 && s.val == 40)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 21 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 122 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 15223 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 80 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -2663 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 48 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 49 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 10261 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 448 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-14), fun _ => 0), (8, a1, 0, fun _ => 0), (14, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 3 * s ^ 2), (2, a7, (-10), fun _ => 0), (14, a8, 0, fun _ => 0), (38, a9, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 30 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 14 * s ^ 2), (7, a12, 0, fun s => 32 * s ^ 2), (3, a13, 2, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 8 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, (-6), fun _ => 0), (13, a15, 0, fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a18, 0, fun _ => 0), (6, a19, (-6), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 11 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 141 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a22, (-8), fun _ => 0), (4, a23, 0, fun _ => 0), (9, a24, 0, fun _ => 0), (24, a25, 0, fun _ => 0), (34, a26, 0, fun s => 32 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a27, 0, fun _ => 0), (25, a28, 0, fun _ => 0), (38, a29, 0, fun s => 96 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1067 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (14, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 26 * s ^ 2), (2, b7, 2, fun _ => 0), (14, b8, 0, fun _ => 0), (38, b9, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 2 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 11 * s ^ 2), (7, b12, 2, fun s => 32 * s ^ 2), (3, b13, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 5 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b14, (-8), fun _ => 0), (6, b15, 4, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 7772 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b18, 0, fun _ => 0), (4, b19, 0, fun _ => 0), (9, b20, 0, fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 32 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 96 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1171475 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 627330 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 12) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_14_45 : q 14 ≠ 45) (hne_34_40 : q 34 ≠ 40) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 14 && (q i).val == 45)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 45) = false := beq_false_of_ne (fun e => hne_14_45 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 40)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 40) = false := beq_false_of_ne (fun e => hne_34_40 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1798805 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 21 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 122 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 15223 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -2663 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 49 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 10261 := by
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
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 448 := by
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
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) - (3 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 30 := by
    convert chainVal_zero_le_dpList xq sx1 30 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_12, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (14 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList xq sx2 8 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a14 (xq 6) + a15 (xq 13) + a16 (xq 34) + a17 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a18 (xq 13) + a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (11 * Sx q 7 ^ 2) ≤ 141 := by
    convert chainVal_zero_le_dpList xq sx4 141 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a22 (xq 14) + a23 (xq 4) + a24 (xq 9) + a25 (xq 24) + a26 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a27 (xq 12) + a28 (xq 25) + a29 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 1067 := by
    convert chainVal_zero_le_dpList xq sx6 1067 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) - (26 * Sy q 9 ^ 2 + 16 * Sy q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy1 2 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_12, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (11 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy2 5 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_4 : (b14 (yq 13) + b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (0) ≤ 7772 := by
    convert chainVal_zero_le_dpList yq sy4 7772 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b18 (yq 14) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_12, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_12, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 14) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 14) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 6) + a15 (xq 13) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 13) + a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 14) + a23 (xq 4) + a24 (xq 9) + a25 (xq 24) + a26 (xq 34)) + (a27 (xq 12) + a28 (xq 25) + a29 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 14) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 14) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 13) + b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 14) + b19 (yq 4) + b20 (yq 9) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a7 (xq 2) + b0 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a23 (xq 4) + b19 (yq 4)) + 0 + (a14 (xq 6) + a19 (xq 6) + b15 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a5 (xq 8) + b1 (yq 8) + b5 (yq 8)) + (m2 (q 9) + a24 (xq 9) + b20 (yq 9)) + (m3 (q 10)) + 0 + (a27 (xq 12) + b23 (yq 12)) + (m4 (q 13) + a15 (xq 13) + a18 (xq 13) + b14 (yq 13)) + (m5 (q 14) + a2 (xq 14) + a8 (xq 14) + a22 (xq 14) + b2 (yq 14) + b8 (yq 14) + b18 (yq 14)) + (m6 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a25 (xq 24) + b21 (yq 24)) + (a28 (xq 25) + b24 (yq 25)) + (m1 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m9 (q 33)) + (a16 (xq 34) + a20 (xq 34) + a26 (xq 34) + b16 (yq 34) + b22 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a29 (xq 38) + b4 (yq 38) + b9 (yq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a17 (xq 48) + a21 (xq 48) + b17 (yq 48)) = _; abel
  have hbud : (21 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 49 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 3 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2 + 14 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 11 * Sx q 7 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 26 * Sy q 9 ^ 2 + 16 * Sy q 3 ^ 2 + 11 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 1088 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_4, hcy_5, hcy_6]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-4427) (-3659) 1427 0 (-3108) 1 0) (f7 0 1 0 0 33488 (-3248) 1) (f7 1 (-86) (-3416) 33904 (-3051) 34320 30576) (f7 21280 (-2860) 57888 (-2183) (-1147) (-1152) 25120) (f7 (-4427) 40976 (-4427) 1631 17424 (-1709) (-1166)) (f7 58464 (-4427) (-1435) 222 39312 (-4427) 59040) (f7 (-4427) 32656 35568 (-29) (-4427) 64800 (-2772))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 18548 0 0) (f7 0 14948 9896 8484 9867 15005 0) (f7 0 10000 5995 5211 5995 9954 19268) (f7 16968 8523 5211 4427 5211 8582 17214) (f7 19000 10052 5995 5211 5995 10006 19320) (f7 0 15086 10150 8846 10110 15144 0) (f7 0 0 19292 17232 19368 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 424 0 0) (f7 0 480 240 (-431) 184 160 0) (f7 0 240 (-1409) (-80) 0 80 0) (f7 475 160 (-80) (-160) (-80) 0 (-80)) (f7 395 155 0 (-80) 0 80 (-160)) (f7 0 235 155 75 155 235 0) (f7 0 0 75 (-5) (-85) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 509 0 0) (f7 0 509 269 189 269 189 0) (f7 0 269 (-1263) (-51) 29 109 29) (f7 589 189 (-51) (-131) (-2263) 29 (-51)) (f7 584 5 29 (-51) 29 109 29) (f7 0 264 184 104 184 264 0) (f7 0 0 104 24 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 3334 0 0) (f7 0 1798 1990 2310 2758 3334 0) (f7 0 1350 1542 1862 2310 2886 3590) (f7 966 1030 1222 1542 1990 2566 3270) (f7 774 838 1030 1350 1798 2374 3078) (f7 0 774 966 1286 1734 2310 0) (f7 0 0 1030 1350 1798 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1010 0 0) (f7 0 50 (-430) (-590) (-430) 50 0) (f7 0 (-1070) (-1550) (-1710) (-1550) (-1070) (-270)) (f7 (-1070) (-1870) (-2350) (-2510) (-2350) (-1870) (-1070)) (f7 (-1550) (-2350) (-2830) (-2990) (-2830) (-2350) (-1550)) (f7 0 (-2510) (-2990) (-3150) (-2990) (-2510) 0) (f7 0 0 (-2830) (-2990) (-2830) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1728 0 0) (f7 0 3840 2784 1920 1248 768 0) (f7 0 3552 2496 1632 960 480 192) (f7 4704 3456 2400 1536 864 384 96) (f7 4800 3552 2496 1632 960 480 192) (f7 0 3840 2784 1920 1248 768 0) (f7 0 0 3264 2400 1728 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 6400 0 0) (f7 0 5120 4736 4608 4736 5120 0) (f7 0 3712 3328 3200 3328 3712 4352) (f7 3200 2560 2176 2048 2176 2560 3200) (f7 2304 1664 1280 1152 1280 1664 2304) (f7 0 1024 640 512 640 1024 0) (f7 0 0 256 128 256 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2919 0 0) (f7 0 2526 33 (-722) 2384 2277 0) (f7 0 3454 2919 2384 2063 1956 2063) (f7 3454 2919 (-4509) (-5892) 1956 (-893) 1956) (f7 3133 2598 (-3038) (-4421) 2063 1956 2063) (f7 0 2491 2170 2063 0 2277 0) (f7 0 0 2277 2170 2277 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2733 0 0) (f7 0 1917 3054 (-908) 2198 2091 0) (f7 0 3054 2519 2198 (-3200) (-248) 1877) (f7 3268 (-886) 2198 (-6078) 1770 1663 1770) (f7 2419 (-161) 2091 (-4607) (-3148) (-248) 1877) (f7 0 2068 1984 1877 0 1877 0) (f7 0 0 2091 1984 2091 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-227) 0 0) (f7 0 (-256) 0 116 29 (-63) 0) (f7 0 (-104) 13 (-499) 13 (-57) 147) (f7 (-156) 100 (-243) (-1011) (-499) 19 (-2134)) (f7 (-2623) (-156) 13 (-499) 13 (-109) 147) (f7 0 (-412) (-253) 3 (-213) (-202) 0) (f7 0 0 (-509) (-2151) (-2991) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 509 0 0) (f7 0 202 213 (-3) 243 412 0) (f7 0 109 (-925) (-1821) (-925) 156 (-758)) (f7 109 (-19) (-1821) 499 (-1821) (-100) 156) (f7 (-490) 57 (-925) (-1821) (-925) 104 360) (f7 0 63 (-40) (-116) 0 256 0) (f7 0 0 227 (-402) (-858) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-1897) 0 0) (f7 0 (-333) (-45) 7 (-13) (-301) 0) (f7 0 (-149) (-224) (-103) 185 (-103) (-2617)) (f7 (-1677) 87 64 (-1376) (-800) (-91) (-379)) (f7 87 (-201) 0 288 (-224) (-155) (-91)) (f7 0 (-489) (-288) 0 (-259) (-443) 0) (f7 0 0 (-576) (-1941) (-2717) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 576 0 0) (f7 0 443 259 0 288 489 0) (f7 0 155 0 (-288) (-1072) 201 (-393)) (f7 379 91 0 0 (-2032) (-87) (-83)) (f7 391 103 (-185) 103 224 149 437) (f7 0 301 13 (-7) 45 333 0) (f7 0 0 (-417) (-101) 333 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 81 0 0) (f7 0 (-183) 491 707 433 (-241) 0) (f7 0 491 843 1059 785 433 (-1527)) (f7 (-63) 289 1269 917 565 231 (-121)) (f7 (-1259) 352 503 (-863) (-159) 295 (-1579)) (f7 0 0 151 503 295 (-57) 0) (f7 0 0 (-1551) 151 (-1627) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 201 0 0) (f7 0 57 (-295) (-503) (-151) 0 0) (f7 0 (-611) (-213) (-565) (-2222) (-565) 0) (f7 121 (-231) (-3310) (-4398) (-3310) (-1065) 63) (f7 (-81) (-433) (-2222) (-3310) (-2222) (-565) (-571)) (f7 0 (-81) (-433) (-707) (-491) (-139) 0) (f7 0 0 (-81) (-355) (-139) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-2846) (-480) (-384) (-224) 0 288 640
private def a1 : Fin 7 → ℤ := f7 (-7210) (-4876) (-4951) (-4876) (-4876) (-4876) (-4876)
private def a2 : Fin 7 → ℤ := f7 (-35) 0 0 0 (-30) 0 0
private def a3 : Fin 7 → ℤ := f7 4760 4760 868 4760 4760 4760 4760
private def a4 : Fin 7 → ℤ := f7 117 117 0 117 87 117 117
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 1058 765 35 370 54 232 258
private def b1 : Fin 7 → ℤ := f7 32 27 21 16 11 0 0
private def b2 : Fin 7 → ℤ := f7 (-199) (-205) (-210) (-215) (-388) (-226) (-231)
private def b3 : Fin 7 → ℤ := f7 21 16 11 5 0 (-5) (-11)
private def b4 : Fin 7 → ℤ := f7 16 11 5 0 (-5) (-11) (-16)
private def b5 : Fin 7 → ℤ := f7 5 0 (-5) (-11) (-16) (-21) (-27)
private def a6 : Fin 7 → ℤ := f7 133 139 59 0 (-80) (-75) (-155)
private def a7 : Fin 7 → ℤ := f7 91 96 16 (-43) (-123) (-117) (-197)
private def a8 : Fin 7 → ℤ := f7 149 117 75 43 0 (-96) (-288)
private def a9 : Fin 7 → ℤ := f7 (-546) 250 218 175 79 37 (-585)
private def a10 : Fin 7 → ℤ := f7 2 0 (-17) (-34) (-35) (-3) (-5)
private def a11 : Fin 7 → ℤ := f7 0 (-96) (-245) (-181) (-224) (-256) (-299)
private def b6 : Fin 7 → ℤ := f7 (-844) (-834) (-883) (-872) (-922) (-870) (-919)
private def b7 : Fin 7 → ℤ := f7 (-511) 0 (-49) (-39) (-88) (-36) (-85)
private def b8 : Fin 7 → ℤ := f7 (-113) 41 25 16 36 9 29
private def b9 : Fin 7 → ℤ := f7 (-15) 5 (-21) (-22) (-11) (-27) 0
private def b10 : Fin 7 → ℤ := f7 (-107) (-80) 0 (-27) (-7) (-31) (-58)
private def b11 : Fin 7 → ℤ := f7 27 0 (-16) 11 (-5) 21 (-5)
private def a12 : Fin 7 → ℤ := f7 1820 1681 1746 1629 1694 1577 1642
private def a13 : Fin 7 → ℤ := f7 429 290 355 238 303 0 251
private def a14 : Fin 7 → ℤ := f7 124 0 (-96) (-52) (-148) (-104) (-144)
private def a15 : Fin 7 → ℤ := f7 (-1968) (-1808) (-1828) (-1903) (-1828) (-2061) (-2285)
private def b12 : Fin 7 → ℤ := f7 (-12) (-508) 76 (-77) 0 49 210
private def b13 : Fin 7 → ℤ := f7 (-152) (-225) (-64) (-217) (-140) (-91) 70
private def b14 : Fin 7 → ℤ := f7 508 540 432 464 688 720 612
private def b15 : Fin 7 → ℤ := f7 (-828) (-412) (-328) (-232) (-72) 88 312
private def a16 : Fin 7 → ℤ := f7 (-1768) (-1768) (-1768) (-1768) (-1768) (-1768) (-1768)
private def a17 : Fin 7 → ℤ := f7 1768 1768 1694 1768 1768 1292 1768
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-734)
private def b16 : Fin 7 → ℤ := f7 (-2125) (-1044) (-1044) (-1044) (-1044) (-1044) (-1044)
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 253 200 127 73 0 (-96) (-149)
private def a21 : Fin 7 → ℤ := f7 307 233 85 107 33 (-20) (-116)
private def a22 : Fin 7 → ℤ := f7 169 73 0 (-53) (-127) (-180) (-253)
private def a23 : Fin 7 → ℤ := f7 104 200 104 73 0 (-53) (-533)
private def b20 : Fin 7 → ℤ := f7 (-181) (-131) (-80) (-2099) (-135) (-84) 0
private def b21 : Fin 7 → ℤ := f7 (-77) 7 (-37) (-81) 3 53 9
private def b22 : Fin 7 → ℤ := f7 1 (-9) (-53) (-3) 81 37 (-47)
private def b23 : Fin 7 → ℤ := f7 (-420) 0 (-44) (-88) (-4) 47 (-37)
private def a24 : Fin 7 → ℤ := f7 673 685 621 633 645 581 593
private def a25 : Fin 7 → ℤ := f7 0 12 (-52) (-40) (-104) (-168) (-593)
private def a26 : Fin 7 → ℤ := f7 92 104 40 52 64 0 (-425)
private def a27 : Fin 7 → ℤ := f7 (-873) (-861) (-925) (-913) (-977) (-1041) (-1489)
private def a28 : Fin 7 → ℤ := f7 488 424 360 296 308 244 256
private def b24 : Fin 7 → ℤ := f7 (-2301) (-3336) (-2347) (-2383) (-2405) (-3421) (-2464)
private def b25 : Fin 7 → ℤ := f7 133 111 0 52 29 7 (-1826)
private def b26 : Fin 7 → ℤ := f7 163 140 104 68 45 23 0
private def b27 : Fin 7 → ℤ := f7 81 59 (-52) 0 (-23) (-45) (-363)
private def b28 : Fin 7 → ℤ := f7 2304 2281 2245 2223 2200 2177 2044
private def a29 : Fin 7 → ℤ := f7 (-1757) 178 1 (-45) (-84) 10 0
private def a30 : Fin 7 → ℤ := f7 217 178 1 (-45) (-55) 39 0
private def a31 : Fin 7 → ℤ := f7 45 (-147) (-339) (-217) (-325) (-133) (-179)
private def b29 : Fin 7 → ℤ := f7 (-1435) 210 57 26 57 151 0
private def b30 : Fin 7 → ℤ := f7 (-79) (-26) (-57) (-210) (-177) (-83) (-115)
private def b31 : Fin 7 → ℤ := f7 26 57 (-294) (-127) (-73) 0 (-153)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a25 (xIdx s) + b25 (yIdx s)
  | 5 => a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + a21 (xIdx s) + b16 (yIdx s) + b21 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 9 => m2 s + a26 (xIdx s) + b26 (yIdx s)
  | 10 => m3 s
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 13 => m4 s + a17 (xIdx s) + a20 (xIdx s) + b17 (yIdx s) + b20 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a10 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b10 (yIdx s) + b24 (yIdx s)
  | 15 => m6 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a7 (xIdx s) + b4 (yIdx s) + b7 (yIdx s)
  | 31 => m7 s + a13 (xIdx s) + b13 (yIdx s)
  | 33 => m9 s
  | 34 => a18 (xIdx s) + a22 (xIdx s) + a28 (xIdx s) + b18 (yIdx s) + b22 (yIdx s) + b28 (yIdx s)
  | 37 => m11 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a31 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b31 (yIdx s)
  | 45 => m13 s
  | 48 => a19 (xIdx s) + a23 (xIdx s) + b19 (yIdx s) + b23 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 5 && s.val == 4)) && (!(i.val == 5 && s.val == 12))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 20 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 104 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 16 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 710 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -3150 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 24 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 32 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 26 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3979 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 8 * s ^ 2), (2, a1, (-16), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -511 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 4 * s ^ 2), (2, a8, (-6), fun _ => 0), (5, a9, 0, fun _ => 0), (14, a10, 0, fun _ => 0), (38, a11, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -74 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 5 * s ^ 2), (7, a14, 0, fun s => 16 * s ^ 2), (3, a15, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 9 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-6), fun _ => 0), (13, a17, 0, fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a20, 0, fun _ => 0), (6, a21, (-6), fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun s => 24 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a24, (-8), fun _ => 0), (4, a25, 0, fun _ => 0), (9, a26, 0, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 8 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (38, b5, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 25 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 4 * s ^ 2), (2, b8, (-2), fun _ => 0), (5, b9, 0, fun _ => 0), (14, b10, 0, fun _ => 0), (38, b11, 0, fun s => 6 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -869 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 5 * s ^ 2), (7, b14, 2, fun s => 16 * s ^ 2), (3, b15, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 58 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, (-4), fun _ => 0), (13, b17, 0, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1044 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b20, (-8), fun _ => 0), (6, b21, 4, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 21 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b24, 0, fun _ => 0), (4, b25, 0, fun _ => 0), (9, b26, 0, fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 526090 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 390114 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_5_4 : q 5 ≠ 4) (hne_5_12 : q 5 ≠ 12) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 916204 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 20 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 104 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 710 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -3150 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 3979 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 38)) - (8 * Sx q 6 ^ 2) ≤ -511 := by
    convert chainVal_zero_le_dpList xq sx0 (-511) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 14) + a11 (xq 38)) - (4 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ -74 := by
    convert chainVal_zero_le_dpList xq sx1 (-74) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 9 := by
    convert chainVal_zero_le_dpList xq sx2 9 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 6) + a17 (xq 13) + a18 (xq 34) + a19 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a20 (xq 13) + a21 (xq 6) + a22 (xq 34) + a23 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 38)) - (8 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2) ≤ 25 := by
    convert chainVal_zero_le_dpList yq sy0 25 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 14) + b11 (yq 38)) - (4 * Sy q 9 ^ 2 + 6 * Sy q 3 ^ 2) ≤ -869 := by
    convert chainVal_zero_le_dpList yq sy1 (-869) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 58 := by
    convert chainVal_zero_le_dpList yq sy2 58 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 6) + b17 (yq 13) + b18 (yq 34) + b19 (yq 48)) - (0) ≤ -1044 := by
    convert chainVal_zero_le_dpList yq sy3 (-1044) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b20 (yq 13) + b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) - (21 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy4 1 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b24 (yq 14) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 14) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 6) + a17 (xq 13) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 13) + a21 (xq 6) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 14) + a25 (xq 4) + a26 (xq 9) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 14) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 6) + b17 (yq 13) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 13) + b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 14) + b25 (yq 4) + b26 (yq 9) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a25 (xq 4) + b25 (yq 4)) + (a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a16 (xq 6) + a21 (xq 6) + b16 (yq 6) + b21 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + (m2 (q 9) + a26 (xq 9) + b26 (yq 9)) + (m3 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + (m4 (q 13) + a17 (xq 13) + a20 (xq 13) + b17 (yq 13) + b20 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a10 (xq 14) + a24 (xq 14) + b3 (yq 14) + b10 (yq 14) + b24 (yq 14)) + (m6 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a7 (xq 26) + b4 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a13 (xq 31) + b13 (yq 31)) + 0 + (m9 (q 33)) + (a18 (xq 34) + a22 (xq 34) + a28 (xq 34) + b18 (yq 34) + b22 (yq 34) + b28 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a31 (xq 38) + b5 (yq 38) + b11 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a19 (xq 48) + a23 (xq 48) + b19 (yq 48) + b23 (yq 48)) = _; abel
  have hbud : (20 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 6 ^ 2 + 4 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 24 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2 + 4 * Sy q 9 ^ 2 + 6 * Sy q 3 ^ 2 + 5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 21 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 512 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L5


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
  g 32 = (0, 3) → g 5 = (0, 4) → g 14 ≠ (6, 2) →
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
  g 32 = (0, 3) → g 5 = (0, 4) → g 14 = (6, 2) → g 7 ≠ (3, 0) →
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
  g 32 = (0, 3) → g 5 = (0, 4) → g 14 = (6, 2) → g 7 = (3, 0) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3
  by_cases hg_5_4 : g 5 = (0, 4)
  · by_cases hg_14_44 : g 14 = (6, 2)
    · by_cases hg_7_21 : g 7 = (3, 0)
      · exact h3 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 hg_5_4 hg_14_44 hg_7_21
      · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 hg_5_4 hg_14_44 hg_7_21
    · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 hg_5_4 hg_14_44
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
      have hq_32_3 : q 32 = 3 := Fin.ext (by simp [hq, he_32_3])
      have hq_5_12 : q 5 = 12 := Fin.ext (by simp [hq, hg_5_12])
      have hne_5_4 : q 5 ≠ 4 := fun e => hg_5_4 (by
        have hv : 7 * (g 5).1.val + (g 5).2.val = 4 := congrArg Fin.val e
        have hlt := (g 5).2.isLt; ext <;> (try simp) <;> omega)
      by_cases heq_34_45 : q 34 = 45
      · exact L0.bound q hq_5_12 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 heq_34_45 hq35 hq39 hq41 hq43 hq44 hq47
      ·
        by_cases heq_34_40 : q 34 = 40
        · exact L1.bound q hq_5_12 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 heq_34_40 hq35 hq39 hq41 hq43 hq44 hq47
        · by_cases heq_14_45 : q 14 = 45
          · exact L2.bound q hq_5_12 hq11 heq_14_45 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 heq_34_40 heq_34_45
          ·
            by_cases heq_14_44 : q 14 = 44
            · exact L3.bound q hq_5_12 hq11 heq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 heq_34_40 heq_34_45
            · exact L4.bound q hq_5_12 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 heq_14_44 heq_14_45 heq_34_40 heq_34_45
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
      have hq_32_3 : q 32 = 3 := Fin.ext (by simp [hq, he_32_3])
      have hne_5_4 : q 5 ≠ 4 := fun e => hg_5_4 (by
        have hv : 7 * (g 5).1.val + (g 5).2.val = 4 := congrArg Fin.val e
        have hlt := (g 5).2.isLt; ext <;> (try simp) <;> omega)
      have hne_5_12 : q 5 ≠ 12 := fun e => hg_5_12 (by
        have hv : 7 * (g 5).1.val + (g 5).2.val = 12 := congrArg Fin.val e
        have hlt := (g 5).2.isLt; ext <;> (try simp) <;> omega)
      exact L5.bound q hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 hne_5_4 hne_5_12

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
