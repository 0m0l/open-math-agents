import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1: splits 7x7 Delacorte subcase with 1 LP leaves. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
private def U : Fin 49 → ℤ := f49 (f7 (-3167) (-2783) 0 (-1801) 0 9680 0) (f7 (-1018) 1 0 0 16744 0 0) (f7 11280 0 (-4064) 16952 (-3744) 17160 15288) (f7 10640 (-2322) 28944 (-4904) (-1584) (-1681) 12560) (f7 (-3167) 20488 (-3167) 849 8712 (-507) 9144) (f7 29232 (-3167) (-1746) (-970) 19656 (-3167) 29520) (f7 (-3167) 16328 17784 (-1129) (-3167) 32400 (-2418))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 8473 6001 5234 6010 8482 0) (f7 0 6001 3951 3559 3951 6010 10544) (f7 9393 5225 3559 3167 3559 5298 9576) (f7 10457 6001 3951 3559 3951 6010 10544) (f7 0 8521 6001 5369 6010 8522 0) (f7 0 0 0 0 10794 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3 2 1 2 2 0) (f7 0 2 0 (-797) 0 2 3) (f7 2 (-164) 0 (-1346) 0 1 3) (f7 2 1 0 0 0 (-4) 3) (f7 0 0 0 (-88) 2 3 0) (f7 0 0 0 0 1 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-1) (-2) (-1) 0 0) (f7 0 (-1) (-509) (-3) (-2) (-1) 1) (f7 0 (-2) (-3) (-3) (-1010) (-2) 0) (f7 (-1) (-2) (-2) (-3) (-2) (-1) 0) (f7 0 (-2) (-40) (-2) (-1) 1 0) (f7 0 0 0 0 (-1) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1616 1712 1872 2096 2384 0) (f7 0 1392 1488 1648 1872 2160 2512) (f7 1200 1232 1328 1488 1712 2000 2352) (f7 1104 1136 1232 1392 1616 1904 2256) (f7 0 1104 1200 1360 1584 1872 0) (f7 0 0 0 0 1616 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-921) (-1161) (-1241) (-1161) (-921) 0) (f7 0 (-1481) (-1721) (-1801) (-1721) (-1481) (-1081)) (f7 (-1481) (-1881) (-2121) (-2201) (-2121) (-1881) (-1481)) (f7 (-1721) (-2121) (-2361) (-2441) (-2361) (-2121) (-1721)) (f7 0 (-2201) (-2441) (-2521) (-2441) (-2201) 0) (f7 0 0 0 0 (-2361) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1920 1392 960 624 384 0) (f7 0 1776 1248 816 480 240 96) (f7 2352 1728 1200 768 432 192 48) (f7 2400 1776 1248 816 480 240 96) (f7 0 1920 1392 960 624 384 0) (f7 0 0 0 0 864 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 328 (-696) (-1137) 256 192 0) (f7 0 613 (-2433) (-3249) (-2528) (-1123) 64) (f7 436 (-1243) 101 (-3889) (-3168) (-1443) 0) (f7 404 (-987) (-2433) (-3249) (-2528) 0 64) (f7 0 37 (-155) (-1515) (-1043) (-91) 0) (f7 0 0 0 0 (-91) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 328 (-696) (-1137) (-800) 192 0) (f7 0 613 (-2433) 256 (-2528) 0 64) (f7 613 293 (-3137) (-3953) (-3232) (-64) 0) (f7 421 (-987) (-2433) (-3249) (-91) 0 64) (f7 0 37 (-939) (-219) (-1043) (-91) 0) (f7 0 0 0 0 (-91) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1295 1303 1422 1294 1166 0) (f7 0 1303 1422 1153 1422 1294 0) (f7 503 1431 1153 897 1486 1358 320) (f7 1175 1303 1431 1153 1409 1294 0) (f7 0 1175 1303 1287 1294 726 0) (f7 0 0 0 0 (-250) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1246) (-1294) (-1287) (-1303) (-1175) 0) (f7 0 (-1294) (-1763) (-2211) (-1431) (-1303) (-1175)) (f7 (-1230) (-1358) (-1486) (-2659) (-2211) (-1431) (-1303)) (f7 (-1550) (-1294) (-1763) (-1294) (-1763) (-1303) (-1637)) (f7 0 (-1166) (-1294) (-1502) (-1303) (-1295) 0) (f7 0 0 0 0 (-1175) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 999 1143 1230 1134 702 0) (f7 0 1143 1287 1374 1153 1134 0) (f7 1143 1287 865 577 865 1166 288) (f7 87 1143 1153 1383 1153 1134 0) (f7 0 999 1143 1239 1134 662 0) (f7 0 0 0 0 (-250) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 249 105 0 96 240 0) (f7 0 105 0 (-941) (-461) 96 240) (f7 217 73 (-941) (-1421) (-941) (-48) 96) (f7 9 105 (-461) (-941) (-461) 96 240) (f7 0 249 105 9 96 240 0) (f7 0 0 0 0 240 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-95) 81 208 32 (-144) 0) (f7 0 41 (-141) 384 208 32 (-782)) (f7 (-375) 73 (-493) (-845) (-493) 0 (-558)) (f7 (-695) 41 217 (-493) 208 32 0) (f7 0 (-135) 41 (-71) 32 (-248) 0) (f7 0 0 0 0 208 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 144 (-32) 71 (-41) 135 0) (f7 0 (-192) (-950) (-1494) (-950) (-201) (-55)) (f7 176 (-352) (-1494) (-2038) (-1494) (-425) (-23)) (f7 144 (-192) (-950) (-1494) (-950) (-201) 135) (f7 0 144 (-32) (-208) (-201) 95 0) (f7 0 0 0 0 95 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 (-1694) (-1694) (-1694) (-1694) (-1758) (-1694) (-1694)
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 (-64) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-2725) (-2709) (-2725) (-2741) (-2725) (-2741) (-2750)
private def b1 : Fin 7 → ℤ := f7 25 41 25 (-133) 0 (-16) 0
private def b2 : Fin 7 → ℤ := f7 158 174 158 0 133 117 133
private def b3 : Fin 7 → ℤ := f7 41 0 (-16) 0 (-16) 0 (-16)
private def a4 : Fin 7 → ℤ := f7 137 191 0 54 65 145 (-46)
private def a5 : Fin 7 → ℤ := f7 137 191 0 54 65 145 (-46)
private def a6 : Fin 7 → ℤ := f7 69 51 46 29 23 6 0
private def a7 : Fin 7 → ℤ := f7 17 23 6 0 (-17) (-23) (-40)
private def b4 : Fin 7 → ℤ := f7 211 90 0 (-48) (-23) 143 53
private def b5 : Fin 7 → ℤ := f7 69 (-53) (-143) (-190) (-166) 0 (-90)
private def b6 : Fin 7 → ℤ := f7 48 48 48 48 48 6 48
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 913 606 913 785 913 849 913
private def a9 : Fin 7 → ℤ := f7 64 (-243) 64 0 64 0 64
private def a10 : Fin 7 → ℤ := f7 704 736 629 629 704 736 704
private def a11 : Fin 7 → ℤ := f7 (-848) (-768) (-768) (-768) (-752) (-768) (-912)
private def b8 : Fin 7 → ℤ := f7 (-174) (-127) (-111) (-63) (-16) 0 79
private def b9 : Fin 7 → ℤ := f7 (-191) (-127) (-111) (-63) (-16) 0 79
private def b10 : Fin 7 → ℤ := f7 (-463) (-447) (-399) (-418) (-800) (-456) (-475)
private def b11 : Fin 7 → ℤ := f7 400 448 496 439 688 439 975
private def a12 : Fin 7 → ℤ := f7 0 48 0 48 0 48 0
private def a13 : Fin 7 → ℤ := f7 48 0 48 0 48 (-202) 48
private def a14 : Fin 7 → ℤ := f7 (-192) 48 0 48 0 48 0
private def b12 : Fin 7 → ℤ := f7 (-2409) (-2409) (-2409) (-2409) (-2409) (-2409) (-2409)
private def b13 : Fin 7 → ℤ := f7 (-1938) 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-750)
private def b15 : Fin 7 → ℤ := f7 (-231) (-183) (-231) (-192) (-240) (-192) (-48)
private def b16 : Fin 7 → ℤ := f7 0 48 0 39 (-9) 39 183
private def b17 : Fin 7 → ℤ := f7 (-87) 57 9 48 0 48 96
private def a15 : Fin 7 → ℤ := f7 (-400) (-32) 0 32 64 96 (-1416)
private def a16 : Fin 7 → ℤ := f7 (-3264) (-3232) (-2864) (-2832) (-2800) (-2768) (-2736)
private def a17 : Fin 7 → ℤ := f7 1096 1384 1416 1448 1480 1384 0
private def b18 : Fin 7 → ℤ := f7 (-2194) (-2290) (-2386) (-2482) (-2578) (-2610) (-2706)
private def b19 : Fin 7 → ℤ := f7 1239 1143 1047 951 855 823 0
private def b20 : Fin 7 → ℤ := f7 974 1070 1038 1006 910 878 0
private def a18 : Fin 7 → ℤ := f7 (-6) 21 13 (-83) 0 (-19) 18
private def a19 : Fin 7 → ℤ := f7 (-6) 78 (-18) (-26) 0 38 (-13)
private def a20 : Fin 7 → ℤ := f7 (-19) 18 (-82) (-40) (-59) 24 (-72)
private def b21 : Fin 7 → ℤ := f7 (-3190) (-2422) (-2539) (-2535) (-2591) (-2495) (-3373)
private def b22 : Fin 7 → ℤ := f7 65 9 (-48) (-104) (-104) 0 (-118)
private def b23 : Fin 7 → ℤ := f7 0 (-56) (-336) (-561) (-336) (-65) (-121)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a15 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a16 (xIdx s) + b19 (yIdx s)
  | 10 => m3 s
  | 12 => a18 (xIdx s) + b21 (yIdx s)
  | 13 => m4 s + a13 (xIdx s) + b13 (yIdx s) + b15 (yIdx s)
  | 15 => m5 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a17 (xIdx s) + b20 (yIdx s)
  | 25 => a19 (xIdx s) + b22 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m6 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m8 s
  | 37 => m10 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a20 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b23 (yIdx s)
  | 45 => m12 s
  | 48 => a14 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 4 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 1072 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 20 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -2521 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 12 * ((0 + X s0) ^ 2 + (-8 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -155 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1239 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -1694 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 7 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 1 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 208 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (7, a10, 0, fun s => 8 * s ^ 2), (3, a11, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 913 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, 0, fun _ => 0), (13, a13, 0, fun _ => 0), (48, a14, 0, fun s => 12 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 96 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a15, 4, fun _ => 0), (9, a16, 0, fun _ => 0), (24, a17, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -1416 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a18, 0, fun _ => 0), (25, a19, 0, fun _ => 0), (38, a20, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 19 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -2567 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 11 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 15 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (7, b10, 2, fun s => 8 * s ^ 2), (3, b11, 8, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, (-4), fun _ => 0), (13, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -2409 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b15, (-8), fun _ => 0), (6, b16, 4, fun _ => 0), (48, b17, 0, fun s => 12 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, (-2), fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -493 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -2591 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 270522 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 197683 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 468205 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 4 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 1072 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -2521 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_14 : m4 (q 13) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_2, Xf_42, Yf_2, Yf_42]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -155 := by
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
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 1239 := by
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
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ -1694 := by
    convert chainVal_zero_le_dpList xq sx0 (-1694) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (7 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2) ≤ 208 := by
    convert chainVal_zero_le_dpList xq sx1 208 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 913 := by
    convert chainVal_zero_le_dpList xq sx2 913 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ 96 := by
    convert chainVal_zero_le_dpList xq sx3 96 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq34, hq41, Xf_5, Xf_2, Xf_45, Xf_42]; ring
  have hcx_5 : (a15 (xq 4) + a16 (xq 9) + a17 (xq 24)) - (8 * Sx q 5 ^ 2) ≤ -1416 := by
    convert chainVal_zero_le_dpList xq sx5 (-1416) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq34, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_45, Xf_1, Xf_7]; ring
  have hcx_6 : (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 19 := by
    convert chainVal_zero_le_dpList xq sx6 19 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (4 * Sy q 3 ^ 2) ≤ -2567 := by
    convert chainVal_zero_le_dpList yq sy0 (-2567) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (11 * Sy q 9 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList yq sy1 15 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 13) + b14 (yq 48)) - (0) ≤ -2409 := by
    convert chainVal_zero_le_dpList yq sy3 (-2409) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 13) + b16 (yq 6) + b17 (yq 48)) - (12 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq34, hq41, Yf_5, Yf_2, Yf_45, Yf_42]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 9) + b20 (yq 24)) - (8 * Sy q 5 ^ 2) ≤ -493 := by
    convert chainVal_zero_le_dpList yq sy5 (-493) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq34, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_45, Yf_1, Yf_7]; ring
  have hcy_6 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -2591 := by
    convert chainVal_zero_le_dpList yq sy6 (-2591) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 13)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 48)) + (a15 (xq 4) + a16 (xq 9) + a17 (xq 24)) + (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 13) + b14 (yq 48)) + (b15 (yq 13) + b16 (yq 6) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 9) + b20 (yq 24)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a15 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + b12 (yq 6) + b16 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a16 (xq 9) + b19 (yq 9)) + (m3 (q 10)) + 0 + (a18 (xq 12) + b21 (yq 12)) + (m4 (q 13) + a13 (xq 13) + b13 (yq 13) + b15 (yq 13)) + 0 + (m5 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a17 (xq 24) + b20 (yq 24)) + (a19 (xq 25) + b22 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m8 (q 33)) + 0 + 0 + 0 + (m10 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a20 (xq 38) + b3 (yq 38) + b7 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a14 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 7 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 7 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 4 * Sy q 3 ^ 2 + 11 * Sy q 9 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 12 * Sy q 7 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 400 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_14, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0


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
  g 32 = (0, 3) → g 5 = (0, 4) → g 14 = (6, 2) → g 7 ≠ (3, 0) → g 34 ≠ (6, 3) → g 34 ≠ (4, 6) →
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
  g 32 = (0, 3) → g 5 = (0, 4) → g 14 = (6, 2) → g 34 = (4, 6) → g 7 ≠ (3, 0) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 he_14_44 hn_7_21
  by_cases hg_34_45 : g 34 = (6, 3)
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
    have hq_5_4 : q 5 = 4 := Fin.ext (by simp [hq, he_5_4])
    have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
    have hq_34_45 : q 34 = 45 := Fin.ext (by simp [hq, hg_34_45])
    have hne_7_21 : q 7 ≠ 21 := fun e => hn_7_21 (by
      have hv : 7 * (g 7).1.val + (g 7).2.val = 21 := congrArg Fin.val e
      have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
    exact L0.bound q hq_5_4 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_45 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21
  ·
    by_cases hg_34_34 : g 34 = (4, 6)
    · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 he_14_44 hg_34_34 hn_7_21
    · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 he_14_44 hn_7_21 hg_34_45 hg_34_34

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
