import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Proof of 7x7 Delacorte subcase oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2 via 4 exact coupled-chain LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_7x7_H1R1H2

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
private def U : Fin 49 → ℤ := f49 (f7 (-597) (-213) (-85) 482 63 1934 0) (f7 1850 1114 3866 180 12880 1 0) (f7 3322 3570 (-2990) 0 (-118) 1 0) (f7 1 358 28944 12402 1061 1162 0) (f7 (-597) 8558 (-597) 0 1900 3634 2322) (f7 29232 (-597) 1082 1630 0 (-597) 29520) (f7 (-597) 0 6474 1418 (-597) 32400 242)
private def V : Fin 49 → ℤ := f49 (f7 0 11378 7838 6830 7838 11414 0) (f7 11378 5894 3398 2677 3398 5894 11414) (f7 7838 3398 1381 989 1381 3398 7874) (f7 6830 2677 989 597 989 2677 6866) (f7 0 3398 1381 989 1381 3398 7874) (f7 11378 5894 3398 2677 3398 5894 11414) (f7 0 11378 7838 6830 7838 11414 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 1891 2055 2007 2055 2007 0) (f7 2295 2055 1911 1863 1911 2055 1671) (f7 2055 2007 0 (-664) 0 1911 2019) (f7 2295 2055 (-664) (-1328) (-664) 1863 1971) (f7 0 2199 0 (-664) 0 1911 2019) (f7 1707 2439 2199 840 2007 2055 2163) (f7 0 1891 2439 2007 2247 2295 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 4599 4455 4407 4455 4563 0) (f7 4791 3803 2615 4359 4371 4515 4563) (f7 4371 4599 4455 200 4323 2531 4419) (f7 4983 4743 4563 4419 0 4323 4371) (f7 0 2531 4611 200 4419 2531 4419) (f7 5331 4995 4755 2280 4563 4515 4563) (f7 0 4791 4995 4851 4803 4755 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 860 580 412 356 412 0) (f7 784 504 (-1076) 132 (-1076) 132 188) (f7 56 (-1076) (-2767) (-3439) (-2767) (-36) 20) (f7 336 (-1475) (-3495) (-4167) (-3495) (-92) (-92)) (f7 0 (-1076) (-2767) (-3439) (-2767) (-112) 20) (f7 336 56 (-1264) (-168) (-112) 56 0) (f7 0 224 56 0 56 112 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 4130 4318 4150 4094 4150 0) (f7 4710 4318 2442 2099 3814 3870 3926) (f7 3794 4150 971 3702 3646 3702 3758) (f7 3682 2131 3814 (-429) 3590 3646 3702) (f7 0 3926 971 3702 3646 3702 3758) (f7 4186 3906 3738 3682 3702 3870 3926) (f7 0 3830 3794 3738 3794 3850 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 2680 1632 1992 2704 2576 0) (f7 2936 2808 2832 2905 2832 2704 0) (f7 2951 2832 2960 3079 2905 2832 1596) (f7 1992 2951 2649 2393 2649 2951 1956) (f7 0 2832 2905 3033 2905 2832 1596) (f7 2680 2808 2832 2951 2832 2280 0) (f7 0 36 1632 1992 1632 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 (-2576) (-3072) (-2823) (-3072) (-4128) 0) (f7 (-4092) (-2808) (-2832) (-2951) (-2832) (-2808) (-2680)) (f7 (-2704) (-2832) (-3335) (-3783) (-2905) (-2832) (-3108)) (f7 (-2904) (-2951) (-3783) (-4231) (-3783) (-2951) (-2823)) (f7 0 (-2832) (-3335) (-3783) (-3335) (-2832) (-3108)) (f7 (-4092) (-2808) (-2832) (-2951) (-2832) (-2808) (-4128)) (f7 0 (-2576) (-2704) (-2777) (-3072) (-2680) 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 1776 1920 2160 2496 2928 0) (f7 1200 1248 1392 1632 1968 2400 2928) (f7 768 816 960 1200 1536 1968 2496) (f7 432 480 624 864 1200 1632 2160) (f7 0 240 384 624 960 1392 1920) (f7 48 96 240 480 816 1248 1776) (f7 0 48 192 432 768 1200 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 144 (-920) (-592) 200 120 0) (f7 (-2420) (-336) 120 200 120 (-24) (-2456)) (f7 144 120 97 344 264 120 (-24)) (f7 100 200 (-191) 200 408 161 17) (f7 0 120 200 344 97 120 (-24)) (f7 (-2420) (-24) 120 208 120 (-336) 120) (f7 0 0 (-920) (-592) (-920) 144 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 (-144) (-200) (-64) 24 0 0) (f7 (-120) 0 (-120) (-271) (-120) 24 168) (f7 24 (-120) (-719) (-1199) (-719) (-120) 24) (f7 (-17) (-264) (-1199) (-1679) (-56) (-200) (-100)) (f7 0 (-120) (-719) (-1199) (-719) (-120) (-236)) (f7 168 24 (-120) (-200) (-120) 0 0) (f7 0 (-1124) (-200) (-56) 0 (-144) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 96 (-16) (-96) (-144) (-160) 0) (f7 256 112 0 (-80) (-128) (-144) (-160)) (f7 144 64 (-80) (-160) (-208) (-224) (-240)) (f7 64 (-16) (-128) (-208) (-256) (-272) (-288)) (f7 0 (-32) (-144) (-224) (-272) (-288) (-304)) (f7 0 (-16) (-128) (-208) (-256) (-272) (-288)) (f7 0 0 (-112) (-192) (-240) (-256) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 256 144 64 16 0 0) (f7 288 272 160 80 32 16 0) (f7 304 288 144 32 (-48) (-96) (-112)) (f7 224 208 64 (-48) (-128) (-176) (-192)) (f7 0 160 16 (-96) (-176) (-224) (-240)) (f7 160 144 0 (-112) (-192) (-240) (-256)) (f7 0 160 16 (-96) (-176) (-224) 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 384 96 0) (f7 0 0 0 0 0 0 96) (f7 0 0 0 0 0 0 384) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 71 0 71 0 0) (f7 0 71 0 71 142 71 0) (f7 71 142 (-1984) (-2674) 71 142 71) (f7 142 213 (-2638) 71 142 (-1116) 142) (f7 0 142 71 (-2674) (-1984) 142 71) (f7 0 71 0 71 0 71 (-259)) (f7 0 0 71 0 71 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 4647 4437 4647 4576 4647 0) (f7 4647 4576 4647 4576 4647 4576 4647) (f7 4576 4505 846 0 4576 4505 4576) (f7 4505 4576 4505 (-846) 4505 4434 4505) (f7 0 4505 4576 4647 985 4505 4576) (f7 4647 4576 4505 4576 4647 4576 4647) (f7 0 4647 4576 4647 4576 4647 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-36) (-212) (-492) (-212) (-388) 0) (f7 (-2064) (-212) (-36) (-59) (-36) (-300) (-36)) (f7 (-104) (-36) (-251) 316 (-251) (-36) (-792)) (f7 (-492) 0 (-603) (-955) 316 (-36) (-212)) (f7 0 (-36) 140 117 140 (-36) (-792)) (f7 (-36) (-212) (-36) (-59) (-36) (-300) (-2100)) (f7 0 (-36) (-212) (-492) (-212) (-2100) 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 (-628) 176 199 176 (-664) 0) (f7 352 176 (-136) 23 0 176 0) (f7 104 0 (-927) (-1471) (-927) 0 176) (f7 176 (-351) (-1471) (-2015) (-1471) (-351) 140) (f7 0 0 (-927) (-1471) (-927) (-136) 68) (f7 0 176 0 (-351) (-136) 176 (-664)) (f7 0 352 176 199 176 (-664) 0)
private def a0 : Fin 7 → ℤ := f7 (-52) (-28) (-56) (-16) 0 48 128
private def a1 : Fin 7 → ℤ := f7 (-292) (-296) (-280) (-256) (-208) (-128) (-112)
private def a2 : Fin 7 → ℤ := f7 144 140 124 140 188 244 324
private def b0 : Fin 7 → ℤ := f7 (-36) 200 (-40) 0 (-40) (-56) (-72)
private def b1 : Fin 7 → ℤ := f7 0 (-16) (-484) (-500) (-516) (-556) (-516)
private def b2 : Fin 7 → ℤ := f7 186 272 160 80 32 16 0
private def a3 : Fin 7 → ℤ := f7 (-260) (-188) 40 0 40 0 40
private def a4 : Fin 7 → ℤ := f7 (-332) (-40) (-32) (-72) (-32) (-72) (-32)
private def a5 : Fin 7 → ℤ := f7 0 (-32) (-64) (-32) (-72) (-32) 0
private def a6 : Fin 7 → ℤ := f7 64 32 0 32 0 32 64
private def b3 : Fin 7 → ℤ := f7 96 (-132) 96 0 96 (-56) 96
private def b4 : Fin 7 → ℤ := f7 0 (-96) 0 (-96) 0 (-96) 0
private def b5 : Fin 7 → ℤ := f7 64 32 (-8) 32 0 32 28
private def b6 : Fin 7 → ℤ := f7 0 (-32) (-64) (-32) (-64) (-32) 0
private def a7 : Fin 7 → ℤ := f7 0 0 (-48) (-48) (-48) 0 0
private def a8 : Fin 7 → ℤ := f7 48 48 0 0 0 48 48
private def a9 : Fin 7 → ℤ := f7 0 0 (-48) (-48) (-168) 0 0
private def a10 : Fin 7 → ℤ := f7 0 48 0 0 (-48) 0 48
private def b7 : Fin 7 → ℤ := f7 5654 5654 5606 5570 5534 5582 5582
private def b8 : Fin 7 → ℤ := f7 48 48 (-120) 0 0 48 12
private def b9 : Fin 7 → ℤ := f7 48 48 0 0 (-120) 48 12
private def b10 : Fin 7 → ℤ := f7 (-48) (-60) (-96) (-96) (-96) (-48) (-96)
private def a11 : Fin 7 → ℤ := f7 (-6438) (-6454) (-6470) (-6358) (-6310) (-6326) (-6342)
private def a12 : Fin 7 → ℤ := f7 7974 7958 7942 7926 7974 8086 8070
private def a13 : Fin 7 → ℤ := f7 (-1672) (-1760) (-1672) (-1664) (-1728) (-1760) (-1736)
private def a14 : Fin 7 → ℤ := f7 104 128 32 0 32 72 40
private def b11 : Fin 7 → ℤ := f7 (-252) (-236) (-220) (-204) (-128) (-16) 0
private def b12 : Fin 7 → ℤ := f7 0 16 32 48 124 236 252
private def b13 : Fin 7 → ℤ := f7 (-32) 0 32 64 32 28 28
private def b14 : Fin 7 → ℤ := f7 (-94) (-190) (-222) (-190) (-94) 0 32
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 (-513) 7 7 0 7 7 7
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 (-7) 0 0 (-513)
private def b15 : Fin 7 → ℤ := f7 3778 3778 3778 3778 3778 3778 3778
private def b16 : Fin 7 → ℤ := f7 235 235 235 235 235 235 235
private def b17 : Fin 7 → ℤ := f7 (-585) (-769) (-585) (-593) (-585) (-769) (-585)
private def b18 : Fin 7 → ℤ := f7 351 351 267 67 267 351 351
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-513) 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 1332 1332 1332 1324 1332 1332 1332
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-192)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 0 0 0 (-7) 0 0 0
private def a27 : Fin 7 → ℤ := f7 (-249) (-267) (-249) (-267) (-249) (-267) (-249)
private def a28 : Fin 7 → ℤ := f7 285 267 285 267 285 267 285
private def a29 : Fin 7 → ℤ := f7 (-602) (-9) 0 9 0 (-9) (-36)
private def a30 : Fin 7 → ℤ := f7 0 (-27) (-36) (-45) (-85) (-27) 0
private def b27 : Fin 7 → ℤ := f7 2979 2961 2979 2997 2979 2961 2943
private def b28 : Fin 7 → ℤ := f7 36 18 0 (-18) (-139) (-18) 0
private def b29 : Fin 7 → ℤ := f7 (-9) (-18) (-9) 0 (-9) (-18) (-45)
private def b30 : Fin 7 → ℤ := f7 27 0 (-9) (-18) (-58) (-18) (-9)
private def a31 : Fin 7 → ℤ := f7 0 (-132) (-264) (-384) (-264) (-180) 0
private def a32 : Fin 7 → ℤ := f7 348 216 24 (-96) 24 168 288
private def a33 : Fin 7 → ℤ := f7 60 (-132) (-264) (-348) (-264) (-84) 0
private def a34 : Fin 7 → ℤ := f7 (-20) (-20) (-61) (-20) (-20) (-20) (-20)
private def a35 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a36 : Fin 7 → ℤ := f7 12359 12359 12359 12359 12359 12359 12359
private def a37 : Fin 7 → ℤ := f7 (-12359) (-12359) (-12359) (-12359) (-12359) (-12359) (-12359)
private def a38 : Fin 7 → ℤ := f7 0 0 0 0 (-36) 0 0
private def a39 : Fin 7 → ℤ := f7 0 0 0 0 (-32) 0 0
private def b31 : Fin 7 → ℤ := f7 384 (-12) 120 0 120 216 348
private def b32 : Fin 7 → ℤ := f7 (-24) (-126) (-288) (-390) (-288) (-96) 0
private def b33 : Fin 7 → ℤ := f7 64 (-38) (-200) (-302) (-200) (-104) 88
private def b34 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b35 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b36 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b37 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b38 : Fin 7 → ℤ := f7 0 (-88) 0 0 0 0 0
private def b39 : Fin 7 → ℤ := f7 0 0 (-96) (-128) (-96) 0 0
private def a40 : Fin 7 → ℤ := f7 (-710) 43 0 21 0 43 64
private def a41 : Fin 7 → ℤ := f7 (-21) 21 (-21) (-43) (-21) 21 0
private def a42 : Fin 7 → ℤ := f7 0 (-21) (-64) (-43) (-129) (-21) 0
private def b40 : Fin 7 → ℤ := f7 (-732) 21 (-21) 0 (-21) 21 (-15)
private def b41 : Fin 7 → ℤ := f7 0 0 (-36) (-21) (-43) 0 (-36)
private def b42 : Fin 7 → ℤ := f7 7 (-15) 0 (-36) (-36) (-15) (-15)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a34 (xIdx s) + b34 (yIdx s)
  | 5 => a0 (xIdx s) + b0 (yIdx s)
  | 6 => a16 (xIdx s) + a23 (xIdx s) + b16 (yIdx s) + b23 (yIdx s)
  | 7 => a5 (xIdx s) + b5 (yIdx s)
  | 8 => a8 (xIdx s) + b8 (yIdx s)
  | 9 => a13 (xIdx s) + a35 (xIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 10 => a29 (xIdx s) + b29 (yIdx s)
  | 12 => a40 (xIdx s) + b40 (yIdx s)
  | 13 => m0 s + a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 14 => a31 (xIdx s) + b31 (yIdx s)
  | 15 => m2 s + a3 (xIdx s) + b3 (yIdx s)
  | 16 => m4 s
  | 17 => m6 s + a1 (xIdx s) + a7 (xIdx s) + b1 (yIdx s) + b7 (yIdx s)
  | 18 => m7 s
  | 19 => m9 s + a11 (xIdx s) + a36 (xIdx s) + b11 (yIdx s) + b36 (yIdx s)
  | 20 => m11 s + a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 21 => m12 s + a27 (xIdx s) + b27 (yIdx s)
  | 22 => m14 s
  | 24 => a37 (xIdx s) + b37 (yIdx s)
  | 25 => a41 (xIdx s) + b41 (yIdx s)
  | 26 => a9 (xIdx s) + b9 (yIdx s)
  | 27 => m1 s + a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 29 => a2 (xIdx s) + a14 (xIdx s) + a32 (xIdx s) + b2 (yIdx s) + b14 (yIdx s) + b32 (yIdx s)
  | 31 => m3 s + a4 (xIdx s) + b4 (yIdx s)
  | 32 => a30 (xIdx s) + b30 (yIdx s)
  | 33 => m5 s
  | 34 => a19 (xIdx s) + a25 (xIdx s) + a38 (xIdx s) + b19 (yIdx s) + b25 (yIdx s) + b38 (yIdx s)
  | 37 => m8 s
  | 38 => a42 (xIdx s) + b42 (yIdx s)
  | 39 => m10 s + a6 (xIdx s) + a12 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b12 (yIdx s) + b39 (yIdx s)
  | 43 => m13 s + a28 (xIdx s) + b28 (yIdx s)
  | 44 => a10 (xIdx s) + a33 (xIdx s) + b10 (yIdx s) + b33 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + a26 (xIdx s) + b20 (yIdx s) + b26 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then R s == 52 else true) && (if i.val == 39 then R s == 52 && s.val != 41 && s.val != 47 else true) && (if i.val == 19 then R s == 52 else true) && (if i.val == 44 then R s == 52 else true) && (if i.val == 17 then s.val == 35 || s.val == 43 || s.val == 28 || s.val == 44 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 6378 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 14 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3702 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_18_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 12 * ((-6 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 4 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m11 s0 - 24 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 17 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 4653 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -36 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 2, fun _ => 0), (17, a1, 0, fun _ => 0), (29, a2, 0, fun s => 4 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a3, (-6), fun _ => 0), (31, a4, 0, fun s => 2 * s ^ 2), (7, a5, 6, fun _ => 0), (39, a6, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, a7, (-6), fun _ => 0), (8, a8, 0, fun _ => 0), (26, a9, 0, fun _ => 0), (44, a10, 0, fun s => 12 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 48 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a11, 0, fun _ => 0), (39, a12, 0, fun s => 12 * s ^ 2), (9, a13, 0, fun _ => 0), (29, a14, 0, fun s => 8 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a15, 6, fun _ => 0), (6, a16, 0, fun _ => 0), (13, a17, 0, fun _ => 0), (27, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 7 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 6, fun _ => 0), (27, a22, 0, fun _ => 0), (6, a23, 0, fun _ => 0), (20, a24, 0, fun _ => 0), (34, a25, 0, fun _ => 0), (48, a26, 0, fun _ => 0)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1332 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a27, 0, fun _ => 0), (43, a28, 0, fun s => 2 * s ^ 2), (10, a29, 0, fun _ => 0), (32, a30, 0, fun s => 20 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 4 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a31, 0, fun _ => 0), (29, a32, 0, fun _ => 0), (44, a33, 0, fun s => 16 * s ^ 2), (4, a34, 0, fun _ => 0), (9, a35, 0, fun _ => 0), (19, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun _ => 0), (39, a39, 0, fun s => 8 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sx8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a40, 0, fun _ => 0), (25, a41, 0, fun _ => 0), (38, a42, 0, fun s => 24 * s ^ 2)]
private lemma dpX_8_ok : getL (dpList sx8 0 1) 0 ≤ 22 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (17, b1, 0, fun _ => 0), (29, b2, 0, fun s => 4 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -72 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b3, (-6), fun _ => 0), (31, b4, 0, fun s => 2 * s ^ 2), (7, b5, 6, fun _ => 0), (39, b6, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 88 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, b7, 6, fun _ => 0), (8, b8, 0, fun _ => 0), (26, b9, 0, fun _ => 0), (44, b10, 0, fun s => 12 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 5654 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b11, 0, fun _ => 0), (39, b12, 0, fun s => 4 * s ^ 2), (9, b13, 0, fun _ => 0), (29, b14, 0, fun s => 8 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b15, (-6), fun _ => 0), (6, b16, 0, fun _ => 0), (13, b17, 0, fun _ => 0), (27, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 3779 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-6), fun _ => 0), (27, b22, 0, fun _ => 0), (6, b23, 0, fun _ => 0), (20, b24, 0, fun _ => 0), (34, b25, 0, fun _ => 0), (48, b26, 0, fun _ => 0)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b27, 0, fun _ => 0), (43, b28, 0, fun s => 2 * s ^ 2), (10, b29, 0, fun _ => 0), (32, b30, 0, fun s => 20 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 2965 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b31, 0, fun _ => 0), (29, b32, 0, fun _ => 0), (44, b33, 0, fun s => 16 * s ^ 2), (4, b34, 0, fun _ => 0), (9, b35, 0, fun _ => 0), (19, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun _ => 0), (39, b39, 0, fun s => 8 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 120 := by decide +kernel
private def sy8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b40, 0, fun _ => 0), (25, b41, 0, fun _ => 0), (38, b42, 0, fun s => 24 * s ^ 2)]
private lemma dpY_8_ok : getL (dpList sy8 0 1) 0 ≤ -14 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 184018 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 245007 := by decide +kernel
theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 28) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : R (q 19) = 52) (hR44 : R (q 44) = 52) (h39n1 : q 39 ≠ 41) (h39n2 : q 39 ≠ 47) (h17 : q 17 = 35 ∨ q 17 = 43 ∨ q 17 = 28 ∨ q 17 = 44) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 29
      · subst hi; simp [hR29]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then R (q i) == 52 && (q i).val != 41 && (q i).val != 47 else true) = true := by
      by_cases hi : i = 39
      · subst hi
        have hn1 : ((q 39).val != 41) = true := bne_iff_ne.mpr (fun e => h39n1 (Fin.ext e))
        have hn2 : ((q 39).val != 47) = true := bne_iff_ne.mpr (fun e => h39n2 (Fin.ext e))
        simp [hR39, hn1, hn2]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 17 then (q i).val == 35 || (q i).val == 43 || (q i).val == 28 || (q i).val == 44 else true) = true := by
      by_cases hi : i = 17
      · subst hi; rcases h17 with h | h | h | h <;> simp [h]
      · have : (i.val == 17) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h6 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, h6, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 429025 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_14 : (m0 (q 13) + m1 (q 27)) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 6378 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m2 (q 15) + m3 (q 31)) - 14 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 3702 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m4 (q 16) + m5 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_18 : m6 (q 17) - 12 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ 0 := by
    have hb := b2_18_ok (q 17) (hokS 17 (by decide))
    rw [Sx_18, Sy_18, hq35, Xf_6, Yf_6]; linarith
  have h2d_19 : (m7 (q 18) + m8 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m9 (q 19) + m10 (q 39)) - 4 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m11 (q 20) - 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 17 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 4653 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -36 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 17) + a2 (xq 29)) - (4 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq23, hq35, hq41, hq47, Xf_28, Xf_48, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a3 (xq 15) + a4 (xq 31) + a5 (xq 7) + a6 (xq 39)) - (2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_2 : (a7 (xq 17) + a8 (xq 8) + a9 (xq 26) + a10 (xq 44)) - (12 * Sx q 9 ^ 2) ≤ 48 := by
    convert chainVal_zero_le_dpList xq sx2 48 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq35, Xf_6]; ring
  have hcx_3 : (a11 (xq 19) + a12 (xq 39) + a13 (xq 9) + a14 (xq 29)) - (12 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_4 : (a15 (xq 20) + a16 (xq 6) + a17 (xq 13) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx4 7 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a21 (xq 13) + a22 (xq 27) + a23 (xq 6) + a24 (xq 20) + a25 (xq 34) + a26 (xq 48)) - (0) ≤ 1332 := by
    convert chainVal_zero_le_dpList xq sx5 1332 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq]; ring
  have hcx_6 : (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) - (2 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx6 4 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_7 : (a31 (xq 14) + a32 (xq 29) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) - (16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_8 : (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 22 := by
    convert chainVal_zero_le_dpList xq sx8 22 dpX_8_ok using 1
    simp only [sx8, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 17) + b2 (yq 29)) - (4 * Sy q 6 ^ 2) ≤ -72 := by
    convert chainVal_zero_le_dpList yq sy0 (-72) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq23, hq35, hq41, hq47, Yf_28, Yf_48, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b3 (yq 15) + b4 (yq 31) + b5 (yq 7) + b6 (yq 39)) - (2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2) ≤ 88 := by
    convert chainVal_zero_le_dpList yq sy1 88 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_2 : (b7 (yq 17) + b8 (yq 8) + b9 (yq 26) + b10 (yq 44)) - (12 * Sy q 9 ^ 2) ≤ 5654 := by
    convert chainVal_zero_le_dpList yq sy2 5654 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq35, Yf_6]; ring
  have hcy_3 : (b11 (yq 19) + b12 (yq 39) + b13 (yq 9) + b14 (yq 29)) - (4 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_4 : (b15 (yq 20) + b16 (yq 6) + b17 (yq 13) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 3779 := by
    convert chainVal_zero_le_dpList yq sy4 3779 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b21 (yq 13) + b22 (yq 27) + b23 (yq 6) + b24 (yq 20) + b25 (yq 34) + b26 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq]; ring
  have hcy_6 : (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) - (2 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2) ≤ 2965 := by
    convert chainVal_zero_le_dpList yq sy6 2965 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_7 : (b31 (yq 14) + b32 (yq 29) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) - (16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2) ≤ 120 := by
    convert chainVal_zero_le_dpList yq sy7 120 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_8 : (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -14 := by
    convert chainVal_zero_le_dpList yq sy8 (-14) dpY_8_ok using 1
    simp only [sy8, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 64 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_28, Xf_48, Xf_6, Xf_0, Yf_28, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 13) + m1 (q 27)) + (m2 (q 15) + m3 (q 31)) + (m4 (q 16) + m5 (q 33)) + (m6 (q 17)) + (m7 (q 18) + m8 (q 37)) + (m9 (q 19) + m10 (q 39)) + (m11 (q 20)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 17) + a2 (xq 29)) + (a3 (xq 15) + a4 (xq 31) + a5 (xq 7) + a6 (xq 39)) + (a7 (xq 17) + a8 (xq 8) + a9 (xq 26) + a10 (xq 44)) + (a11 (xq 19) + a12 (xq 39) + a13 (xq 9) + a14 (xq 29)) + (a15 (xq 20) + a16 (xq 6) + a17 (xq 13) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 27) + a23 (xq 6) + a24 (xq 20) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) + (a31 (xq 14) + a32 (xq 29) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) + (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) + (b0 (yq 5) + b1 (yq 17) + b2 (yq 29)) + (b3 (yq 15) + b4 (yq 31) + b5 (yq 7) + b6 (yq 39)) + (b7 (yq 17) + b8 (yq 8) + b9 (yq 26) + b10 (yq 44)) + (b11 (yq 19) + b12 (yq 39) + b13 (yq 9) + b14 (yq 29)) + (b15 (yq 20) + b16 (yq 6) + b17 (yq 13) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 27) + b23 (yq 6) + b24 (yq 20) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) + (b31 (yq 14) + b32 (yq 29) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) + (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a34 (xq 4) + b34 (yq 4)) + (a0 (xq 5) + b0 (yq 5)) + (a16 (xq 6) + a23 (xq 6) + b16 (yq 6) + b23 (yq 6)) + (a5 (xq 7) + b5 (yq 7)) + (a8 (xq 8) + b8 (yq 8)) + (a13 (xq 9) + a35 (xq 9) + b13 (yq 9) + b35 (yq 9)) + (a29 (xq 10) + b29 (yq 10)) + 0 + (a40 (xq 12) + b40 (yq 12)) + (m0 (q 13) + a17 (xq 13) + a21 (xq 13) + b17 (yq 13) + b21 (yq 13)) + (a31 (xq 14) + b31 (yq 14)) + (m2 (q 15) + a3 (xq 15) + b3 (yq 15)) + (m4 (q 16)) + (m6 (q 17) + a1 (xq 17) + a7 (xq 17) + b1 (yq 17) + b7 (yq 17)) + (m7 (q 18)) + (m9 (q 19) + a11 (xq 19) + a36 (xq 19) + b11 (yq 19) + b36 (yq 19)) + (m11 (q 20) + a15 (xq 20) + a24 (xq 20) + b15 (yq 20) + b24 (yq 20)) + (m12 (q 21) + a27 (xq 21) + b27 (yq 21)) + (m14 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a41 (xq 25) + b41 (yq 25)) + (a9 (xq 26) + b9 (yq 26)) + (m1 (q 27) + a18 (xq 27) + a22 (xq 27) + b18 (yq 27) + b22 (yq 27)) + 0 + (a2 (xq 29) + a14 (xq 29) + a32 (xq 29) + b2 (yq 29) + b14 (yq 29) + b32 (yq 29)) + 0 + (m3 (q 31) + a4 (xq 31) + b4 (yq 31)) + (a30 (xq 32) + b30 (yq 32)) + (m5 (q 33)) + (a19 (xq 34) + a25 (xq 34) + a38 (xq 34) + b19 (yq 34) + b25 (yq 34) + b38 (yq 34)) + 0 + 0 + (m8 (q 37)) + (a42 (xq 38) + b42 (yq 38)) + (m10 (q 39) + a6 (xq 39) + a12 (xq 39) + a39 (xq 39) + b6 (yq 39) + b12 (yq 39) + b39 (yq 39)) + 0 + 0 + 0 + (m13 (q 43) + a28 (xq 43) + b28 (yq 43)) + (a10 (xq 44) + a33 (xq 44) + b10 (yq 44) + b33 (yq 44)) + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + a26 (xq 48) + b20 (yq 48) + b26 (yq 48)) = _; abel
  have hbud : (12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 14 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 12 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 4 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 24 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 17 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 4 * Sx q 6 ^ 2 + 2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 12 * Sx q 9 ^ 2 + 12 * Sx q 20 ^ 2 + 8 * Sx q 10 ^ 2 + 2 * Sx q 22 ^ 2 + 20 * Sx q 11 ^ 2 + 16 * Sx q 15 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 4 * Sy q 6 ^ 2 + 2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 12 * Sy q 9 ^ 2 + 4 * Sy q 20 ^ 2 + 8 * Sy q 10 ^ 2 + 2 * Sy q 22 ^ 2 + 20 * Sy q 11 ^ 2 + 16 * Sy q 15 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 128 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_14, h2d_16, h2d_17, h2d_18, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-13673) (-12137) (-11625) (-9389) (-11012) 1 1) (f7 0 (-6909) 17915 (-10682) 51520 (-11111) 1) (f7 1021 (-7695) (-11625) 0 (-12474) 0 0) (f7 1 (-11059) 115776 3632 0 (-5484) 1) (f7 (-13673) 0 (-13673) (-7506) (-3837) (-8446) 1) (f7 116928 (-13673) (-6317) (-4917) 1 (-13673) 118080) (f7 (-13673) 7746 14341 (-4602) (-13673) 129600 1)
private def V : Fin 49 → ℤ := f49 (f7 0 57106 42612 38803 42739 57682 0) (f7 57059 34868 24909 21993 24909 35032 57684) (f7 42434 24909 16809 15241 16809 24909 42925) (f7 38488 22004 15241 13673 15241 22168 38868) (f7 42452 24923 16809 15241 16809 24923 42943) (f7 56943 34881 24924 22011 24923 35034 57434) (f7 0 57072 0 38687 43026 57565 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-215) 493 302 367 0 0) (f7 1709 750 175 (-17) (-209) 192 (-1802)) (f7 1517 (-2056) (-17) (-384) (-575) (-2467) 192) (f7 1709 (-3400) (-10423) (-575) (-767) (-575) 0) (f7 2285 (-2052) 192 (-384) (-575) (-2462) 192) (f7 (-209) 755 (-3073) 192 0 192 (-1534)) (f7 0 (-148) 0 1151 959 1151 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 10095 9520 9328 9520 10095 0) (f7 10863 9904 2111 0 9328 9729 9537) (f7 11054 2114 (-4856) 9328 9137 9153 9219) (f7 11630 10671 10095 9520 9153 1183 9027) (f7 12589 2118 10287 (-8297) (-4711) 9153 9219) (f7 10996 11821 10863 10287 9920 7650 9794) (f7 0 12780 0 11246 9707 10687 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 14436 13369 12729 12516 12558 0) (f7 14009 12942 7281 11662 7303 11245 11705) (f7 12942 11876 (-18) 11023 4 10851 11065) (f7 12302 4990 10596 10383 10596 10638 10851) (f7 12089 11023 0 (-2962) 22 10851 11065) (f7 12302 11236 10596 10383 5829 11236 11449) (f7 0 11449 0 10596 10809 11023 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 14264 13198 12558 12345 12558 0) (f7 13838 9838 12131 4209 11278 11491 11705) (f7 12771 5857 (-18) 10851 4 10851 11065) (f7 12131 11065 (-2956) 10211 10425 10638 10851) (f7 11918 10851 0 9998 10211 5973 11065) (f7 12131 11065 10425 10211 10425 10809 11278) (f7 0 11449 0 10596 10809 10851 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-5066) (-3850) (-5194) (-198) 0) (f7 (-11737) (-293) (-324) 0 (-324) (-2670) (-12363)) (f7 (-836) (-324) 0 (-1024) 0 (-324) (-710)) (f7 (-3535) 175 (-1024) (-2048) (-1024) 118 (-198)) (f7 (-4906) (-337) 175 (-1024) 175 (-337) (-5398)) (f7 (-11621) (-295) (-339) (-18) (-337) (-458) (-198)) (f7 0 (-11750) 0 (-3734) (-5481) (-12243) 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 (-4980) (-566) 530 851 (-5556) 0) (f7 (-4932) 458 337 (-107) 337 295 (-5558)) (f7 710 337 (-1643) 337 (-1643) 337 (-879)) (f7 198 (-118) (-3435) 849 (-3435) (-281) (-182)) (f7 710 324 (-1643) (-3435) (-1643) 324 836) (f7 1222 710 324 0 324 293 (-5308)) (f7 0 (-4945) 0 512 512 (-5438) 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 1388 812 (-1849) 589 (-9848) 0) (f7 (-9224) 812 1165 1361 1165 (-797) (-9849)) (f7 (-2759) 1165 1105 1937 1741 1165 (-3251)) (f7 (-1534) 1728 (-47) 2513 1931 1355 779) (f7 1728 1152 1105 (-47) 1105 1152 1237) (f7 (-9108) 576 1152 1343 1152 576 (-9600)) (f7 0 (-9237) 0 (-1733) (-3351) (-9730) 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 (-576) (-767) (-576) 0 0) (f7 (-5397) (-576) (-1152) (-1343) (-1152) (-576) (-6023)) (f7 (-1237) (-1152) (-3516) (-5436) (-3516) (-1152) (-1728)) (f7 (-779) (-1355) (-5436) (-7356) (-1937) (-1898) (-1159)) (f7 (-1255) (-1165) (-3516) (-1937) (-3516) (-1165) (-589)) (f7 (-13) (-660) (-1167) (-1361) (-1165) (-812) (-236)) (f7 0 (-13) 0 (-785) (-812) (-5904) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 20 (-51) (-102) (-133) (-202) 0) (f7 123 31 (-41) (-92) (-123) (-133) (-123)) (f7 72 61 (-10) (-61) (-92) (-102) (-92)) (f7 41 31 20 (-10) (-41) (-51) (-41)) (f7 10 0 10 20 31 20 31) (f7 0 (-10) 0 31 61 92 123) (f7 0 (-20) 0 20 72 143 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-143) (-133) (-102) (-51) 20 0) (f7 (-123) (-133) (-123) (-92) (-41) 10 0) (f7 (-113) (-102) (-92) (-61) (-10) (-20) (-31)) (f7 (-82) (-72) (-41) (-10) (-41) (-72) (-82)) (f7 (-31) (-20) 10 (-20) (-72) (-102) (-113)) (f7 41 51 41 (-31) (-82) (-113) (-123)) (f7 0 143 0 (-20) (-72) (-102) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1536 384 0) (f7 0 0 0 0 0 0 384) (f7 0 0 0 0 0 0 1536) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-1659) 227 (-34) 227 (-1743) 0) (f7 (-355) (-94) (-34) (-4078) (-34) 180 (-81)) (f7 (-94) (-3644) (-94) (-10780) (-8025) 440 180) (f7 (-355) (-94) 149 (-94) (-10723) 232 (-28)) (f7 (-112) 149 (-8379) (-10913) (-8158) (-3298) 28) (f7 (-372) (-112) 149 409 259 (-1) (-232)) (f7 0 (-1566) 0 259 (-1) (-262) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 261 0 (-261) 0 371 0) (f7 231 0 (-261) (-9442) (-150) 110 371) (f7 (-30) 27 (-14636) (-17886) 110 (-7237) 110) (f7 27 (-9858) 27 110 (-150) (-9529) 354) (f7 (-181) (-442) (-14458) 354 93 354 93) (f7 79 (-181) 32 293 32 93 354) (f7 0 32 0 32 (-655) 32 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 970 (-959) (-1919) 0 0) (f7 1183 0 1031 970 1031 327 1031) (f7 (-1614) 1031 202 (-1206) 202 1031 327) (f7 569 1273 (-1206) (-2614) 92 796 92) (f7 883 1017 953 249 796 1017 391) (f7 (-7195) 312 1016 953 1017 313 (-7686)) (f7 0 (-392) 0 249 313 (-391) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 391 (-313) (-249) (-697) 392 0) (f7 (-3784) (-313) (-1587) (-2415) (-1016) (-477) (-4409)) (f7 (-391) (-1017) (-4719) (-249) (-4719) (-1017) (-883)) (f7 (-92) (-2425) (-92) (-9071) (-6895) (-2589) (-569)) (f7 (-327) (-1600) (-4719) (-6895) (-4719) (-1031) (-900)) (f7 (-1031) (-327) (-1601) (-2433) (-1031) (-479) (-4160)) (f7 0 (-3797) 0 (-266) (-983) (-4290) 0)
private def a0 : Fin 7 → ℤ := f7 (-4019) (-3992) (-3928) (-3742) (-3945) (-3994) (-3903)
private def a1 : Fin 7 → ℤ := f7 (-1373) (-1309) (-1117) (-797) (-349) 0 28
private def a2 : Fin 7 → ℤ := f7 3992 4019 4083 4275 4595 4944 5392
private def b0 : Fin 7 → ℤ := f7 640 320 128 64 0 (-64) (-278)
private def b1 : Fin 7 → ℤ := f7 64 0 (-320) (-534) (-726) (-790) (-854)
private def b2 : Fin 7 → ℤ := f7 918 598 384 192 128 64 0
private def a3 : Fin 7 → ℤ := f7 (-1303) (-1461) 18 (-116) 0 0 116
private def a4 : Fin 7 → ℤ := f7 (-99) (-3) 18 (-116) 0 0 116
private def a5 : Fin 7 → ℤ := f7 220 92 0 74 (-18) 78 227
private def a6 : Fin 7 → ℤ := f7 244 153 25 99 7 135 251
private def b3 : Fin 7 → ℤ := f7 222 (-621) 166 56 144 0 88
private def b4 : Fin 7 → ℤ := f7 (-463) (-77) (-23) (-133) (-45) (-189) (-101)
private def b5 : Fin 7 → ℤ := f7 (-3714) (-3983) (-4111) (-4066) (-4167) (-4039) (-4093)
private def b6 : Fin 7 → ℤ := f7 4111 3842 3714 3759 3658 3786 3977
private def a7 : Fin 7 → ℤ := f7 17285 15172 13252 12026 11185 10801 10608
private def a8 : Fin 7 → ℤ := f7 74 193 1 0 (-1) 191 190
private def a9 : Fin 7 → ℤ := f7 (-1077) (-958) (-1150) (-1151) (-1505) (-960) (-961)
private def a10 : Fin 7 → ℤ := f7 768 960 768 767 766 885 957
private def b7 : Fin 7 → ℤ := f7 0 101 503 1339 2592 4512 6532
private def b8 : Fin 7 → ℤ := f7 389 265 91 0 (-91) 101 10
private def b9 : Fin 7 → ℤ := f7 115 (-10) (-183) (-274) (-365) (-173) (-265)
private def b10 : Fin 7 → ℤ := f7 173 0 (-125) (-216) (-307) (-115) (-307)
private def a11 : Fin 7 → ℤ := f7 (-5843) (-5955) (-6066) (-6382) (-6525) (-5933) (-6044)
private def a12 : Fin 7 → ℤ := f7 6395 6284 6173 5825 5713 6306 6163
private def a13 : Fin 7 → ℤ := f7 136 (-228) 0 (-50) (-9) (-223) (-351)
private def a14 : Fin 7 → ℤ := f7 0 (-214) (-342) (-351) (-351) (-360) (-574)
private def b11 : Fin 7 → ℤ := f7 364 454 572 620 10 128 246
private def b12 : Fin 7 → ℤ := f7 (-118) 0 (-609) (-562) (-472) (-354) (-236)
private def b13 : Fin 7 → ℤ := f7 (-20522) (-20650) (-20522) (-20158) (-20344) (-20472) (-20286)
private def b14 : Fin 7 → ℤ := f7 20158 20286 20158 20030 20158 20522 20394
private def a15 : Fin 7 → ℤ := f7 0 (-4) (-9) (-13) (-18) (-22) (-27)
private def a16 : Fin 7 → ℤ := f7 (-2230) 22 18 13 9 4 0
private def a17 : Fin 7 → ℤ := f7 9 4 0 (-4) (-13) (-13) (-18)
private def a18 : Fin 7 → ℤ := f7 0 (-4) (-9) (-784) (-25) (-22) (-27)
private def a19 : Fin 7 → ℤ := f7 13 9 4 0 (-4) (-9) (-13)
private def a20 : Fin 7 → ℤ := f7 (-4) 9 4 0 (-4) (-9) (-2118)
private def b15 : Fin 7 → ℤ := f7 (-7284) (-7284) (-7284) (-7284) (-7284) (-7284) (-7284)
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 (-1017) 0 0 0 (-606) 0
private def b18 : Fin 7 → ℤ := f7 (-1889) (-1889) (-1891) (-1889) (-2018) (-2465) (-1889)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 (-555) (-558) (-557) (-559) (-561) (-558) (-561)
private def a22 : Fin 7 → ℤ := f7 (-1) (-5) (-6) (-6) (-8) (-5) (-449)
private def a23 : Fin 7 → ℤ := f7 (-10367) (-10369) (-10367) (-10369) (-10371) (-10369) (-10371)
private def a24 : Fin 7 → ℤ := f7 10367 10369 10367 10365 10367 10365 10363
private def a25 : Fin 7 → ℤ := f7 2 0 (-2) 0 (-2) (-4) (-2)
private def a26 : Fin 7 → ℤ := f7 0 2 4 2 0 2 (-4)
private def b21 : Fin 7 → ℤ := f7 (-835) 1 1 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 (-711) 1 1 1 0 0 0
private def b23 : Fin 7 → ℤ := f7 (-1) 0 1 1 2 2 1
private def b24 : Fin 7 → ℤ := f7 (-3) (-2) 1 1 2 3 4
private def b25 : Fin 7 → ℤ := f7 10351 10351 10352 10353 10354 10354 10355
private def b26 : Fin 7 → ℤ := f7 (-10360) (-10358) (-10357) (-10357) (-10356) (-10355) (-10357)
private def a27 : Fin 7 → ℤ := f7 (-134) (-685) 0 10 134 5 (-192)
private def a28 : Fin 7 → ℤ := f7 (-139) (-267) (-143) (-134) (-320) 0 124
private def a29 : Fin 7 → ℤ := f7 (-2606) (-36) 13 (-36) 0 (-54) (-104)
private def a30 : Fin 7 → ℤ := f7 0 (-54) (-104) (-68) (-117) (-68) 116
private def b27 : Fin 7 → ℤ := f7 221 15 (-52) (-206) (-272) (-478) (-545)
private def b28 : Fin 7 → ℤ := f7 545 339 272 67 0 (-154) (-221)
private def b29 : Fin 7 → ℤ := f7 115 107 80 118 54 0 (-265)
private def b30 : Fin 7 → ℤ := f7 265 0 (-54) (-118) (-182) (-152) (-115)
private def a31 : Fin 7 → ℤ := f7 1488 715 455 0 446 697 1158
private def a32 : Fin 7 → ℤ := f7 330 69 (-703) (-1158) (-712) (-460) 0
private def a33 : Fin 7 → ℤ := f7 (-221) (-993) (-1557) (-1818) (-1566) (-802) (-551)
private def a34 : Fin 7 → ℤ := f7 (-13) (-18) (-22) (-27) (-31) (-36) (-40)
private def a35 : Fin 7 → ℤ := f7 18 13 9 4 0 (-4) (-9)
private def a36 : Fin 7 → ℤ := f7 (-27) (-31) (-36) (-40) (-45) (-49) (-54)
private def a37 : Fin 7 → ℤ := f7 13 9 4 0 (-4) (-9) (-13)
private def a38 : Fin 7 → ℤ := f7 (-423) (-755) (-432) (-436) (-441) (-734) (-450)
private def a39 : Fin 7 → ℤ := f7 539 534 530 516 388 516 512
private def b31 : Fin 7 → ℤ := f7 1211 360 0 (-258) (-84) 554 720
private def b32 : Fin 7 → ℤ := f7 (-28) (-359) (-1158) (-1497) (-1323) (-638) 0
private def b33 : Fin 7 → ℤ := f7 (-403) (-683) (-1533) (-1872) (-1698) (-1061) (-375)
private def b34 : Fin 7 → ℤ := f7 165 83 0 (-83) (-165) (-248) (-330)
private def b35 : Fin 7 → ℤ := f7 165 83 0 (-83) (-165) (-248) (-330)
private def b36 : Fin 7 → ℤ := f7 17315 17232 17149 17067 16984 16902 16819
private def b37 : Fin 7 → ℤ := f7 (-14506) (-14588) (-14671) (-14754) (-14836) (-14919) (-15001)
private def b38 : Fin 7 → ℤ := f7 (-11715) (-11798) (-11880) (-11999) (-12046) (-12128) (-12211)
private def b39 : Fin 7 → ℤ := f7 10724 10641 10558 10476 10393 10311 10228
private def a40 : Fin 7 → ℤ := f7 25 60 0 (-12) 0 58 (-3034)
private def a41 : Fin 7 → ℤ := f7 (-138) 72 12 0 35 70 (-22)
private def a42 : Fin 7 → ℤ := f7 (-124) 2 (-10) (-70) (-35) 0 (-12)
private def b40 : Fin 7 → ℤ := f7 196 0 (-42) (-62) (-257) (-164) (-3264)
private def b41 : Fin 7 → ℤ := f7 (-7016) (-7036) (-7078) (-7273) (-7293) (-7200) (-7476)
private def b42 : Fin 7 → ℤ := f7 196 0 (-130) (-62) (-257) (-164) (-184)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a34 (xIdx s) + b34 (yIdx s)
  | 5 => a0 (xIdx s) + b0 (yIdx s)
  | 6 => a16 (xIdx s) + a23 (xIdx s) + b16 (yIdx s) + b23 (yIdx s)
  | 7 => a5 (xIdx s) + b5 (yIdx s)
  | 8 => a8 (xIdx s) + b8 (yIdx s)
  | 9 => a13 (xIdx s) + a35 (xIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 10 => a29 (xIdx s) + b29 (yIdx s)
  | 12 => a40 (xIdx s) + b40 (yIdx s)
  | 13 => m0 s + a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 14 => a31 (xIdx s) + b31 (yIdx s)
  | 15 => m2 s + a3 (xIdx s) + b3 (yIdx s)
  | 16 => m4 s
  | 17 => a1 (xIdx s) + a7 (xIdx s) + b1 (yIdx s) + b7 (yIdx s)
  | 18 => m6 s
  | 19 => m8 s + a11 (xIdx s) + a36 (xIdx s) + b11 (yIdx s) + b36 (yIdx s)
  | 20 => m10 s + a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 21 => m11 s + a27 (xIdx s) + b27 (yIdx s)
  | 22 => m13 s
  | 24 => a37 (xIdx s) + b37 (yIdx s)
  | 25 => a41 (xIdx s) + b41 (yIdx s)
  | 26 => a9 (xIdx s) + b9 (yIdx s)
  | 27 => m1 s + a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 29 => a2 (xIdx s) + a14 (xIdx s) + a32 (xIdx s) + b2 (yIdx s) + b14 (yIdx s) + b32 (yIdx s)
  | 31 => m3 s + a4 (xIdx s) + b4 (yIdx s)
  | 32 => a30 (xIdx s) + b30 (yIdx s)
  | 33 => m5 s
  | 34 => a19 (xIdx s) + a25 (xIdx s) + a38 (xIdx s) + b19 (yIdx s) + b25 (yIdx s) + b38 (yIdx s)
  | 37 => m7 s
  | 38 => a42 (xIdx s) + b42 (yIdx s)
  | 39 => m9 s + a6 (xIdx s) + a12 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b12 (yIdx s) + b39 (yIdx s)
  | 43 => m12 s + a28 (xIdx s) + b28 (yIdx s)
  | 44 => a10 (xIdx s) + a33 (xIdx s) + b10 (yIdx s) + b33 (yIdx s)
  | 45 => m14 s
  | 48 => a20 (xIdx s) + a26 (xIdx s) + b20 (yIdx s) + b26 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 44 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then R s == 52 else true) && (if i.val == 39 then R s == 52 && s.val != 41 && s.val != 47 else true) && (if i.val == 19 then R s == 52 else true) && (if i.val == 44 then R s == 52 else true) && (if i.val == 17 then s.val == 35 || s.val == 43 || s.val == 28 || s.val == 44 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 47 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 9397 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 53 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 21474 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 2 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 58 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m10 s0 - 96 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 65 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (17, a1, 0, fun _ => 0), (29, a2, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a3, (-6), fun _ => 0), (31, a4, 0, fun s => 10 * s ^ 2), (7, a5, 6, fun _ => 0), (39, a6, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 336 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, a7, (-6), fun s => 48 * s ^ 2), (8, a8, 0, fun _ => 0), (26, a9, 0, fun _ => 0), (44, a10, 0, fun s => 48 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 10608 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a11, 0, fun _ => 0), (39, a12, 0, fun s => 25 * s ^ 2), (9, a13, 0, fun _ => 0), (29, a14, 0, fun s => 32 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a15, 6, fun _ => 0), (6, a16, 0, fun _ => 0), (13, a17, 0, fun _ => 0), (27, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 1 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -2 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 6, fun _ => 0), (27, a22, 0, fun _ => 0), (6, a23, 0, fun _ => 0), (20, a24, 0, fun _ => 0), (34, a25, 0, fun _ => 0), (48, a26, 0, fun _ => 0)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -548 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a27, 0, fun _ => 0), (43, a28, 0, fun s => 14 * s ^ 2), (10, a29, 0, fun _ => 0), (32, a30, 0, fun s => 80 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -100 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a31, 0, fun _ => 0), (29, a32, 0, fun _ => 0), (44, a33, 0, fun s => 64 * s ^ 2), (4, a34, 0, fun _ => 0), (9, a35, 0, fun _ => 0), (19, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun _ => 0), (39, a39, 0, fun s => 32 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 3 := by decide +kernel
private def sx8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a40, 0, fun _ => 0), (25, a41, 0, fun _ => 0), (38, a42, 0, fun s => 96 * s ^ 2)]
private lemma dpX_8_ok : getL (dpList sx8 0 1) 0 ≤ 60 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-2), fun _ => 0), (17, b1, 0, fun _ => 0), (29, b2, 0, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 64 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b3, (-6), fun _ => 0), (31, b4, 0, fun s => 10 * s ^ 2), (7, b5, 6, fun _ => 0), (39, b6, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 24 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, b7, 6, fun s => 48 * s ^ 2), (8, b8, 0, fun _ => 0), (26, b9, 0, fun _ => 0), (44, b10, 0, fun s => 48 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -91 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b11, 0, fun _ => 0), (39, b12, 0, fun s => 61 * s ^ 2), (9, b13, 0, fun _ => 0), (29, b14, 0, fun s => 32 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 8 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b15, (-6), fun _ => 0), (6, b16, 0, fun _ => 0), (13, b17, 0, fun _ => 0), (27, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -9173 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-6), fun _ => 0), (27, b22, 0, fun _ => 0), (6, b23, 0, fun _ => 0), (20, b24, 0, fun _ => 0), (34, b25, 0, fun _ => 0), (48, b26, 0, fun _ => 0)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 8 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b27, 0, fun _ => 0), (43, b28, 0, fun s => 14 * s ^ 2), (10, b29, 0, fun _ => 0), (32, b30, 0, fun s => 80 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 15 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b31, 0, fun _ => 0), (29, b32, 0, fun _ => 0), (44, b33, 0, fun s => 64 * s ^ 2), (4, b34, 0, fun _ => 0), (9, b35, 0, fun _ => 0), (19, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun _ => 0), (39, b39, 0, fun s => 32 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 2 := by decide +kernel
private def sy8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b40, 0, fun _ => 0), (25, b41, 0, fun _ => 0), (38, b42, 0, fun s => 96 * s ^ 2)]
private lemma dpY_8_ok : getL (dpList sy8 0 1) 0 ≤ -7261 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 324029 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1481715 := by decide +kernel
theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 44) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : R (q 19) = 52) (hR44 : R (q 44) = 52) (h39n1 : q 39 ≠ 41) (h39n2 : q 39 ≠ 47) (h17 : q 17 = 35 ∨ q 17 = 43 ∨ q 17 = 28 ∨ q 17 = 44) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 29
      · subst hi; simp [hR29]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then R (q i) == 52 && (q i).val != 41 && (q i).val != 47 else true) = true := by
      by_cases hi : i = 39
      · subst hi
        have hn1 : ((q 39).val != 41) = true := bne_iff_ne.mpr (fun e => h39n1 (Fin.ext e))
        have hn2 : ((q 39).val != 47) = true := bne_iff_ne.mpr (fun e => h39n2 (Fin.ext e))
        simp [hR39, hn1, hn2]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 17 then (q i).val == 35 || (q i).val == 43 || (q i).val == 28 || (q i).val == 44 else true) = true := by
      by_cases hi : i = 17
      · subst hi; rcases h17 with h | h | h | h <;> simp [h]
      · have : (i.val == 17) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h6 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    unfold okP
    simp only [h1, h2, h3, h4, h5, h6, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1805744 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_14 : (m0 (q 13) + m1 (q 27)) - 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 9397 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m2 (q 15) + m3 (q 31)) - 53 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 21474 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m4 (q 16) + m5 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m6 (q 18) + m7 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m8 (q 19) + m9 (q 39)) - 2 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 58 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m10 (q 20) - 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 65 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 0 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 17) + a2 (xq 29)) - (16 * Sx q 6 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx0 1 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq23, hq35, hq41, hq47, Xf_44, Xf_48, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a3 (xq 15) + a4 (xq 31) + a5 (xq 7) + a6 (xq 39)) - (10 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2) ≤ 336 := by
    convert chainVal_zero_le_dpList xq sx1 336 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_2 : (a7 (xq 17) + a8 (xq 8) + a9 (xq 26) + a10 (xq 44)) - (48 * Sx q 18 ^ 2 + 48 * Sx q 9 ^ 2) ≤ 10608 := by
    convert chainVal_zero_le_dpList xq sx2 10608 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_18, Sx_9, hq35, Xf_6]; ring
  have hcx_3 : (a11 (xq 19) + a12 (xq 39) + a13 (xq 9) + a14 (xq 29)) - (25 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_4 : (a15 (xq 20) + a16 (xq 6) + a17 (xq 13) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) - (1 * Sx q 7 ^ 2) ≤ -2 := by
    convert chainVal_zero_le_dpList xq sx4 (-2) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a21 (xq 13) + a22 (xq 27) + a23 (xq 6) + a24 (xq 20) + a25 (xq 34) + a26 (xq 48)) - (0) ≤ -548 := by
    convert chainVal_zero_le_dpList xq sx5 (-548) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq]; ring
  have hcx_6 : (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) - (14 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2) ≤ -100 := by
    convert chainVal_zero_le_dpList xq sx6 (-100) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_7 : (a31 (xq 14) + a32 (xq 29) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx7 3 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_8 : (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 60 := by
    convert chainVal_zero_le_dpList xq sx8 60 dpX_8_ok using 1
    simp only [sx8, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 17) + b2 (yq 29)) - (16 * Sy q 6 ^ 2) ≤ 64 := by
    convert chainVal_zero_le_dpList yq sy0 64 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq23, hq35, hq41, hq47, Yf_44, Yf_48, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b3 (yq 15) + b4 (yq 31) + b5 (yq 7) + b6 (yq 39)) - (10 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2) ≤ 24 := by
    convert chainVal_zero_le_dpList yq sy1 24 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_2 : (b7 (yq 17) + b8 (yq 8) + b9 (yq 26) + b10 (yq 44)) - (48 * Sy q 18 ^ 2 + 48 * Sy q 9 ^ 2) ≤ -91 := by
    convert chainVal_zero_le_dpList yq sy2 (-91) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_18, Sy_9, hq35, Yf_6]; ring
  have hcy_3 : (b11 (yq 19) + b12 (yq 39) + b13 (yq 9) + b14 (yq 29)) - (61 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy3 8 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_4 : (b15 (yq 20) + b16 (yq 6) + b17 (yq 13) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ -9173 := by
    convert chainVal_zero_le_dpList yq sy4 (-9173) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b21 (yq 13) + b22 (yq 27) + b23 (yq 6) + b24 (yq 20) + b25 (yq 34) + b26 (yq 48)) - (0) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy5 8 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq]; ring
  have hcy_6 : (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) - (14 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList yq sy6 15 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_7 : (b31 (yq 14) + b32 (yq 29) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy7 2 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_8 : (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -7261 := by
    convert chainVal_zero_le_dpList yq sy8 (-7261) dpY_8_ok using 1
    simp only [sy8, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 64 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_44, Xf_48, Xf_6, Xf_0, Yf_44, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 13) + m1 (q 27)) + (m2 (q 15) + m3 (q 31)) + (m4 (q 16) + m5 (q 33)) + (m6 (q 18) + m7 (q 37)) + (m8 (q 19) + m9 (q 39)) + (m10 (q 20)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 17) + a2 (xq 29)) + (a3 (xq 15) + a4 (xq 31) + a5 (xq 7) + a6 (xq 39)) + (a7 (xq 17) + a8 (xq 8) + a9 (xq 26) + a10 (xq 44)) + (a11 (xq 19) + a12 (xq 39) + a13 (xq 9) + a14 (xq 29)) + (a15 (xq 20) + a16 (xq 6) + a17 (xq 13) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 27) + a23 (xq 6) + a24 (xq 20) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) + (a31 (xq 14) + a32 (xq 29) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) + (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) + (b0 (yq 5) + b1 (yq 17) + b2 (yq 29)) + (b3 (yq 15) + b4 (yq 31) + b5 (yq 7) + b6 (yq 39)) + (b7 (yq 17) + b8 (yq 8) + b9 (yq 26) + b10 (yq 44)) + (b11 (yq 19) + b12 (yq 39) + b13 (yq 9) + b14 (yq 29)) + (b15 (yq 20) + b16 (yq 6) + b17 (yq 13) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 27) + b23 (yq 6) + b24 (yq 20) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) + (b31 (yq 14) + b32 (yq 29) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) + (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a34 (xq 4) + b34 (yq 4)) + (a0 (xq 5) + b0 (yq 5)) + (a16 (xq 6) + a23 (xq 6) + b16 (yq 6) + b23 (yq 6)) + (a5 (xq 7) + b5 (yq 7)) + (a8 (xq 8) + b8 (yq 8)) + (a13 (xq 9) + a35 (xq 9) + b13 (yq 9) + b35 (yq 9)) + (a29 (xq 10) + b29 (yq 10)) + 0 + (a40 (xq 12) + b40 (yq 12)) + (m0 (q 13) + a17 (xq 13) + a21 (xq 13) + b17 (yq 13) + b21 (yq 13)) + (a31 (xq 14) + b31 (yq 14)) + (m2 (q 15) + a3 (xq 15) + b3 (yq 15)) + (m4 (q 16)) + (a1 (xq 17) + a7 (xq 17) + b1 (yq 17) + b7 (yq 17)) + (m6 (q 18)) + (m8 (q 19) + a11 (xq 19) + a36 (xq 19) + b11 (yq 19) + b36 (yq 19)) + (m10 (q 20) + a15 (xq 20) + a24 (xq 20) + b15 (yq 20) + b24 (yq 20)) + (m11 (q 21) + a27 (xq 21) + b27 (yq 21)) + (m13 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a41 (xq 25) + b41 (yq 25)) + (a9 (xq 26) + b9 (yq 26)) + (m1 (q 27) + a18 (xq 27) + a22 (xq 27) + b18 (yq 27) + b22 (yq 27)) + 0 + (a2 (xq 29) + a14 (xq 29) + a32 (xq 29) + b2 (yq 29) + b14 (yq 29) + b32 (yq 29)) + 0 + (m3 (q 31) + a4 (xq 31) + b4 (yq 31)) + (a30 (xq 32) + b30 (yq 32)) + (m5 (q 33)) + (a19 (xq 34) + a25 (xq 34) + a38 (xq 34) + b19 (yq 34) + b25 (yq 34) + b38 (yq 34)) + 0 + 0 + (m7 (q 37)) + (a42 (xq 38) + b42 (yq 38)) + (m9 (q 39) + a6 (xq 39) + a12 (xq 39) + a39 (xq 39) + b6 (yq 39) + b12 (yq 39) + b39 (yq 39)) + 0 + 0 + 0 + (m12 (q 43) + a28 (xq 43) + b28 (yq 43)) + (a10 (xq 44) + a33 (xq 44) + b10 (yq 44) + b33 (yq 44)) + (m14 (q 45)) + 0 + 0 + (a20 (xq 48) + a26 (xq 48) + b20 (yq 48) + b26 (yq 48)) = _; abel
  have hbud : (47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 53 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 2 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 96 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 65 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 6 ^ 2 + 10 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 48 * Sx q 18 ^ 2 + 48 * Sx q 9 ^ 2 + 25 * Sx q 20 ^ 2 + 32 * Sx q 10 ^ 2 + 1 * Sx q 7 ^ 2 + 14 * Sx q 22 ^ 2 + 80 * Sx q 11 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 6 ^ 2 + 10 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 48 * Sy q 18 ^ 2 + 48 * Sy q 9 ^ 2 + 61 * Sy q 20 ^ 2 + 32 * Sy q 10 ^ 2 + 14 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 512 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_14, h2d_16, h2d_17, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-9619) (-8851) (-8595) (-7464) 0 (-4469) 1) (f7 (-4506) 0 0 1 33488 1 1) (f7 1 (-1332) (-8488) 0 (-8362) 1 0) (f7 1 (-8202) 57888 (-8489) (-11414) 0 0) (f7 (-9619) 1 (-9619) (-6567) (-12637) (-7080) 0) (f7 58464 (-9619) (-6566) 1 0 (-9619) 59040) (f7 (-9619) 1 1 (-5126) (-9619) 64800 (-7944))
private def V : Fin 49 → ℤ := f49 (f7 0 31266 24018 22018 24041 31470 0) (f7 31165 20168 15224 13779 15224 20192 31470) (f7 23995 15224 11187 10403 11187 15224 24102) (f7 21974 13779 10403 9619 10403 13803 22149) (f7 24032 15224 11187 10403 11187 15224 24102) (f7 0 20168 15224 13779 15224 20192 31350) (f7 0 31075 24126 21998 24126 31280 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-170) 180 84 180 (-108) 0) (f7 768 288 (-1666) (-96) 0 180 192) (f7 672 192 (-96) (-5325) (-96) 0 96) (f7 768 288 0 (-96) (-192) (-96) (-78)) (f7 1056 576 288 (-5325) (-96) 0 96) (f7 0 1056 576 288 192 288 384) (f7 0 1536 1056 768 672 768 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 288 0 (-96) 0 96 0) (f7 389 192 (-96) (-192) (-180) 0 96) (f7 576 96 (-7265) (-288) (-276) (-180) (-84)) (f7 672 192 (-8993) (-192) (-180) (-276) (-180)) (f7 960 480 192 (-8577) (-7242) (-3754) (-84)) (f7 0 960 672 492 204 108 204) (f7 0 1632 (-108) 972 684 588 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 780 1385 1066 959 876 0) (f7 70 1172 852 533 426 343 449) (f7 1172 639 320 (-6966) 107 23 130) (f7 23 (-3296) (-6966) (-8416) 0 (-83) 23) (f7 746 213 (-107) (-213) (-107) (-2292) 130) (f7 0 (-405) 0 (-107) 0 320 426) (f7 0 202 107 0 107 213 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 7243 6710 6391 6284 6391 0) (f7 7030 6497 2966 5858 5751 5858 5965) (f7 6497 5965 0 5538 0 3008 5645) (f7 6178 5645 (-1451) (-2901) 5325 5432 5538) (f7 5716 3008 0 5112 0 5325 5645) (f7 0 5419 5325 5219 5325 5645 5751) (f7 0 5941 5622 5515 5622 5538 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 (-5930) (-512) (-1866) (-512) (-768) 0) (f7 (-5829) (-1312) (-256) (-21) (-256) (-1335) (-256)) (f7 0 (-256) 0 (-619) 0 (-256) 0) (f7 (-1822) 0 (-619) (-1131) (-619) (-130) (-1996)) (f7 (-512) (-256) (-107) 235 (-107) (-256) (-2654)) (f7 0 (-512) (-256) (-21) (-256) (-1335) (-6014)) (f7 0 (-768) (-2677) (-256) 0 (-256) 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 (-2346) (-138) 182 512 768 0) (f7 768 512 256 21 256 512 768) (f7 512 256 (-747) (-1643) (-747) 256 (-222)) (f7 226 21 (-1643) (-2539) (-1643) (-2) 52) (f7 0 256 0 (-1643) (-747) 256 (-222)) (f7 0 512 256 21 256 329 (-2430)) (f7 0 768 512 203 512 (-2359) 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 3552 3840 4320 4992 5856 0) (f7 2400 2496 2784 3264 3936 4800 5856) (f7 1536 1632 1920 2400 3072 3936 4992) (f7 864 960 1248 1728 2400 3264 4320) (f7 384 480 768 1248 1920 2784 3840) (f7 0 192 480 960 1632 2496 3552) (f7 0 96 384 864 1536 2400 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-5223) (-350) (-265) 23 (-62) 0) (f7 (-39) (-926) (-62) 23 (-62) (-949) (-5428)) (f7 96 (-62) (-105) (-681) 226 (-62) (-2140)) (f7 (-1372) 23 (-681) (-1257) (-681) 0 (-288)) (f7 96 (-62) 226 (-681) 226 (-62) (-350)) (f7 0 (-926) (-62) 44 (-62) (-949) (-5308)) (f7 0 (-5033) (-2163) (-244) (-2163) (-62) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 62 (-12) 244 350 (-2232) 0) (f7 638 350 62 (-237) 62 350 (-2232)) (f7 350 62 (-1133) (-2093) (-1133) 62 (-96)) (f7 288 0 (-2093) (-3053) (-2093) (-260) 114) (f7 (-25) 62 (-1133) (-2093) (-1133) 62 (-96)) (f7 0 350 62 (-23) 62 327 39) (f7 0 (-1837) (-119) 265 350 (-2041) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-2216) (-897) (-1161) (-1319) (-1372) 0) (f7 0 (-475) (-844) (-1108) (-1266) (-1319) (-1266)) (f7 (-369) (-317) (-686) (-950) (-1108) (-1161) (-1108)) (f7 (-633) (-580) (-528) (-686) (-844) (-897) (-844)) (f7 (-791) (-739) (-686) (-528) (-475) (-528) (-475)) (f7 0 (-791) (-739) (-580) (-317) (-158) 0) (f7 0 (-739) (-686) (-528) (-264) 106 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 (-106) (-53) 106 369 739 0) (f7 0 (-53) 0 158 422 791 844) (f7 53 106 158 317 580 528 475) (f7 211 264 422 580 422 264 211) (f7 475 528 686 528 264 106 53) (f7 0 897 844 475 211 53 0) (f7 0 1372 897 528 264 106 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-122) 0 (-96) 27 (-96) 0) (f7 (-122) 0 (-1775) (-2467) (-1725) 27 149) (f7 0 (-122) 0 122 0 122 96) (f7 122 0 (-5585) 0 (-5535) 0 (-26)) (f7 0 122 0 (-122) 0 (-122) 0) (f7 0 0 (-122) (-2606) (-122) 0 (-122)) (f7 0 (-122) (-244) (-122) 0 (-122) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 9228 9106 8522 9350 9228 0) (f7 9228 9106 9228 9350 9228 9106 9228) (f7 9106 9228 9106 9228 9106 5297 9106) (f7 9132 9106 9228 (-1659) 9228 9106 8984) (f7 9010 8984 9106 0 2067 9228 9106) (f7 0 9079 9202 9106 9228 9106 9228) (f7 0 9202 9079 9202 9106 9228 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-263) 89 23 66 (-3924) 0) (f7 (-286) 66 441 375 418 66 (-3924)) (f7 (-912) 418 (-9) 727 (-9) 418 (-1020)) (f7 (-380) 375 727 375 727 352 0) (f7 66 418 375 (-713) (-9) 418 148) (f7 0 (-62) 418 375 418 66 (-204)) (f7 0 (-3529) 66 23 (-1043) 418 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-418) (-66) (-23) (-66) 286 0) (f7 204 (-66) (-738) (-375) (-418) (-66) 286) (f7 (-148) (-738) (-2317) (-23) (-375) (-738) (-256)) (f7 0 (-1165) (-3405) (-4493) (-3405) (-375) (-23)) (f7 (-66) (-738) (-2317) (-727) (-2317) (-738) (-256)) (f7 0 (-66) (-418) (-375) (-738) (-89) 286) (f7 0 286 (-279) (-23) (-279) 263 0)
private def a0 : Fin 7 → ℤ := f7 (-29) (-11) (-18) 0 (-18) (-11) (-8)
private def a1 : Fin 7 → ℤ := f7 (-317) (-299) (-267) (-171) (-11) (-18) 0
private def a2 : Fin 7 → ℤ := f7 11 29 22 39 71 167 327
private def b0 : Fin 7 → ℤ := f7 384 160 0 (-96) (-183) (-223) (-255)
private def b1 : Fin 7 → ℤ := f7 127 (-97) 0 (-224) (-384) (-480) (-512)
private def b2 : Fin 7 → ℤ := f7 927 703 543 447 415 320 288
private def a3 : Fin 7 → ℤ := f7 (-768) (-43) 0 (-85) 0 (-85) 0
private def a4 : Fin 7 → ℤ := f7 (-642) (-107) (-64) (-149) (-64) (-459) (-64)
private def a5 : Fin 7 → ℤ := f7 20 (-44) (-108) (-44) (-108) (-44) 64
private def a6 : Fin 7 → ℤ := f7 108 44 (-20) 44 (-20) 44 151
private def b3 : Fin 7 → ℤ := f7 301 215 301 215 301 0 301
private def b4 : Fin 7 → ℤ := f7 85 0 85 0 85 0 85
private def b5 : Fin 7 → ℤ := f7 0 (-130) (-172) (-108) (-172) (-153) (-89)
private def b6 : Fin 7 → ℤ := f7 172 64 (-128) (-192) (-128) 64 172
private def a7 : Fin 7 → ℤ := f7 (-64) (-32) (-128) (-96) (-64) (-32) 0
private def a8 : Fin 7 → ℤ := f7 32 64 (-217) 0 32 64 96
private def a9 : Fin 7 → ℤ := f7 64 96 0 32 64 96 128
private def a10 : Fin 7 → ℤ := f7 (-64) (-32) (-320) (-416) (-320) (-32) 0
private def b7 : Fin 7 → ℤ := f7 1612 1534 1570 1493 1415 1511 1434
private def b8 : Fin 7 → ℤ := f7 (-5990) (-6024) (-6290) (-6066) (-6313) (-6048) (-6125)
private def b9 : Fin 7 → ℤ := f7 (-6022) (-6056) (-6134) (-6098) (-6176) (-6080) (-6157)
private def b10 : Fin 7 → ℤ := f7 6157 6080 5792 5696 5792 6056 6022
private def a11 : Fin 7 → ℤ := f7 1385 1270 (-1301) (-989) (-527) 86 98
private def a12 : Fin 7 → ℤ := f7 (-11) 0 (-2741) (-2730) (-2417) (-1955) (-1342)
private def a13 : Fin 7 → ℤ := f7 (-43) (-50) 14 42 (-22) (-86) (-150)
private def a14 : Fin 7 → ℤ := f7 64 0 (-192) (-256) (-192) (-37) (-185)
private def b11 : Fin 7 → ℤ := f7 1794 3763 2082 1940 2346 2761 2825
private def b12 : Fin 7 → ℤ := f7 4326 4391 2503 2567 2973 3388 3246
private def b13 : Fin 7 → ℤ := f7 (-16441) (-16496) (-16384) (-16245) (-16361) (-16473) (-16443)
private def b14 : Fin 7 → ℤ := f7 9007 9168 9104 9093 9157 9297 9290
private def a15 : Fin 7 → ℤ := f7 0 192 768 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 (-970) 0 0 (-11) 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 (-2587) (-4699) (-6427) (-7568) (-8263) (-8636) (-8828)
private def b16 : Fin 7 → ℤ := f7 (-203) (-203) (-203) (-203) (-203) (-203) (-203)
private def b17 : Fin 7 → ℤ := f7 (-3387) (-3432) (-2918) (-2950) (-2942) (-3348) (-2918)
private def b18 : Fin 7 → ℤ := f7 2918 2918 2918 2502 2895 2906 2918
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-7742) (-7742) (-7742) (-7742) (-7742) (-7742) (-8691)
private def a24 : Fin 7 → ℤ := f7 7742 7742 7742 7742 7742 7742 7742
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 0 0 0 (-11) 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 (-1816) (-1816) (-1816) (-1816) (-1816) (-1816) (-1816)
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 0 0 0 (-11) 0 0 0
private def a27 : Fin 7 → ℤ := f7 7879 7807 7899 7926 7995 7947 8016
private def a28 : Fin 7 → ℤ := f7 (-8020) (-8068) (-7999) (-8048) (-7979) (-7952) (-7860)
private def a29 : Fin 7 → ℤ := f7 (-1138) (-19) 18 0 2 (-19) (-129)
private def a30 : Fin 7 → ℤ := f7 110 0 (-37) (-19) (-37) 0 130
private def b27 : Fin 7 → ℤ := f7 (-10516) (-10608) (-10617) (-10608) (-10666) (-10759) (-10818)
private def b28 : Fin 7 → ℤ := f7 331 239 180 87 (-252) 38 29
private def b29 : Fin 7 → ℤ := f7 (-8357) (-8083) (-8085) (-8064) (-8085) (-8107) (-8237)
private def b30 : Fin 7 → ℤ := f7 8107 7976 7870 7934 7913 7934 7932
private def a31 : Fin 7 → ℤ := f7 (-1784) (-2144) (-2296) (-2532) (-2296) (-2126) (-1869)
private def a32 : Fin 7 → ℤ := f7 0 (-153) (-512) (-665) (-512) (-135) 123
private def a33 : Fin 7 → ℤ := f7 (-1891) (-2043) (-2403) (-2555) (-2403) (-2145) (-1768)
private def a34 : Fin 7 → ℤ := f7 (-9540) (-8235) (-8242) (-8235) (-8242) (-8235) (-8242)
private def a35 : Fin 7 → ℤ := f7 12421 12414 12421 12414 12421 12414 12421
private def a36 : Fin 7 → ℤ := f7 7 (-37) 7 0 7 0 7
private def a37 : Fin 7 → ℤ := f7 (-7) 0 (-7) 0 (-7) 0 (-7)
private def a38 : Fin 7 → ℤ := f7 7 0 7 0 7 0 7
private def a39 : Fin 7 → ℤ := f7 0 (-7) 0 (-7) 0 (-7) 0
private def b31 : Fin 7 → ℤ := f7 861 466 326 175 303 0 754
private def b32 : Fin 7 → ℤ := f7 0 (-236) (-535) (-675) (-558) (-186) 52
private def b33 : Fin 7 → ℤ := f7 321 181 (-214) (-354) (-238) 0 372
private def b34 : Fin 7 → ℤ := f7 (-1499) (-81) (-93) (-104) (-116) (-127) (-1516)
private def b35 : Fin 7 → ℤ := f7 12 0 (-12) (-23) (-35) (-46) (-58)
private def b36 : Fin 7 → ℤ := f7 127 116 (-287) (-298) (-7318) 69 58
private def b37 : Fin 7 → ℤ := f7 185 174 162 150 139 127 116
private def b38 : Fin 7 → ℤ := f7 (-3682) (-3693) (-3705) (-3716) (-3728) (-3740) (-3751)
private def b39 : Fin 7 → ℤ := f7 3612 3601 3589 3554 3490 3554 3543
private def a40 : Fin 7 → ℤ := f7 (-1432) 6 (-49) 0 (-49) 6 (-29)
private def a41 : Fin 7 → ℤ := f7 5137 5192 4976 5186 5137 5192 5157
private def a42 : Fin 7 → ℤ := f7 (-5157) (-5192) (-5164) (-5199) (-5143) (-5192) (-5143)
private def b40 : Fin 7 → ℤ := f7 (-9734) (-8339) (-8343) (-8346) (-8418) (-8363) (-8391)
private def b41 : Fin 7 → ℤ := f7 10 6 3 (-44) (-72) (-17) (-224)
private def b42 : Fin 7 → ℤ := f7 72 0 (-3) (-6) (-164) (-23) (-102)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a34 (xIdx s) + b34 (yIdx s)
  | 5 => a0 (xIdx s) + b0 (yIdx s)
  | 6 => a16 (xIdx s) + a23 (xIdx s) + b16 (yIdx s) + b23 (yIdx s)
  | 7 => a5 (xIdx s) + b5 (yIdx s)
  | 8 => a8 (xIdx s) + b8 (yIdx s)
  | 9 => a13 (xIdx s) + a35 (xIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 10 => a29 (xIdx s) + b29 (yIdx s)
  | 12 => a40 (xIdx s) + b40 (yIdx s)
  | 13 => m0 s + a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 14 => a31 (xIdx s) + b31 (yIdx s)
  | 15 => m2 s + a3 (xIdx s) + b3 (yIdx s)
  | 16 => m4 s
  | 17 => m6 s + a1 (xIdx s) + a7 (xIdx s) + b1 (yIdx s) + b7 (yIdx s)
  | 18 => m7 s
  | 19 => m9 s + a11 (xIdx s) + a36 (xIdx s) + b11 (yIdx s) + b36 (yIdx s)
  | 20 => a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 21 => m11 s + a27 (xIdx s) + b27 (yIdx s)
  | 22 => m13 s
  | 24 => a37 (xIdx s) + b37 (yIdx s)
  | 25 => a41 (xIdx s) + b41 (yIdx s)
  | 26 => a9 (xIdx s) + b9 (yIdx s)
  | 27 => m1 s + a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 29 => a2 (xIdx s) + a14 (xIdx s) + a32 (xIdx s) + b2 (yIdx s) + b14 (yIdx s) + b32 (yIdx s)
  | 31 => m3 s + a4 (xIdx s) + b4 (yIdx s)
  | 32 => a30 (xIdx s) + b30 (yIdx s)
  | 33 => m5 s
  | 34 => a19 (xIdx s) + a25 (xIdx s) + a38 (xIdx s) + b19 (yIdx s) + b25 (yIdx s) + b38 (yIdx s)
  | 37 => m8 s
  | 38 => a42 (xIdx s) + b42 (yIdx s)
  | 39 => m10 s + a6 (xIdx s) + a12 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b12 (yIdx s) + b39 (yIdx s)
  | 43 => m12 s + a28 (xIdx s) + b28 (yIdx s)
  | 44 => a10 (xIdx s) + a33 (xIdx s) + b10 (yIdx s) + b33 (yIdx s)
  | 45 => m14 s
  | 48 => a20 (xIdx s) + a26 (xIdx s) + b20 (yIdx s) + b26 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then R s == 52 else true) && (if i.val == 39 then R s == 52 && s.val != 41 && s.val != 47 else true) && (if i.val == 19 then R s == 52 else true) && (if i.val == 44 then R s == 52 else true) && (if i.val == 17 then s.val == 35 || s.val == 43 || s.val == 28 || s.val == 44 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 else true) && !(i.val == 17 && s.val == 43)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 24 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -96 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 26 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 5589 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_18_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 24 * ((-6 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 13 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 20 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 30 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 9111 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 4, fun _ => 0), (17, a1, 0, fun _ => 0), (29, a2, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a3, (-6), fun _ => 0), (31, a4, 0, fun s => 5 * s ^ 2), (7, a5, 6, fun _ => 0), (39, a6, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -72 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, a7, (-6), fun _ => 0), (8, a8, 0, fun _ => 0), (26, a9, 0, fun _ => 0), (44, a10, 0, fun s => 24 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 64 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a11, 0, fun _ => 0), (39, a12, 0, fun s => 18 * s ^ 2), (9, a13, 0, fun _ => 0), (29, a14, 0, fun s => 16 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 4 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a15, 6, fun s => 48 * s ^ 2), (6, a16, 0, fun _ => 0), (13, a17, 0, fun _ => 0), (27, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 6, fun _ => 0), (27, a22, 0, fun _ => 0), (6, a23, 0, fun _ => 0), (20, a24, 0, fun _ => 0), (34, a25, 0, fun _ => 0), (48, a26, 0, fun _ => 0)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a27, 0, fun _ => 0), (43, a28, 0, fun s => 9 * s ^ 2), (10, a29, 0, fun _ => 0), (32, a30, 0, fun s => 40 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 7 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a31, 0, fun _ => 0), (29, a32, 0, fun _ => 0), (44, a33, 0, fun s => 32 * s ^ 2), (4, a34, 0, fun _ => 0), (9, a35, 0, fun _ => 0), (19, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun _ => 0), (39, a39, 0, fun s => 16 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sx8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a40, 0, fun _ => 0), (25, a41, 0, fun _ => 0), (38, a42, 0, fun s => 48 * s ^ 2)]
private lemma dpX_8_ok : getL (dpList sx8 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-6), fun _ => 0), (17, b1, 0, fun _ => 0), (29, b2, 0, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 160 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b3, (-6), fun _ => 0), (31, b4, 0, fun s => 5 * s ^ 2), (7, b5, 6, fun _ => 0), (39, b6, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 378 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, b7, 6, fun _ => 0), (8, b8, 0, fun _ => 0), (26, b9, 0, fun _ => 0), (44, b10, 0, fun s => 24 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -4454 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b11, 0, fun _ => 0), (39, b12, 0, fun s => 18 * s ^ 2), (9, b13, 0, fun _ => 0), (29, b14, 0, fun s => 16 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b15, (-6), fun s => 48 * s ^ 2), (6, b16, 0, fun _ => 0), (13, b17, 0, fun _ => 0), (27, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -9031 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-6), fun _ => 0), (27, b22, 0, fun _ => 0), (6, b23, 0, fun _ => 0), (20, b24, 0, fun _ => 0), (34, b25, 0, fun _ => 0), (48, b26, 0, fun _ => 0)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -1816 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b27, 0, fun _ => 0), (43, b28, 0, fun s => 9 * s ^ 2), (10, b29, 0, fun _ => 0), (32, b30, 0, fun s => 40 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -10609 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b31, 0, fun _ => 0), (29, b32, 0, fun _ => 0), (44, b33, 0, fun s => 32 * s ^ 2), (4, b34, 0, fun _ => 0), (9, b35, 0, fun _ => 0), (19, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun _ => 0), (39, b39, 0, fun s => 16 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 538 := by decide +kernel
private def sy8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b40, 0, fun _ => 0), (25, b41, 0, fun _ => 0), (38, b42, 0, fun s => 48 * s ^ 2)]
private lemma dpY_8_ok : getL (dpList sy8 0 1) 0 ≤ -8362 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 80266 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 853388 := by decide +kernel
theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : R (q 19) = 52) (hR44 : R (q 44) = 52) (h39n1 : q 39 ≠ 41) (h39n2 : q 39 ≠ 47) (h17 : q 17 = 35 ∨ q 17 = 43 ∨ q 17 = 28 ∨ q 17 = 44) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20) (h17n : q 17 ≠ 43) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 29
      · subst hi; simp [hR29]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then R (q i) == 52 && (q i).val != 41 && (q i).val != 47 else true) = true := by
      by_cases hi : i = 39
      · subst hi
        have hn1 : ((q 39).val != 41) = true := bne_iff_ne.mpr (fun e => h39n1 (Fin.ext e))
        have hn2 : ((q 39).val != 47) = true := bne_iff_ne.mpr (fun e => h39n2 (Fin.ext e))
        simp [hR39, hn1, hn2]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 17 then (q i).val == 35 || (q i).val == 43 || (q i).val == 28 || (q i).val == 44 else true) = true := by
      by_cases hi : i = 17
      · subst hi; rcases h17 with h | h | h | h <;> simp [h]
      · have : (i.val == 17) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h6 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h7 : (!(i.val == 17 && (q i).val == 43)) = true := by
      by_cases hi : i = 17
      · subst hi; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact Or.inr (fun e => h17n (Fin.ext e))
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact Or.inl (fun e => hi (Fin.ext e))
    unfold okP
    simp only [h1, h2, h3, h4, h5, h6, h7, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 933654 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_14 : (m0 (q 13) + m1 (q 27)) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -96 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m2 (q 15) + m3 (q 31)) - 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 5589 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m4 (q 16) + m5 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_18 : m6 (q 17) - 24 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ 0 := by
    have hb := b2_18_ok (q 17) (hokS 17 (by decide))
    rw [Sx_18, Sy_18, hq35, Xf_6, Yf_6]; linarith
  have h2d_19 : (m7 (q 18) + m8 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m9 (q 19) + m10 (q 39)) - 13 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 20 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_22 : (m11 (q 21) + m12 (q 43)) - 30 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 9111 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 17) + a2 (xq 29)) - (8 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq23, hq35, hq41, hq47, Xf_35, Xf_48, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a3 (xq 15) + a4 (xq 31) + a5 (xq 7) + a6 (xq 39)) - (5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ -72 := by
    convert chainVal_zero_le_dpList xq sx1 (-72) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_2 : (a7 (xq 17) + a8 (xq 8) + a9 (xq 26) + a10 (xq 44)) - (24 * Sx q 9 ^ 2) ≤ 64 := by
    convert chainVal_zero_le_dpList xq sx2 64 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq35, Xf_6]; ring
  have hcx_3 : (a11 (xq 19) + a12 (xq 39) + a13 (xq 9) + a14 (xq 29)) - (18 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx3 4 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_4 : (a15 (xq 20) + a16 (xq 6) + a17 (xq 13) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) - (48 * Sx q 21 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_21, hq41, Xf_42]; ring
  have hcx_5 : (a21 (xq 13) + a22 (xq 27) + a23 (xq 6) + a24 (xq 20) + a25 (xq 34) + a26 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq]; ring
  have hcx_6 : (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) - (9 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx6 7 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_7 : (a31 (xq 14) + a32 (xq 29) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) - (32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_8 : (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx8 0 dpX_8_ok using 1
    simp only [sx8, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 17) + b2 (yq 29)) - (8 * Sy q 6 ^ 2) ≤ 160 := by
    convert chainVal_zero_le_dpList yq sy0 160 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq23, hq35, hq41, hq47, Yf_35, Yf_48, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b3 (yq 15) + b4 (yq 31) + b5 (yq 7) + b6 (yq 39)) - (5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 378 := by
    convert chainVal_zero_le_dpList yq sy1 378 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_2 : (b7 (yq 17) + b8 (yq 8) + b9 (yq 26) + b10 (yq 44)) - (24 * Sy q 9 ^ 2) ≤ -4454 := by
    convert chainVal_zero_le_dpList yq sy2 (-4454) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq35, Yf_6]; ring
  have hcy_3 : (b11 (yq 19) + b12 (yq 39) + b13 (yq 9) + b14 (yq 29)) - (18 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy3 3 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_4 : (b15 (yq 20) + b16 (yq 6) + b17 (yq 13) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) - (48 * Sy q 21 ^ 2) ≤ -9031 := by
    convert chainVal_zero_le_dpList yq sy4 (-9031) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_21, hq41, Yf_42]; ring
  have hcy_5 : (b21 (yq 13) + b22 (yq 27) + b23 (yq 6) + b24 (yq 20) + b25 (yq 34) + b26 (yq 48)) - (0) ≤ -1816 := by
    convert chainVal_zero_le_dpList yq sy5 (-1816) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq]; ring
  have hcy_6 : (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) - (9 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ -10609 := by
    convert chainVal_zero_le_dpList yq sy6 (-10609) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_7 : (b31 (yq 14) + b32 (yq 29) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ 538 := by
    convert chainVal_zero_le_dpList yq sy7 538 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_8 : (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -8362 := by
    convert chainVal_zero_le_dpList yq sy8 (-8362) dpY_8_ok using 1
    simp only [sy8, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 13) + m1 (q 27)) + (m2 (q 15) + m3 (q 31)) + (m4 (q 16) + m5 (q 33)) + (m6 (q 17)) + (m7 (q 18) + m8 (q 37)) + (m9 (q 19) + m10 (q 39)) + (m11 (q 21) + m12 (q 43)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 17) + a2 (xq 29)) + (a3 (xq 15) + a4 (xq 31) + a5 (xq 7) + a6 (xq 39)) + (a7 (xq 17) + a8 (xq 8) + a9 (xq 26) + a10 (xq 44)) + (a11 (xq 19) + a12 (xq 39) + a13 (xq 9) + a14 (xq 29)) + (a15 (xq 20) + a16 (xq 6) + a17 (xq 13) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 27) + a23 (xq 6) + a24 (xq 20) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) + (a31 (xq 14) + a32 (xq 29) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) + (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) + (b0 (yq 5) + b1 (yq 17) + b2 (yq 29)) + (b3 (yq 15) + b4 (yq 31) + b5 (yq 7) + b6 (yq 39)) + (b7 (yq 17) + b8 (yq 8) + b9 (yq 26) + b10 (yq 44)) + (b11 (yq 19) + b12 (yq 39) + b13 (yq 9) + b14 (yq 29)) + (b15 (yq 20) + b16 (yq 6) + b17 (yq 13) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 27) + b23 (yq 6) + b24 (yq 20) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) + (b31 (yq 14) + b32 (yq 29) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) + (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a34 (xq 4) + b34 (yq 4)) + (a0 (xq 5) + b0 (yq 5)) + (a16 (xq 6) + a23 (xq 6) + b16 (yq 6) + b23 (yq 6)) + (a5 (xq 7) + b5 (yq 7)) + (a8 (xq 8) + b8 (yq 8)) + (a13 (xq 9) + a35 (xq 9) + b13 (yq 9) + b35 (yq 9)) + (a29 (xq 10) + b29 (yq 10)) + 0 + (a40 (xq 12) + b40 (yq 12)) + (m0 (q 13) + a17 (xq 13) + a21 (xq 13) + b17 (yq 13) + b21 (yq 13)) + (a31 (xq 14) + b31 (yq 14)) + (m2 (q 15) + a3 (xq 15) + b3 (yq 15)) + (m4 (q 16)) + (m6 (q 17) + a1 (xq 17) + a7 (xq 17) + b1 (yq 17) + b7 (yq 17)) + (m7 (q 18)) + (m9 (q 19) + a11 (xq 19) + a36 (xq 19) + b11 (yq 19) + b36 (yq 19)) + (a15 (xq 20) + a24 (xq 20) + b15 (yq 20) + b24 (yq 20)) + (m11 (q 21) + a27 (xq 21) + b27 (yq 21)) + (m13 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a41 (xq 25) + b41 (yq 25)) + (a9 (xq 26) + b9 (yq 26)) + (m1 (q 27) + a18 (xq 27) + a22 (xq 27) + b18 (yq 27) + b22 (yq 27)) + 0 + (a2 (xq 29) + a14 (xq 29) + a32 (xq 29) + b2 (yq 29) + b14 (yq 29) + b32 (yq 29)) + 0 + (m3 (q 31) + a4 (xq 31) + b4 (yq 31)) + (a30 (xq 32) + b30 (yq 32)) + (m5 (q 33)) + (a19 (xq 34) + a25 (xq 34) + a38 (xq 34) + b19 (yq 34) + b25 (yq 34) + b38 (yq 34)) + 0 + 0 + (m8 (q 37)) + (a42 (xq 38) + b42 (yq 38)) + (m10 (q 39) + a6 (xq 39) + a12 (xq 39) + a39 (xq 39) + b6 (yq 39) + b12 (yq 39) + b39 (yq 39)) + 0 + 0 + 0 + (m12 (q 43) + a28 (xq 43) + b28 (yq 43)) + (a10 (xq 44) + a33 (xq 44) + b10 (yq 44) + b33 (yq 44)) + (m14 (q 45)) + 0 + 0 + (a20 (xq 48) + a26 (xq 48) + b20 (yq 48) + b26 (yq 48)) = _; abel
  have hbud : (24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 24 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 13 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 30 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 6 ^ 2 + 5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 24 * Sx q 9 ^ 2 + 18 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 48 * Sx q 21 ^ 2 + 9 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 24 * Sy q 9 ^ 2 + 18 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 48 * Sy q 21 ^ 2 + 9 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 64 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 20), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_14, h2d_16, h2d_17, h2d_18, h2d_19, h2d_20, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 14662 15430 15686 16812 16175 1 16339) (f7 19399 36100 20126 1 33488 15915 1) (f7 0 14936 15981 0 15815 0 0) (f7 0 19326 57888 15922 18001 1 1) (f7 14662 1 14662 23009 35645 16967 0) (f7 58464 14662 17479 18783 79800 14662 59040) (f7 14662 24829 28694 15751 14662 64800 16333)
private def V : Fin 49 → ℤ := f49 (f7 0 7031 (-160) (-2086) (-118) 7231 0) (f7 6868 (-3998) (-9052) (-10473) (-9040) (-3942) 7243) (f7 (-201) (-9052) (-13094) (-13878) (-13094) (-9027) 0) (f7 (-2201) (-10502) (-13878) (-14662) (-13878) (-10419) (-2038)) (f7 (-153) (-9040) (-13094) (-13878) (-13094) (-9014) 0) (f7 6827 (-3972) (-9027) (-10448) (-9014) (-3917) 7203) (f7 0 0 (-41) (-2101) 1 7120 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 768 480 384 480 467 0) (f7 960 480 192 96 192 480 275) (f7 864 (-830) (-3584) 0 96 (-800) 371) (f7 730 (-1515) (-4934) 96 0 96 275) (f7 1248 768 (-3584) (-4822) 96 (-813) 371) (f7 1728 1248 768 480 (-1232) 480 659) (f7 0 0 1248 960 864 554 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 109 (-179) (-275) (-179) 0 0) (f7 338 13 (-275) (-371) (-384) (-96) 0) (f7 589 109 (-179) (-8566) (-7286) (-384) (-288)) (f7 685 205 (-9050) (-10288) (-9008) (-480) (-384)) (f7 973 493 (-7315) (-8554) (-7274) (-384) (-288)) (f7 1453 781 301 13 (-83) (-1381) 0) (f7 0 0 781 13 (-25) 384 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 8943 9098 8860 9098 8994 0) (f7 10056 9515 6292 5548 6321 8447 8577) (f7 9535 5772 2778 8368 8264 5975 8264) (f7 9222 5040 1380 0 1422 8056 8160) (f7 9118 8597 2778 8180 8264 8160 8264) (f7 9014 8493 8180 5066 8180 7964 8368) (f7 0 0 8284 8180 8284 8388 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 1752 327 918 814 918 0) (f7 1772 1231 (-1784) 397 293 397 501) (f7 1251 729 397 (-6717) (-5257) (-2309) 188) (f7 938 417 104 (-8114) (-124) (-20) 84) (f7 834 313 0 (-104) (-20) (-2322) 188) (f7 938 417 (-2267) (-3049) 104 0 84) (f7 0 0 208 104 208 104 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 (-6163) (-192) (-2231) (-2903) (-190) 0) (f7 (-6000) (-1615) (-448) (-205) (-461) (-1670) (-6376)) (f7 (-2820) (-448) (-192) (-807) (-218) (-474) (-446)) (f7 (-461) (-205) (-807) (-1319) 0 (-256) (-355)) (f7 (-2867) (-461) (-295) (-807) (-230) (-486) (-3021)) (f7 (-160) (-1641) (-474) (-230) (-486) (-471) (-6336)) (f7 0 0 (-2980) (-486) (-3021) (-6253) 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 727 742 486 730 (-2357) 0) (f7 727 471 486 227 474 416 160) (f7 35 486 230 0 (-512) 461 416) (f7 355 256 0 (-2304) (-1408) 173 461) (f7 0 474 0 0 (-512) 448 (-166)) (f7 702 446 461 205 448 391 0) (f7 0 0 (-125) 255 192 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 3552 3840 4320 4992 5856 0) (f7 2400 2496 2784 3264 3936 4800 5856) (f7 1536 1632 1920 2400 3072 3936 4992) (f7 864 960 1248 1728 2400 3264 4320) (f7 384 480 768 1248 1920 2784 3840) (f7 96 192 480 960 1632 2496 3552) (f7 0 0 384 864 1536 2400 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-5165) (-250) (-1488) (-2096) 25 0) (f7 38 (-250) 38 99 25 (-992) (-5378)) (f7 (-2013) 38 326 387 288 13 (-2214)) (f7 38 313 (-576) (-1152) (-576) 163 (-1536)) (f7 313 25 0 288 288 0 131) (f7 25 (-263) 13 278 0 (-288) 0) (f7 0 0 (-2174) (-10) 173 (-5254) 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 409 121 304 570 845 0) (f7 294 582 294 (-29) 282 557 269) (f7 163 294 6 7 295 269 (-19)) (f7 419 0 294 (-2816) (-1856) (-83) 256) (f7 115 282 (-896) (-1856) (-896) 256 544) (f7 (-1633) 557 269 195 256 544 0) (f7 0 0 557 483 (-39) 832 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 1446 870 422 102 (-90) 0) (f7 806 870 678 358 38 (-154) (-218)) (f7 358 422 320 166 (-64) (-256) (-320)) (f7 38 102 0 (-64) (-128) (-320) (-384)) (f7 (-154) (-218) (-282) (-256) (-192) (-256) (-320)) (f7 (-218) (-410) (-474) (-410) (-256) (-192) (-128)) (f7 0 0 (-538) (-474) (-282) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 64 256 538 346 0) (f7 128 64 128 320 218 154 218) (f7 192 256 154 (-166) (-358) (-422) (-358)) (f7 384 154 (-294) (-614) (-806) (-870) (-806)) (f7 282 (-166) (-614) (-934) (-1126) (-1190) (-1126)) (f7 218 (-358) (-806) (-1126) (-1318) (-1382) (-1318)) (f7 0 0 (-870) (-1190) (-1382) (-1446) 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 768 192 0) (f7 0 0 0 0 0 0 192) (f7 0 0 0 0 0 0 768) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-150) 0 (-184) 0 (-150) 0) (f7 (-150) 0 150 0 (-150) (-348) (-304)) (f7 0 (-150) 0 (-5456) 0 (-150) (-154)) (f7 150 0 (-150) (-6815) (-150) 0 (-150)) (f7 0 (-150) (-4160) (-150) 0 (-1716) (-185)) (f7 (-150) (-299) (-150) (-2558) (-150) (-244) (-334)) (f7 0 0 (-230) (-150) (-244) (-393) 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 1063 914 820 900 1050 0) (f7 1004 914 820 969 820 969 820) (f7 522 (-3069) (-6559) (-8269) 969 820 670) (f7 820 (-4147) 820 969 820 (-4184) 0) (f7 434 820 670 820 670 820 449) (f7 974 969 820 (-4219) (-3135) 670 820) (f7 0 0 403 820 670 820 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-2791) (-4286) (-3253) (-3011) (-7212) 0) (f7 (-6849) (-3143) (-2833) (-2901) (-2846) (-3479) (-7225)) (f7 (-4245) (-2833) (-2481) (-3960) (-3198) (-2846) (-4446)) (f7 (-3733) (-2784) (-3960) (-4664) (-3307) (-2955) (-3895)) (f7 (-4292) (-2846) (-3198) (-3960) (-3256) (-2871) (-4446)) (f7 (-6809) (-3450) (-2846) (-2926) (-2871) (-3223) (-7185)) (f7 0 0 (-3198) (-3278) (-4447) (-7102) 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 1555 3129 3278 3088 3550 0) (f7 3575 3223 2871 2211 2846 3198 1343) (f7 3171 2871 1088 0 3198 2846 3198) (f7 3307 2240 3307 (-1088) 2833 2157 3136) (f7 3198 2846 3198 0 1088 2624 2970) (f7 1759 3198 2637 2186 2833 3143 1383) (f7 0 0 3011 3253 3143 1466 0)
private def a0 : Fin 7 → ℤ := f7 19510 19494 19456 19558 19472 19575 19525
private def a1 : Fin 7 → ℤ := f7 (-54109) (-54077) (-53981) (-53821) (-53597) (-53683) (-53580)
private def a2 : Fin 7 → ℤ := f7 34070 34102 34087 34119 34215 34375 34599
private def b0 : Fin 7 → ℤ := f7 105 (-9) 32 0 (-32) (-64) (-96)
private def b1 : Fin 7 → ℤ := f7 64 (-50) 0 (-160) (-256) (-288) (-320)
private def b2 : Fin 7 → ℤ := f7 0 (-160) (-256) (-288) (-320) (-352) (-384)
private def a3 : Fin 7 → ℤ := f7 (-695) (-596) 0 (-139) 0 (-139) 0
private def a4 : Fin 7 → ℤ := f7 0 (-596) 0 (-139) 0 (-139) 0
private def a5 : Fin 7 → ℤ := f7 128 64 0 64 0 64 179
private def a6 : Fin 7 → ℤ := f7 0 (-64) (-256) (-320) (-256) (-64) (-768)
private def b3 : Fin 7 → ℤ := f7 0 (-55) 21 (-135) (-21) (-284) 0
private def b4 : Fin 7 → ℤ := f7 (-475) (-52) 24 (-93) (-18) (-73) 3
private def b5 : Fin 7 → ℤ := f7 163 57 (-7) (-16) (-48) 16 0
private def b6 : Fin 7 → ℤ := f7 48 (-57) (-249) (-313) (-249) (-99) 48
private def a7 : Fin 7 → ℤ := f7 (-34) (-5) (-101) (-71) (-41) (-30) 0
private def a8 : Fin 7 → ℤ := f7 (-5) 25 (-218) (-41) (-231) 0 20
private def a9 : Fin 7 → ℤ := f7 36 66 (-30) 0 11 41 61
private def a10 : Fin 7 → ℤ := f7 0 20 (-66) (-46) (-25) (-5) 25
private def b7 : Fin 7 → ℤ := f7 79423 79243 79317 79137 79091 79306 79246
private def b8 : Fin 7 → ℤ := f7 (-17873) (-17919) (-18175) (-18024) (-18204) (-17974) (-18036)
private def b9 : Fin 7 → ℤ := f7 18185 18139 18079 18034 17974 18084 18024
private def b10 : Fin 7 → ℤ := f7 (-15) (-111) (-399) (-495) (-399) (-115) (-161)
private def a11 : Fin 7 → ℤ := f7 26829 26829 26829 26164 26420 26804 26804
private def a12 : Fin 7 → ℤ := f7 (-26775) (-26775) (-27440) (-27440) (-27184) (-26800) (-27464)
private def a13 : Fin 7 → ℤ := f7 (-47) (-29) 35 61 0 (-64) (-128)
private def a14 : Fin 7 → ℤ := f7 99 35 (-157) (-221) (-157) 0 18
private def b11 : Fin 7 → ℤ := f7 341 381 177 (-268) (-228) (-40) 0
private def b12 : Fin 7 → ℤ := f7 1 41 (-164) (-608) (-568) (-381) (-341)
private def b13 : Fin 7 → ℤ := f7 (-1) (-72) 69 150 69 68 (-30)
private def b14 : Fin 7 → ℤ := f7 (-68) (-198) (-262) (-198) (-86) (-6) 0
private def a15 : Fin 7 → ℤ := f7 0 0 (-382) (-1472) (-1472) (-1472) (-1472)
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1089)
private def a17 : Fin 7 → ℤ := f7 0 0 (-13) 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 0 (-66) 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 22832 22832 22832 22832 22832 23122 23122
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1152)
private def b17 : Fin 7 → ℤ := f7 20940 20940 20940 20841 20912 20493 20940
private def b18 : Fin 7 → ℤ := f7 25472 25472 25421 24938 25392 25406 25472
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 13 6 0 (-6) (-13) (-19) (-490)
private def a22 : Fin 7 → ℤ := f7 6 0 (-6) (-13) (-19) (-25) (-267)
private def a23 : Fin 7 → ℤ := f7 (-1130) 6 0 (-6) (-13) (-19) (-25)
private def a24 : Fin 7 → ℤ := f7 25 19 13 6 0 (-6) (-13)
private def a25 : Fin 7 → ℤ := f7 32 25 19 13 6 0 (-6)
private def a26 : Fin 7 → ℤ := f7 0 6 0 (-6) (-13) (-19) (-1115)
private def b21 : Fin 7 → ℤ := f7 (-311) (-405) 6 0 (-6) (-13) (-19)
private def b22 : Fin 7 → ℤ := f7 44 38 32 25 19 13 6
private def b23 : Fin 7 → ℤ := f7 0 (-6) (-13) (-19) (-25) (-32) (-38)
private def b24 : Fin 7 → ℤ := f7 38 32 25 19 13 6 0
private def b25 : Fin 7 → ℤ := f7 25 19 13 6 0 (-6) (-13)
private def b26 : Fin 7 → ℤ := f7 (-19) 0 (-6) (-13) (-19) (-25) (-1184)
private def a27 : Fin 7 → ℤ := f7 (-40) (-25) 0 15 31 56 71
private def a28 : Fin 7 → ℤ := f7 (-104) (-79) (-64) (-48) (-24) (-8) 17
private def a29 : Fin 7 → ℤ := f7 (-29) 6 0 (-6) (-13) (-19) (-14)
private def a30 : Fin 7 → ℤ := f7 13 6 (-70) (-6) (-13) (-8) 28
private def b27 : Fin 7 → ℤ := f7 21503 21485 21480 21462 21452 21339 21434
private def b28 : Fin 7 → ℤ := f7 35 (-83) (-88) (-106) (-111) (-129) (-134)
private def b29 : Fin 7 → ℤ := f7 16192 16204 16171 16163 16153 16147 16029
private def b30 : Fin 7 → ℤ := f7 (-16013) (-16165) (-16138) (-16147) (-16155) (-16189) (-16176)
private def a31 : Fin 7 → ℤ := f7 22678 22353 22073 21842 22060 22201 22559
private def a32 : Fin 7 → ℤ := f7 259 (-21) (-392) (-717) (-499) (-218) 0
private def a33 : Fin 7 → ℤ := f7 164 (-207) (-487) (-671) (-499) (-141) 0
private def a34 : Fin 7 → ℤ := f7 (-1718) (-131) (-157) (-144) (-170) (-157) (-1704)
private def a35 : Fin 7 → ℤ := f7 13 (-13) 0 (-26) (-13) (-38) (-25)
private def a36 : Fin 7 → ℤ := f7 38 51 (-2882) (-2907) (-2933) 26 0
private def a37 : Fin 7 → ℤ := f7 0 13 (-13) 0 (-26) (-13) (-38)
private def a38 : Fin 7 → ℤ := f7 20738 20713 20726 20700 20713 20687 20700
private def a39 : Fin 7 → ℤ := f7 (-20726) (-20713) (-20739) (-20726) (-20752) (-20739) (-23235)
private def b31 : Fin 7 → ℤ := f7 688 375 42 (-154) 0 154 500
private def b32 : Fin 7 → ℤ := f7 208 (-125) (-459) (-654) (-500) (-326) 0
private def b33 : Fin 7 → ℤ := f7 208 (-125) (-459) (-654) (-518) (-154) 0
private def b34 : Fin 7 → ℤ := f7 (-68) (-89) (-109) (-130) (-151) (-172) (-192)
private def b35 : Fin 7 → ℤ := f7 42 21 0 (-21) (-42) (-62) (-83)
private def b36 : Fin 7 → ℤ := f7 540 519 498 478 457 436 415
private def b37 : Fin 7 → ℤ := f7 42 21 0 (-21) (-42) (-62) (-83)
private def b38 : Fin 7 → ℤ := f7 (-249) (-270) (-291) (-311) (-332) (-353) (-374)
private def b39 : Fin 7 → ℤ := f7 21 0 (-192) (-256) (-192) (-83) (-104)
private def a40 : Fin 7 → ℤ := f7 (-16) 12 (-14) 14 0 (-14) 2
private def a41 : Fin 7 → ℤ := f7 (-178) (-151) (-176) (-178) (-162) (-176) (-190)
private def a42 : Fin 7 → ℤ := f7 178 164 151 166 0 139 167
private def b40 : Fin 7 → ℤ := f7 28 14 0 (-13) (-86) (-41) (-113)
private def b41 : Fin 7 → ℤ := f7 75 100 86 72 0 45 (-87)
private def b42 : Fin 7 → ℤ := f7 100 27 (-81) 0 (-14) (-28) (-62)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a34 (xIdx s) + b34 (yIdx s)
  | 5 => a0 (xIdx s) + b0 (yIdx s)
  | 6 => a16 (xIdx s) + a23 (xIdx s) + b16 (yIdx s) + b23 (yIdx s)
  | 7 => a5 (xIdx s) + b5 (yIdx s)
  | 8 => a8 (xIdx s) + b8 (yIdx s)
  | 9 => a13 (xIdx s) + a35 (xIdx s) + b13 (yIdx s) + b35 (yIdx s)
  | 10 => a29 (xIdx s) + b29 (yIdx s)
  | 12 => a40 (xIdx s) + b40 (yIdx s)
  | 13 => m0 s + a17 (xIdx s) + a21 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 14 => a31 (xIdx s) + b31 (yIdx s)
  | 15 => m2 s + a3 (xIdx s) + b3 (yIdx s)
  | 16 => m4 s
  | 17 => m6 s + a1 (xIdx s) + a7 (xIdx s) + b1 (yIdx s) + b7 (yIdx s)
  | 18 => m7 s
  | 19 => m9 s + a11 (xIdx s) + a36 (xIdx s) + b11 (yIdx s) + b36 (yIdx s)
  | 20 => m11 s + a15 (xIdx s) + a24 (xIdx s) + b15 (yIdx s) + b24 (yIdx s)
  | 21 => m12 s + a27 (xIdx s) + b27 (yIdx s)
  | 22 => m14 s
  | 24 => a37 (xIdx s) + b37 (yIdx s)
  | 25 => a41 (xIdx s) + b41 (yIdx s)
  | 26 => a9 (xIdx s) + b9 (yIdx s)
  | 27 => m1 s + a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 29 => a2 (xIdx s) + a14 (xIdx s) + a32 (xIdx s) + b2 (yIdx s) + b14 (yIdx s) + b32 (yIdx s)
  | 31 => m3 s + a4 (xIdx s) + b4 (yIdx s)
  | 32 => a30 (xIdx s) + b30 (yIdx s)
  | 33 => m5 s
  | 34 => a19 (xIdx s) + a25 (xIdx s) + a38 (xIdx s) + b19 (yIdx s) + b25 (yIdx s) + b38 (yIdx s)
  | 37 => m8 s
  | 38 => a42 (xIdx s) + b42 (yIdx s)
  | 39 => m10 s + a6 (xIdx s) + a12 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b12 (yIdx s) + b39 (yIdx s)
  | 43 => m13 s + a28 (xIdx s) + b28 (yIdx s)
  | 44 => a10 (xIdx s) + a33 (xIdx s) + b10 (yIdx s) + b33 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + a26 (xIdx s) + b20 (yIdx s) + b26 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 23 && i.val != 35 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 43 && s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 29 then R s == 52 else true) && (if i.val == 39 then R s == 52 && s.val != 41 && s.val != 47 else true) && (if i.val == 19 then R s == 52 else true) && (if i.val == 44 then R s == 52 else true) && (if i.val == 17 then s.val == 35 || s.val == 43 || s.val == 28 || s.val == 44 else true) && (if i.val == 20 then s.val == 5 || s.val == 13 || s.val == 4 || s.val == 20 else true) && !(i.val == 17 && s.val == 35)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 24 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 26 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 8268 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_18_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 24 * ((-6 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 295 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m11 s0 - 48 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 37 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 674 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (17, a1, 0, fun _ => 0), (29, a2, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a3, (-6), fun _ => 0), (31, a4, 0, fun s => 5 * s ^ 2), (7, a5, 6, fun _ => 0), (39, a6, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -1 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, a7, (-6), fun _ => 0), (8, a8, 0, fun _ => 0), (26, a9, 0, fun _ => 0), (44, a10, 0, fun s => 24 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 20 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a11, 0, fun _ => 0), (39, a12, 0, fun s => 16 * s ^ 2), (9, a13, 0, fun _ => 0), (29, a14, 0, fun s => 16 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a15, 6, fun _ => 0), (6, a16, 0, fun _ => 0), (13, a17, 0, fun _ => 0), (27, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 6, fun _ => 0), (27, a22, 0, fun _ => 0), (6, a23, 0, fun _ => 0), (20, a24, 0, fun _ => 0), (34, a25, 0, fun _ => 0), (48, a26, 0, fun s => 1 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 10 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a27, 0, fun _ => 0), (43, a28, 0, fun s => 2 * s ^ 2), (10, a29, 0, fun _ => 0), (32, a30, 0, fun s => 40 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -15 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a31, 0, fun _ => 0), (29, a32, 0, fun _ => 0), (44, a33, 0, fun s => 32 * s ^ 2), (4, a34, 0, fun _ => 0), (9, a35, 0, fun _ => 0), (19, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun _ => 0), (39, a39, 0, fun s => 16 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 22061 := by decide +kernel
private def sx8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a40, 0, fun _ => 0), (25, a41, 0, fun _ => 0), (38, a42, 0, fun s => 48 * s ^ 2)]
private lemma dpX_8_ok : getL (dpList sx8 0 1) 0 ≤ 3 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (17, b1, 0, fun _ => 0), (29, b2, 0, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -384 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b3, (-6), fun _ => 0), (31, b4, 0, fun s => 5 * s ^ 2), (7, b5, 6, fun _ => 0), (39, b6, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 34 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, b7, 6, fun _ => 0), (8, b8, 0, fun _ => 0), (26, b9, 0, fun _ => 0), (44, b10, 0, fun s => 24 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 79423 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b11, 0, fun _ => 0), (39, b12, 0, fun s => 10 * s ^ 2), (9, b13, 0, fun _ => 0), (29, b14, 0, fun s => 16 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 8 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b15, (-6), fun _ => 0), (6, b16, 0, fun _ => 0), (13, b17, 0, fun _ => 0), (27, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 69534 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, (-6), fun _ => 0), (27, b22, 0, fun _ => 0), (6, b23, 0, fun _ => 0), (20, b24, 0, fun _ => 0), (34, b25, 0, fun _ => 0), (48, b26, 0, fun s => 1 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 4 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b27, 0, fun _ => 0), (43, b28, 0, fun _ => 0), (10, b29, 0, fun _ => 0), (32, b30, 0, fun s => 40 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 21496 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b31, 0, fun _ => 0), (29, b32, 0, fun _ => 0), (44, b33, 0, fun s => 32 * s ^ 2), (4, b34, 0, fun _ => 0), (9, b35, 0, fun _ => 0), (19, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun _ => 0), (39, b39, 0, fun s => 16 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 56 := by decide +kernel
private def sy8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b40, 0, fun _ => 0), (25, b41, 0, fun _ => 0), (38, b42, 0, fun s => 48 * s ^ 2)]
private lemma dpY_8_ok : getL (dpList sy8 0 1) 0 ≤ 59 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 925573 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -212062 := by decide +kernel
theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 43) (hq23 : q 23 = 48) (hq35 : q 35 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) (hR29 : R (q 29) = 52) (hR39 : R (q 39) = 52) (hR19 : R (q 19) = 52) (hR44 : R (q 44) = 52) (h39n1 : q 39 ≠ 41) (h39n2 : q 39 ≠ 47) (h17 : q 17 = 35 ∨ q 17 = 43 ∨ q 17 = 28 ∨ q 17 = 44) (h20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20) (h17n : q 17 ≠ 35) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have h1 : (if i.val == 29 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 29
      · subst hi; simp [hR29]
      · have : (i.val == 29) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h2 : (if i.val == 39 then R (q i) == 52 && (q i).val != 41 && (q i).val != 47 else true) = true := by
      by_cases hi : i = 39
      · subst hi
        have hn1 : ((q 39).val != 41) = true := bne_iff_ne.mpr (fun e => h39n1 (Fin.ext e))
        have hn2 : ((q 39).val != 47) = true := bne_iff_ne.mpr (fun e => h39n2 (Fin.ext e))
        simp [hR39, hn1, hn2]
      · have : (i.val == 39) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h3 : (if i.val == 19 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 19
      · subst hi; simp [hR19]
      · have : (i.val == 19) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h4 : (if i.val == 44 then R (q i) == 52 else true) = true := by
      by_cases hi : i = 44
      · subst hi; simp [hR44]
      · have : (i.val == 44) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h5 : (if i.val == 17 then (q i).val == 35 || (q i).val == 43 || (q i).val == 28 || (q i).val == 44 else true) = true := by
      by_cases hi : i = 17
      · subst hi; rcases h17 with h | h | h | h <;> simp [h]
      · have : (i.val == 17) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h6 : (if i.val == 20 then (q i).val == 5 || (q i).val == 13 || (q i).val == 4 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases h20 with h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e))
        simp [this]
    have h7 : (!(i.val == 17 && (q i).val == 35)) = true := by
      by_cases hi : i = 17
      · subst hi; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact Or.inr (fun e => h17n (Fin.ext e))
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact Or.inl (fun e => hi (Fin.ext e))
    unfold okP
    simp only [h1, h2, h3, h4, h5, h6, h7, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 713511 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_14 : (m0 (q 13) + m1 (q 27)) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m2 (q 15) + m3 (q 31)) - 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 8268 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m4 (q 16) + m5 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_18 : m6 (q 17) - 24 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ 0 := by
    have hb := b2_18_ok (q 17) (hokS 17 (by decide))
    rw [Sx_18, Sy_18, hq35, Xf_6, Yf_6]; linarith
  have h2d_19 : (m7 (q 18) + m8 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 295 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m9 (q 19) + m10 (q 39)) - 16 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 0 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m11 (q 20) - 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m12 (q 21) + m13 (q 43)) - 37 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 674 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 17) + a2 (xq 29)) - (8 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq23, hq35, hq41, hq47, Xf_43, Xf_48, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a3 (xq 15) + a4 (xq 31) + a5 (xq 7) + a6 (xq 39)) - (5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ -1 := by
    convert chainVal_zero_le_dpList xq sx1 (-1) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_2 : (a7 (xq 17) + a8 (xq 8) + a9 (xq 26) + a10 (xq 44)) - (24 * Sx q 9 ^ 2) ≤ 20 := by
    convert chainVal_zero_le_dpList xq sx2 20 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq35, Xf_6]; ring
  have hcx_3 : (a11 (xq 19) + a12 (xq 39) + a13 (xq 9) + a14 (xq 29)) - (16 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10]; ring
  have hcx_4 : (a15 (xq 20) + a16 (xq 6) + a17 (xq 13) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a21 (xq 13) + a22 (xq 27) + a23 (xq 6) + a24 (xq 20) + a25 (xq 34) + a26 (xq 48)) - (1 * Sx q 7 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList xq sx5 10 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_6 : (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) - (2 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ -15 := by
    convert chainVal_zero_le_dpList xq sx6 (-15) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_7 : (a31 (xq 14) + a32 (xq 29) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) - (32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2) ≤ 22061 := by
    convert chainVal_zero_le_dpList xq sx7 22061 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5]; ring
  have hcx_8 : (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx8 3 dpX_8_ok using 1
    simp only [sx8, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 17) + b2 (yq 29)) - (8 * Sy q 6 ^ 2) ≤ -384 := by
    convert chainVal_zero_le_dpList yq sy0 (-384) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq23, hq35, hq41, hq47, Yf_43, Yf_48, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b3 (yq 15) + b4 (yq 31) + b5 (yq 7) + b6 (yq 39)) - (5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 34 := by
    convert chainVal_zero_le_dpList yq sy1 34 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_2 : (b7 (yq 17) + b8 (yq 8) + b9 (yq 26) + b10 (yq 44)) - (24 * Sy q 9 ^ 2) ≤ 79423 := by
    convert chainVal_zero_le_dpList yq sy2 79423 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq35, Yf_6]; ring
  have hcy_3 : (b11 (yq 19) + b12 (yq 39) + b13 (yq 9) + b14 (yq 29)) - (10 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy3 8 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10]; ring
  have hcy_4 : (b15 (yq 20) + b16 (yq 6) + b17 (yq 13) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 69534 := by
    convert chainVal_zero_le_dpList yq sy4 69534 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b21 (yq 13) + b22 (yq 27) + b23 (yq 6) + b24 (yq 20) + b25 (yq 34) + b26 (yq 48)) - (1 * Sy q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy5 4 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq41, Yf_42]; ring
  have hcy_6 : (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) - (40 * Sy q 11 ^ 2) ≤ 21496 := by
    convert chainVal_zero_le_dpList yq sy6 21496 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_11]; ring
  have hcy_7 : (b31 (yq 14) + b32 (yq 29) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) - (32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2) ≤ 56 := by
    convert chainVal_zero_le_dpList yq sy7 56 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5]; ring
  have hcy_8 : (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 59 := by
    convert chainVal_zero_le_dpList yq sy8 59 dpY_8_ok using 1
    simp only [sy8, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_43, Xf_48, Xf_6, Xf_0, Yf_43, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 13) + m1 (q 27)) + (m2 (q 15) + m3 (q 31)) + (m4 (q 16) + m5 (q 33)) + (m6 (q 17)) + (m7 (q 18) + m8 (q 37)) + (m9 (q 19) + m10 (q 39)) + (m11 (q 20)) + (m12 (q 21) + m13 (q 43)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 17) + a2 (xq 29)) + (a3 (xq 15) + a4 (xq 31) + a5 (xq 7) + a6 (xq 39)) + (a7 (xq 17) + a8 (xq 8) + a9 (xq 26) + a10 (xq 44)) + (a11 (xq 19) + a12 (xq 39) + a13 (xq 9) + a14 (xq 29)) + (a15 (xq 20) + a16 (xq 6) + a17 (xq 13) + a18 (xq 27) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 27) + a23 (xq 6) + a24 (xq 20) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 21) + a28 (xq 43) + a29 (xq 10) + a30 (xq 32)) + (a31 (xq 14) + a32 (xq 29) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) + (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) + (b0 (yq 5) + b1 (yq 17) + b2 (yq 29)) + (b3 (yq 15) + b4 (yq 31) + b5 (yq 7) + b6 (yq 39)) + (b7 (yq 17) + b8 (yq 8) + b9 (yq 26) + b10 (yq 44)) + (b11 (yq 19) + b12 (yq 39) + b13 (yq 9) + b14 (yq 29)) + (b15 (yq 20) + b16 (yq 6) + b17 (yq 13) + b18 (yq 27) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 27) + b23 (yq 6) + b24 (yq 20) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 21) + b28 (yq 43) + b29 (yq 10) + b30 (yq 32)) + (b31 (yq 14) + b32 (yq 29) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) + (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a34 (xq 4) + b34 (yq 4)) + (a0 (xq 5) + b0 (yq 5)) + (a16 (xq 6) + a23 (xq 6) + b16 (yq 6) + b23 (yq 6)) + (a5 (xq 7) + b5 (yq 7)) + (a8 (xq 8) + b8 (yq 8)) + (a13 (xq 9) + a35 (xq 9) + b13 (yq 9) + b35 (yq 9)) + (a29 (xq 10) + b29 (yq 10)) + 0 + (a40 (xq 12) + b40 (yq 12)) + (m0 (q 13) + a17 (xq 13) + a21 (xq 13) + b17 (yq 13) + b21 (yq 13)) + (a31 (xq 14) + b31 (yq 14)) + (m2 (q 15) + a3 (xq 15) + b3 (yq 15)) + (m4 (q 16)) + (m6 (q 17) + a1 (xq 17) + a7 (xq 17) + b1 (yq 17) + b7 (yq 17)) + (m7 (q 18)) + (m9 (q 19) + a11 (xq 19) + a36 (xq 19) + b11 (yq 19) + b36 (yq 19)) + (m11 (q 20) + a15 (xq 20) + a24 (xq 20) + b15 (yq 20) + b24 (yq 20)) + (m12 (q 21) + a27 (xq 21) + b27 (yq 21)) + (m14 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a41 (xq 25) + b41 (yq 25)) + (a9 (xq 26) + b9 (yq 26)) + (m1 (q 27) + a18 (xq 27) + a22 (xq 27) + b18 (yq 27) + b22 (yq 27)) + 0 + (a2 (xq 29) + a14 (xq 29) + a32 (xq 29) + b2 (yq 29) + b14 (yq 29) + b32 (yq 29)) + 0 + (m3 (q 31) + a4 (xq 31) + b4 (yq 31)) + (a30 (xq 32) + b30 (yq 32)) + (m5 (q 33)) + (a19 (xq 34) + a25 (xq 34) + a38 (xq 34) + b19 (yq 34) + b25 (yq 34) + b38 (yq 34)) + 0 + 0 + (m8 (q 37)) + (a42 (xq 38) + b42 (yq 38)) + (m10 (q 39) + a6 (xq 39) + a12 (xq 39) + a39 (xq 39) + b6 (yq 39) + b12 (yq 39) + b39 (yq 39)) + 0 + 0 + 0 + (m13 (q 43) + a28 (xq 43) + b28 (yq 43)) + (a10 (xq 44) + a33 (xq 44) + b10 (yq 44) + b33 (yq 44)) + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + a26 (xq 48) + b20 (yq 48) + b26 (yq 48)) = _; abel
  have hbud : (24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 24 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 16 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 37 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 6 ^ 2 + 5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 24 * Sx q 9 ^ 2 + 16 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 1 * Sx q 7 ^ 2 + 2 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 32 * Sx q 15 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 24 * Sy q 9 ^ 2 + 10 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 1 * Sy q 7 ^ 2 + 40 * Sy q 11 ^ 2 + 32 * Sy q 15 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 64 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sy q 20), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_14, h2d_16, h2d_17, h2d_18, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8]
end L3


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> (try simp) <;> omega))

private lemma R_toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) (i : Fin 49) :
    R (toPerm g hinj i) = (2 * ((g i).1.val : ℤ) - 6) ^ 2 + (2 * ((g i).2.val : ℤ) - 6) ^ 2 := by
  unfold R X Y
  have hq : (toPerm g hinj i).val = 7 * (g i).1.val + (g i).2.val := rfl
  have h2 := (g i).2.isLt
  have hdiv : (toPerm g hinj i).val / 7 = (g i).1.val := by omega
  have hmod : (toPerm g hinj i).val % 7 = (g i).2.val := by omega
  rw [hdiv, hmod]

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro g hinj h47 h23 h35 h41 hR29 hR39 hR19 hR44 h11 h17 hnot h20 h39n
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  dsimp only
  rw [obj_eq_grid g q hq]
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hqR29 : R (q 29) = 52 := by rw [R_toPerm]; exact hR29
  have hqR39 : R (q 39) = 52 := by rw [R_toPerm]; exact hR39
  have hqR19 : R (q 19) = 52 := by rw [R_toPerm]; exact hR19
  have hqR44 : R (q 44) = 52 := by rw [R_toPerm]; exact hR44
  have hq39n1 : q 39 ≠ 41 := fun e => h39n.1 (by
    have hv : 7 * (g 39).1.val + (g 39).2.val = 41 := congrArg Fin.val e
    have hlt := (g 39).2.isLt
    ext <;> (try simp) <;> omega)
  have hq39n2 : q 39 ≠ 47 := fun e => h39n.2 (by
    have hv : 7 * (g 39).1.val + (g 39).2.val = 47 := congrArg Fin.val e
    have hlt := (g 39).2.isLt
    ext <;> (try simp) <;> omega)
  have hq17 : q 17 = 35 ∨ q 17 = 43 ∨ q 17 = 28 ∨ q 17 = 44 := by
    rcases h17 with h | h | h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h]))))
  have hq20 : q 20 = 5 ∨ q 20 = 13 ∨ q 20 = 4 ∨ q 20 = 20 := by
    rcases h20 with h | h | h | h
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h]))))
  rcases h11 with h11_50 | h11_61 | h11_40 | h11_62
  · have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11_50])
    have h17n : q 17 ≠ 43 := fun e => hnot (Or.inl ⟨h11_50, by
      have hv : 7 * (g 17).1.val + (g 17).2.val = 43 := congrArg Fin.val e
      have hlt := (g 17).2.isLt
      ext <;> (try simp) <;> omega⟩)
    exact L2.bound q hq11 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq39n1 hq39n2 hq17 hq20 h17n
  · have hq11 : q 11 = 43 := Fin.ext (by simp [hq, h11_61])
    have h17n : q 17 ≠ 35 := fun e => hnot (Or.inr ⟨h11_61, by
      have hv : 7 * (g 17).1.val + (g 17).2.val = 35 := congrArg Fin.val e
      have hlt := (g 17).2.isLt
      ext <;> (try simp) <;> omega⟩)
    exact L3.bound q hq11 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq39n1 hq39n2 hq17 hq20 h17n
  · have hq11 : q 11 = 28 := Fin.ext (by simp [hq, h11_40])
    exact L0.bound q hq11 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq39n1 hq39n2 hq17 hq20
  · have hq11 : q 11 = 44 := Fin.ext (by simp [hq, h11_62])
    exact L1.bound q hq11 hq23 hq35 hq41 hq47 hqR29 hqR39 hqR19 hqR44 hq39n1 hq39n2 hq17 hq20

end OMA.P_oeis_a261177_7x7_H1R1H2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := OMA.P_oeis_a261177_7x7_H1R1H2.solve
