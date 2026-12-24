import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Proof of 7x7 Delacorte subcase oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2 via 2 exact coupled-chain LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_7x7_H2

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
private def U : Fin 49 → ℤ := f49 (f7 (-147564) (-122988) (-114796) (-78956) (-109675) 0 115609) (f7 1 0 1 (-143604) 0 (-109675) 521551) (f7 0 1 (-119915) 0 (-109889) 1 148839) (f7 1 (-86373) 1852416 (-109051) 10636 0 0) (f7 (-147564) 1815552 (-147564) 1 54772 (-58475) 0) (f7 1870848 (-147564) (-48021) (-12503) 2 (-147564) 1) (f7 (-147564) 32488 265889 (-24017) (-147564) 2073600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 850498 613068 551737 615317 860577 0) (f7 851611 489164 327276 281756 327276 491986 861500) (f7 612242 327276 197740 172652 197740 327276 618990) (f7 547843 280684 172652 147564 172652 283505 553716) (f7 611742 327276 197740 172652 197740 327276 618740) (f7 849537 489164 327276 280755 327276 490913 856285) (f7 0 851303 613873 549591 616123 858624 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 51200 32768 18432 8192 2048 0) (f7 75776 53248 34816 20480 10240 4096 2048) (f7 81920 59392 40960 26624 16384 10240 8192) (f7 92160 69632 51200 36864 26624 20480 18432) (f7 106496 83968 65536 51200 40960 34816 32768) (f7 124928 102400 83968 69632 59392 53248 51200) (f7 0 124928 106496 92160 81920 75776 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 131159 127063 131159 143447 163927 0) (f7 88136 110679 37185 110679 122967 143064 163544) (f7 110679 98391 (-50105) (-93395) (-47856) 40309 143064) (f7 106583 94295 90199 93912 98008 110296 130776) (f7 110679 98391 93912 89816 93912 106200 126680) (f7 114392 110296 98008 93912 98008 110296 130776) (f7 0 106200 110296 106200 110296 122584 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 33151 37247 41343 53631 18078 0) (f7 16767 12671 (-144384) (-188140) (-148054) 45439 65919) (f7 4479 383 (-274682) (-338869) (-278353) (-147180) 45439) (f7 383 (-3713) 383 (-398511) (-337995) 12671 33151) (f7 4479 (-155001) (-3713) (-339370) (-3713) (-147680) 29055) (f7 16767 12288 0 (-4096) 0 12288 32768) (f7 0 16384 4096 0 (-1824) 16384 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 60069 43383 33372 6588 (-9331) 0) (f7 (-3455) 43383 26697 (-96139) 10829 7492 (-13093)) (f7 43383 (-55351) 16686 (-215633) 817 (-2520) 817) (f7 33372 (-77371) 6674 3337 (-2520) (-5857) (-2520)) (f7 30035 13349 3337 0 (-3337) (-2520) 817) (f7 26697 10012 0 (-3337) 0 3337 (-2520)) (f7 0 13193 3337 0 3337 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 60069 43383 33372 30035 26697 0) (f7 21534 43383 26697 16686 13349 10012 13349) (f7 45903 29217 (-170582) 6674 3337 (-68527) 3337) (f7 35891 19206 (-214105) 3337 (-211856) (-3337) 0) (f7 32554 15868 5857 0 (-168583) 0 3337) (f7 29217 12531 2520 (-817) 0 3337 0) (f7 0 15868 5857 2520 5857 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 (-191446) (-8192) (-58574) 8192 (-201525) 0) (f7 (-192559) (-8192) 0 4047 0 (-8192) (-202449)) (f7 (-8192) 0 8192 (-11264) 5120 0 (-84355)) (f7 0 8192 0 (-27648) 0 2298 (-5894)) (f7 (-77106) 0 8192 0 8192 0 (-84105)) (f7 0 3430 0 8192 0 (-8192) (-197234)) (f7 0 11622 (-79238) (-56428) 8192 (-199572) 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 (-8192) 0 (-19242) (-103221) 0) (f7 16384 8192 0 (-8192) 0 (-3430) (-104145)) (f7 8192 0 (-31744) (-60416) (-31744) 0 8192) (f7 5894 (-2298) 0 8192 0 (-9990) 0) (f7 8192 0 (-5120) 0 (-31744) 0 8192) (f7 (-92182) 8192 0 (-4047) 0 8192 16384) (f7 0 (-93948) (-8192) (-7276) 8192 16384 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 223518 195870 174366 159006 149790 0) (f7 260382 226590 198942 177438 162078 152862 149790) (f7 269598 235806 208158 186654 171294 162078 159006) (f7 284958 251166 223518 202014 186654 177438 174366) (f7 306462 272670 245022 223518 208158 198942 195870) (f7 334110 300318 272670 251166 235806 226590 223518) (f7 0 334110 306462 284958 269598 260382 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 214 2213 (-50167) (-70227) 214 0) (f7 214 (-9002) 214 2213 214 (-9002) (-185850)) (f7 (-9002) 214 9430 (-19242) (-810) 214 (-73901)) (f7 214 9430 18646 (-37674) (-19242) 465 (-2451)) (f7 (-66652) 214 9430 18432 9216 214 (-73650)) (f7 (-173887) (-31114) 214 9216 214 (-9002) (-180635)) (f7 0 214 9216 (-48022) (-9002) 214 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-214) 9002 0 (-9216) (-214) 0) (f7 18218 9002 (-214) (-9216) (-214) 9002 (-87975)) (f7 (-6141) (-214) (-9216) (-68822) (-38102) (-214) (-12889)) (f7 2451 (-465) 0 (-99542) (-68822) (-9430) (-214)) (f7 9002 (-214) 810 (-214) (-38102) (-214) 9002) (f7 (-76012) 9002 (-214) (-2213) (-214) 9002 (-82760)) (f7 0 (-77778) 9002 7003 (-2213) (-214) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 331971 331971 331971 331971 331971 0) (f7 331971 331971 331971 331971 198694 331971 331971) (f7 331971 331971 331971 331971 331971 331971 331971) (f7 331971 143023 14134 331971 16383 331971 331971) (f7 331971 331971 331971 0 331971 331971 331971) (f7 331971 331971 194371 331971 331971 331971 331971) (f7 0 331462 331971 331971 331971 331971 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 287791 287791 287791 287791 287791 0) (f7 287791 287791 287791 1323 287791 287791 284901) (f7 287791 287791 (-16744) 287791 (-14494) 287791 287791) (f7 287791 287791 287791 287791 (-128899) 5506 287791) (f7 287791 287791 287791 287791 (-14744) 287791 287791) (f7 287791 166557 287791 0 287791 174887 287791) (f7 0 285033 287791 287791 287791 287791 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 (-2650) 3072 (-2650) 0 (-18202) 0) (f7 (-7356) (-1633) (-2650) 0 (-5722) (-11444) (-7356)) (f7 (-1633) (-91721) (-186712) (-5722) 0 (-86660) (-1633)) (f7 4089 (-1633) 4089 0 4089 (-119304) (-12773)) (f7 (-1633) (-7356) (-1633) 4089 (-186481) 4089 (-1633)) (f7 (-7356) (-1633) 4089 (-1633) (-7356) (-1633) (-16585)) (f7 0 (-17508) 9811 4089 (-1633) 4089 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-11444) (-5722) (-11444) (-20239) (-11444) 0) (f7 0 (-5722) 0 (-5722) (-11444) (-5722) 0) (f7 (-5722) (-11444) (-5722) (-567787) (-5722) 0 (-78031)) (f7 0 (-5722) (-503951) (-5722) (-11444) (-5722) (-112722)) (f7 (-74810) (-1633) (-426353) (-1633) (-427176) (-308489) (-5722)) (f7 0 4089 (-1633) (-7356) (-4706) (-159520) 0) (f7 0 (-1633) (-7356) (-4706) (-10428) (-4706) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 63290 65647 66336 65551 27516 0) (f7 61718 62504 63290 (-11327) 63290 64075 63290) (f7 62504 63290 62504 63290 62504 63290 64075) (f7 63290 (-14466) 63290 64075 63290 64075 63290) (f7 62504 63290 (-67438) 63290 64075 63290 62504) (f7 61718 62504 63290 (-11092) 63194 62408 61718) (f7 0 63290 62504 61718 62408 61622 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 153135 152349 153038 152253 151467 0) (f7 153038 152253 151467 152253 151467 152253 153038) (f7 152253 151467 150681 151467 152253 40759 152253) (f7 151467 0 (-130184) 152253 151467 152253 151467) (f7 150681 151467 152253 151467 152253 151467 152253) (f7 151467 150681 149992 149206 149896 150681 153038) (f7 0 149992 149206 148421 149110 149896 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-2822) (-50534) (-36819) (-52783) (-155195) 0) (f7 (-146229) (-14086) (-2822) (-4919) (-2822) (-14086) (-156118)) (f7 (-4317) (-2822) (-16134) (-2822) 8442 (-2822) (-56457)) (f7 (-32925) 1827 (-2822) (-61190) (-38662) (-6668) (-15311)) (f7 (-14086) (-2822) (-11264) (-2822) 8442 (-2822) (-14086)) (f7 (-144155) (-11264) 0 (-3918) (-2822) (-14086) (-150903)) (f7 0 0 (-11264) (-15182) (-14086) (-25350) 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 25350 9990 15182 11264 0 0) (f7 25350 14086 2822 3918 0 11264 (-58730)) (f7 14086 2822 (-53914) 0 11264 (-3738) 14086) (f7 15311 6668 2822 14086 2822 (-19872) 9437) (f7 14086 2822 (-8442) 0 14086 2822 4317) (f7 (-46767) 14086 2822 4919 2822 14086 0) (f7 0 (-48534) 14086 13562 6935 2822 0)
private def a0 : Fin 7 → ℤ := f7 200799 198852 192607 190660 188713 154915 184818
private def a1 : Fin 7 → ℤ := f7 10139 8192 1947 0 (-1947) (-3895) (-5842)
private def a2 : Fin 7 → ℤ := f7 0 (-1947) (-19380) (-10139) (-12087) (-14034) (-15981)
private def a3 : Fin 7 → ℤ := f7 41581 39634 34514 31442 29495 27547 25600
private def b0 : Fin 7 → ℤ := f7 (-4093) (-3069) (-22315) 0 12 8192 9216
private def b1 : Fin 7 → ℤ := f7 9725 10749 11773 13819 16891 17915 18939
private def b2 : Fin 7 → ℤ := f7 (-13309) (-11775) (-10751) (-9216) (-16216) (-1024) 0
private def b3 : Fin 7 → ℤ := f7 (-7165) (-5120) (-66367) (-3072) (-61314) 5120 3961
private def a4 : Fin 7 → ℤ := f7 7817 3035 8914 3286 9164 4383 10262
private def a5 : Fin 7 → ℤ := f7 (-2445) (-7226) (-1348) (-6976) (-1097) (-5879) 0
private def a6 : Fin 7 → ℤ := f7 24884 22836 21038 23086 21289 23337 28457
private def a7 : Fin 7 → ℤ := f7 (-29444) (-31242) (-74736) (-31242) (-77044) (-30991) (-25969)
private def b4 : Fin 7 → ℤ := f7 113928 90362 114928 108307 112678 106057 113678
private def b5 : Fin 7 → ℤ := f7 99201 115049 122670 116049 120420 113799 121420
private def b6 : Fin 7 → ℤ := f7 (-13361) (-16384) (-18432) (-18633) (-20681) (-18633) (-19235)
private def b7 : Fin 7 → ℤ := f7 18432 15409 (-33010) 7217 (-31344) 13160 18182
private def a8 : Fin 7 → ℤ := f7 75586 72514 72872 30090 28965 29323 36182
private def a9 : Fin 7 → ℤ := f7 (-76089) (-75374) (-78446) (-78088) (-81160) (-74301) (-73943)
private def a10 : Fin 7 → ℤ := f7 0 715 (-2357) (-1999) (-1284) 1788 2146
private def a11 : Fin 7 → ℤ := f7 0 715 (-2357) (-5429) (-2357) 1788 2146
private def b8 : Fin 7 → ℤ := f7 3689 (-52899) 3689 (-41368) 867 0 3072
private def b9 : Fin 7 → ℤ := f7 41733 40866 36707 35840 34972 38044 36090
private def b10 : Fin 7 → ℤ := f7 (-34355) (-35223) (-39382) (-40249) (-41116) (-38044) (-40229)
private def b11 : Fin 7 → ℤ := f7 3072 2205 (-9609) (-6761) (-3689) (-617) (-2572)
private def a12 : Fin 7 → ℤ := f7 (-90048) (-91380) (-93428) (-92865) (-91586) (-90307) (-92355)
private def a13 : Fin 7 → ℤ := f7 81913 79865 77817 79096 80375 80938 78890
private def a14 : Fin 7 → ℤ := f7 60363 13039 35018 24778 18634 12038 10442
private def b12 : Fin 7 → ℤ := f7 1665 3331 0 1665 (-1665) 0 1665
private def b13 : Fin 7 → ℤ := f7 (-1665) 0 (-3331) (-1665) (-4996) (-3331) (-1665)
private def b14 : Fin 7 → ℤ := f7 0 2048 7809 13953 11905 10942 20097
private def a15 : Fin 7 → ℤ := f7 (-3871) (-3449) (-2299) (-1150) 0 1150 1571
private def a16 : Fin 7 → ℤ := f7 (-2299) (-1150) (-728) 422 1571 2721 3871
private def a17 : Fin 7 → ℤ := f7 (-205611) (-204040) (-204040) (-204040) (-204040) (-204040) (-204040)
private def a18 : Fin 7 → ℤ := f7 0 (-10351) 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 204040 204040 204040 204040 204040 204040 204040
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 1265 0 (-1265) (-2531) (-3796) (-5061) (-5483)
private def b16 : Fin 7 → ℤ := f7 473177 471912 470647 469382 468116 466851 466429
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b18 : Fin 7 → ℤ := f7 (-467695) (-467695) (-467695) (-467695) (-467695) (-467695) (-467695)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 13826 10351 6626 3805 6877 0 13021
private def a23 : Fin 7 → ℤ := f7 (-9546) (-13271) (-16745) (-32390) (-16495) (-13423) (-10351)
private def a24 : Fin 7 → ℤ := f7 6949 3475 0 (-3072) 0 3072 6144
private def a25 : Fin 7 → ℤ := f7 3446 3446 3446 3446 3446 3446 1522
private def a26 : Fin 7 → ℤ := f7 (-3849) (-12478) (-5773) (-5773) (-5773) (-5773) (-5773)
private def a27 : Fin 7 → ℤ := f7 96240 94316 94316 94316 94316 94316 94316
private def a28 : Fin 7 → ℤ := f7 (-96240) (-94316) (-94316) (-94316) (-94316) (-94316) (-103937)
private def b22 : Fin 7 → ℤ := f7 12614 1749 211 (-2976) (-1488) 0 1488
private def b23 : Fin 7 → ℤ := f7 4838 0 (-3722) (-6374) (-4886) (-3398) (-1910)
private def b24 : Fin 7 → ℤ := f7 15590 12403 3187 0 1488 2976 4464
private def b25 : Fin 7 → ℤ := f7 (-43530) (-9331) (-9331) (-9331) (-9331) (-9331) (-9446)
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 (-2844) (-2059) (-1029) 0 801 (-1293) (-507)
private def a30 : Fin 7 → ℤ := f7 1308 (-786) 0 801 1830 2860 3645
private def a31 : Fin 7 → ℤ := f7 (-45564) (-2753) 2367 0 1798 (-2422) (-6642)
private def a32 : Fin 7 → ℤ := f7 0 (-4220) (-7525) (-5727) (-8094) (-2974) 2146
private def b29 : Fin 7 → ℤ := f7 7243 6166 5090 4013 2936 0 (-1077)
private def b30 : Fin 7 → ℤ := f7 8641 7564 4628 3551 2475 1398 321
private def b31 : Fin 7 → ℤ := f7 43464 45193 46921 47543 46921 42371 0
private def b32 : Fin 7 → ℤ := f7 (-38649) (-43769) (-48319) (-48941) (-48319) (-46921) (-45193)
private def a33 : Fin 7 → ℤ := f7 (-15961) (-1251) (-1001) (-751) (-500) (-250) 0
private def a34 : Fin 7 → ℤ := f7 (-1251) (-1001) (-751) (-500) (-250) 0 250
private def a35 : Fin 7 → ℤ := f7 (-500) (-250) 0 250 500 751 1001
private def a36 : Fin 7 → ℤ := f7 751 1001 1251 1501 1752 2002 2252
private def a37 : Fin 7 → ℤ := f7 (-1501) (-1251) (-1001) (-751) (-500) (-250) 0
private def a38 : Fin 7 → ℤ := f7 0 250 500 751 1001 1251 1501
private def a39 : Fin 7 → ℤ := f7 236969 237219 237469 237720 237970 238220 238470
private def a40 : Fin 7 → ℤ := f7 (-239722) (-239471) (-244614) (-246662) (-244614) (-238470) (-238220)
private def b33 : Fin 7 → ℤ := f7 0 (-19007) (-2249) (-6063) (-4499) (-5623) (-23000)
private def b34 : Fin 7 → ℤ := f7 1125 0 (-1125) (-2249) (-3374) (-4499) (-15981)
private def b35 : Fin 7 → ℤ := f7 5623 4499 3374 2249 250 0 (-3173)
private def b36 : Fin 7 → ℤ := f7 7873 6748 5623 2451 (-722) (-3895) (-5019)
private def b37 : Fin 7 → ℤ := f7 5623 4499 (-8690) 2249 (-9274) 0 (-1125)
private def b38 : Fin 7 → ℤ := f7 4499 3374 2249 1125 0 (-1125) (-53736)
private def b39 : Fin 7 → ℤ := f7 (-293787) (-294912) (-296037) (-297161) (-298286) (-299411) (-300535)
private def b40 : Fin 7 → ℤ := f7 292663 291538 290413 289289 288164 287039 285915
private def a41 : Fin 7 → ℤ := f7 (-250) 0 (-1024) (-774) (-1024) 1073 823
private def a42 : Fin 7 → ℤ := f7 0 250 (-774) (-524) (-774) 1323 1073
private def a43 : Fin 7 → ℤ := f7 0 (-250) (-774) (-1024) (-5019) 823 1073
private def b41 : Fin 7 → ℤ := f7 4769 3846 2922 1999 0 1024 (-51587)
private def b42 : Fin 7 → ℤ := f7 (-52663) (-53586) (-54509) (-55433) (-59122) (-56408) (-58407)
private def b43 : Fin 7 → ℤ := f7 4821 2822 1898 975 (-3774) 0 (-1053)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a35 (xIdx s) + b35 (yIdx s)
  | 5 => a1 (xIdx s) + b1 (yIdx s)
  | 6 => a17 (xIdx s) + a25 (xIdx s) + b17 (yIdx s) + b25 (yIdx s)
  | 7 => a6 (xIdx s) + b6 (yIdx s)
  | 8 => a9 (xIdx s) + b9 (yIdx s)
  | 9 => a14 (xIdx s) + a36 (xIdx s) + b14 (yIdx s) + b36 (yIdx s)
  | 10 => a31 (xIdx s) + b31 (yIdx s)
  | 11 => m0 s + a0 (xIdx s) + b0 (yIdx s)
  | 12 => a41 (xIdx s) + b41 (yIdx s)
  | 13 => a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 14 => m1 s + a33 (xIdx s) + b33 (yIdx s)
  | 15 => m3 s + a4 (xIdx s) + b4 (yIdx s)
  | 16 => m5 s
  | 17 => m7 s + a2 (xIdx s) + a8 (xIdx s) + b2 (yIdx s) + b8 (yIdx s)
  | 18 => m8 s
  | 19 => m10 s + a12 (xIdx s) + a37 (xIdx s) + b12 (yIdx s) + b37 (yIdx s)
  | 20 => m12 s + a15 (xIdx s) + a26 (xIdx s) + b15 (yIdx s) + b26 (yIdx s)
  | 21 => m14 s + a29 (xIdx s) + b29 (yIdx s)
  | 22 => m16 s
  | 24 => a38 (xIdx s) + b38 (yIdx s)
  | 25 => a42 (xIdx s) + b42 (yIdx s)
  | 26 => a10 (xIdx s) + b10 (yIdx s)
  | 27 => a19 (xIdx s) + a23 (xIdx s) + b19 (yIdx s) + b23 (yIdx s)
  | 31 => m4 s + a5 (xIdx s) + b5 (yIdx s)
  | 32 => a32 (xIdx s) + b32 (yIdx s)
  | 33 => m6 s
  | 34 => a20 (xIdx s) + a27 (xIdx s) + a39 (xIdx s) + b20 (yIdx s) + b27 (yIdx s) + b39 (yIdx s)
  | 37 => m9 s
  | 38 => a43 (xIdx s) + b43 (yIdx s)
  | 39 => m11 s + a7 (xIdx s) + a13 (xIdx s) + a40 (xIdx s) + b7 (yIdx s) + b13 (yIdx s) + b40 (yIdx s)
  | 41 => m13 s + a3 (xIdx s) + a16 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b16 (yIdx s) + b24 (yIdx s)
  | 43 => m15 s + a30 (xIdx s) + b30 (yIdx s)
  | 44 => m2 s + a11 (xIdx s) + a34 (xIdx s) + b11 (yIdx s) + b34 (yIdx s)
  | 45 => m17 s
  | 48 => a21 (xIdx s) + a28 (xIdx s) + b21 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 23 && i.val != 29 && i.val != 35 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_12_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 512 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 1024 * ((-6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 106583 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 834 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 21 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_18_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 768 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 146718 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 619762 := by decide +kernel
private lemma b2_21_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 1430 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -7351 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 196 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 214765 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(11, a0, 6, fun _ => 0), (5, a1, (-6), fun _ => 0), (17, a2, 0, fun _ => 0), (41, a3, 0, fun s => 256 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 221481 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a4, (-6), fun _ => 0), (31, a5, 0, fun s => 189 * s ^ 2), (7, a6, 6, fun _ => 0), (39, a7, 0, fun s => 512 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 26 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, a8, 6, fun _ => 0), (8, a9, 0, fun _ => 0), (26, a10, 0, fun _ => 0), (44, a11, 0, fun s => 768 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a12, 0, fun _ => 0), (39, a13, 0, fun s => 1024 * s ^ 2), (9, a14, (-6), fun s => 512 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a15, 0, fun _ => 0), (41, a16, 0, fun s => 105 * s ^ 2), (6, a17, 0, fun _ => 0), (13, a18, 0, fun _ => 0), (27, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 2 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 0, fun _ => 0), (27, a23, 0, fun _ => 0), (41, a24, 0, fun s => 768 * s ^ 2), (6, a25, 0, fun _ => 0), (20, a26, 0, fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 481 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, 0, fun _ => 0), (43, a30, 0, fun s => 1083 * s ^ 2), (10, a31, 0, fun _ => 0), (32, a32, 0, fun s => 1280 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -4923 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a33, (-6), fun _ => 0), (44, a34, 0, fun _ => 0), (4, a35, 0, fun _ => 0), (9, a36, 0, fun _ => 0), (19, a37, 0, fun _ => 0), (24, a38, 0, fun _ => 0), (34, a39, 0, fun _ => 0), (39, a40, 0, fun s => 512 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 3 := by decide +kernel
private def sx8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a41, 0, fun _ => 0), (25, a42, 0, fun _ => 0), (38, a43, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_8_ok : getL (dpList sx8 0 1) 0 ≤ 299 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(11, b0, (-6), fun _ => 0), (5, b1, 6, fun _ => 0), (17, b2, 0, fun _ => 0), (41, b3, 0, fun s => 256 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 12798 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b4, (-6), fun _ => 0), (31, b5, 0, fun s => 189 * s ^ 2), (7, b6, 6, fun _ => 0), (39, b7, 0, fun s => 512 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 233365 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, b8, (-6), fun _ => 0), (8, b9, 0, fun _ => 0), (26, b10, 0, fun _ => 0), (44, b11, 0, fun s => 768 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 3073 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b12, 0, fun _ => 0), (39, b13, 0, fun s => 1024 * s ^ 2), (9, b14, 6, fun s => 512 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b15, 0, fun _ => 0), (41, b16, 0, fun s => 105 * s ^ 2), (6, b17, 0, fun _ => 0), (13, b18, 0, fun _ => 0), (27, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 7 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, 0, fun _ => 0), (27, b23, 0, fun _ => 0), (41, b24, 0, fun s => 768 * s ^ 2), (6, b25, 0, fun _ => 0), (20, b26, 0, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1488 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, 0, fun _ => 0), (43, b30, 0, fun s => 1083 * s ^ 2), (10, b31, 0, fun _ => 0), (32, b32, 0, fun s => 1280 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 6168 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b33, 6, fun _ => 0), (44, b34, 0, fun _ => 0), (4, b35, 0, fun _ => 0), (9, b36, 0, fun _ => 0), (19, b37, 0, fun _ => 0), (24, b38, 0, fun _ => 0), (34, b39, 0, fun _ => 0), (39, b40, 0, fun s => 512 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 2 := by decide +kernel
private def sy8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b41, 0, fun _ => 0), (25, b42, 0, fun _ => 0), (38, b43, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_8_ok : getL (dpList sy8 0 1) 0 ≤ -51587 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 6481323 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 21298184 := by decide +kernel
theorem bound (q : Equiv.Perm (Fin 49)) (hq23 : q 23 = 48) (hq29 : q 29 = 6) (hq35 : q 35 = 42) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 128 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 27779507 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_12 : m0 (q 11) - 512 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ 0 := by
    have hb := b2_12_ok (q 11) (hokS 11 (by decide))
    rw [Sx_12, Sy_12, hq23, hq35, hq47, Xf_48, Xf_42, Xf_0, Yf_48, Yf_42, Yf_0]; linarith
  have h2d_15 : (m1 (q 14) + m2 (q 44)) - 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 106583 := by
    have hne : q 14 ≠ q 44 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 44) hne (hokS 14 (by decide)) (hokS 44 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (-6 + X (q 14) + X (q 44)) ^ 2 + (6 + Y (q 14) + Y (q 44)) ^ 2 := by
      rw [Sx_15, Sy_15, hq29, Xf_6, Yf_6]; try ring
    rw [heq]; linarith
  have h2d_16 : (m3 (q 15) + m4 (q 31)) - 834 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 21 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m5 (q 16) + m6 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_18 : m7 (q 17) - 768 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ 146718 := by
    have hb := b2_18_ok (q 17) (hokS 17 (by decide))
    rw [Sx_18, Sy_18, hq35, Xf_42, Yf_42]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m10 (q 19) + m11 (q 39)) - 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 619762 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : (m12 (q 20) + m13 (q 41)) - 1430 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ -7351 := by
    have hne : q 20 ≠ q 41 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_21_ok (q 20) (q 41) hne (hokS 20 (by decide)) (hokS 41 (by decide))
    have heq : (Sx q 21 ^ 2 + Sy q 21 ^ 2) = (0 + X (q 20) + X (q 41)) ^ 2 + (0 + Y (q 20) + Y (q 41)) ^ 2 := by
      rw [Sx_21, Sy_21]; try ring
    rw [heq]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 196 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 214765 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 11) + a1 (xq 5) + a2 (xq 17) + a3 (xq 41)) - (256 * Sx q 6 ^ 2) ≤ 221481 := by
    convert chainVal_zero_le_dpList xq sx0 221481 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq23, hq29, hq35, hq47, Xf_48, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a4 (xq 15) + a5 (xq 31) + a6 (xq 7) + a7 (xq 39)) - (189 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2) ≤ 26 := by
    convert chainVal_zero_le_dpList xq sx1 26 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_2 : (a8 (xq 17) + a9 (xq 8) + a10 (xq 26) + a11 (xq 44)) - (768 * Sx q 9 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx2 1 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq35, Xf_42]; ring
  have hcx_3 : (a12 (xq 19) + a13 (xq 39) + a14 (xq 9)) - (1024 * Sx q 20 ^ 2 + 512 * Sx q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, Xf_6]; ring
  have hcx_4 : (a15 (xq 20) + a16 (xq 41) + a17 (xq 6) + a18 (xq 13) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) - (105 * Sx q 21 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx4 2 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_21]; ring
  have hcx_5 : (a22 (xq 13) + a23 (xq 27) + a24 (xq 41) + a25 (xq 6) + a26 (xq 20) + a27 (xq 34) + a28 (xq 48)) - (768 * Sx q 14 ^ 2 + 481 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7]; ring
  have hcx_6 : (a29 (xq 21) + a30 (xq 43) + a31 (xq 10) + a32 (xq 32)) - (1083 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2) ≤ -4923 := by
    convert chainVal_zero_le_dpList xq sx6 (-4923) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_7 : (a33 (xq 14) + a34 (xq 44) + a35 (xq 4) + a36 (xq 9) + a37 (xq 19) + a38 (xq 24) + a39 (xq 34) + a40 (xq 39)) - (512 * Sx q 5 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx7 3 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq29, Xf_6]; ring
  have hcx_8 : (a41 (xq 12) + a42 (xq 25) + a43 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ 299 := by
    convert chainVal_zero_le_dpList xq sx8 299 dpX_8_ok using 1
    simp only [sx8, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 11) + b1 (yq 5) + b2 (yq 17) + b3 (yq 41)) - (256 * Sy q 6 ^ 2) ≤ 12798 := by
    convert chainVal_zero_le_dpList yq sy0 12798 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq23, hq29, hq35, hq47, Yf_48, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b4 (yq 15) + b5 (yq 31) + b6 (yq 7) + b7 (yq 39)) - (189 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2) ≤ 233365 := by
    convert chainVal_zero_le_dpList yq sy1 233365 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_2 : (b8 (yq 17) + b9 (yq 8) + b10 (yq 26) + b11 (yq 44)) - (768 * Sy q 9 ^ 2) ≤ 3073 := by
    convert chainVal_zero_le_dpList yq sy2 3073 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq35, Yf_42]; ring
  have hcy_3 : (b12 (yq 19) + b13 (yq 39) + b14 (yq 9)) - (1024 * Sy q 20 ^ 2 + 512 * Sy q 10 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, Yf_6]; ring
  have hcy_4 : (b15 (yq 20) + b16 (yq 41) + b17 (yq 6) + b18 (yq 13) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) - (105 * Sy q 21 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy4 7 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_21]; ring
  have hcy_5 : (b22 (yq 13) + b23 (yq 27) + b24 (yq 41) + b25 (yq 6) + b26 (yq 20) + b27 (yq 34) + b28 (yq 48)) - (768 * Sy q 14 ^ 2) ≤ 1488 := by
    convert chainVal_zero_le_dpList yq sy5 1488 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_14]; ring
  have hcy_6 : (b29 (yq 21) + b30 (yq 43) + b31 (yq 10) + b32 (yq 32)) - (1083 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2) ≤ 6168 := by
    convert chainVal_zero_le_dpList yq sy6 6168 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_7 : (b33 (yq 14) + b34 (yq 44) + b35 (yq 4) + b36 (yq 9) + b37 (yq 19) + b38 (yq 24) + b39 (yq 34) + b40 (yq 39)) - (512 * Sy q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy7 2 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq29, Yf_6]; ring
  have hcy_8 : (b41 (yq 12) + b42 (yq 25) + b43 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ -51587 := by
    convert chainVal_zero_le_dpList yq sy8 (-51587) dpY_8_ok using 1
    simp only [sy8, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 11)) + (m1 (q 14) + m2 (q 44)) + (m3 (q 15) + m4 (q 31)) + (m5 (q 16) + m6 (q 33)) + (m7 (q 17)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 19) + m11 (q 39)) + (m12 (q 20) + m13 (q 41)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 11) + a1 (xq 5) + a2 (xq 17) + a3 (xq 41)) + (a4 (xq 15) + a5 (xq 31) + a6 (xq 7) + a7 (xq 39)) + (a8 (xq 17) + a9 (xq 8) + a10 (xq 26) + a11 (xq 44)) + (a12 (xq 19) + a13 (xq 39) + a14 (xq 9)) + (a15 (xq 20) + a16 (xq 41) + a17 (xq 6) + a18 (xq 13) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 27) + a24 (xq 41) + a25 (xq 6) + a26 (xq 20) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 43) + a31 (xq 10) + a32 (xq 32)) + (a33 (xq 14) + a34 (xq 44) + a35 (xq 4) + a36 (xq 9) + a37 (xq 19) + a38 (xq 24) + a39 (xq 34) + a40 (xq 39)) + (a41 (xq 12) + a42 (xq 25) + a43 (xq 38)) + (b0 (yq 11) + b1 (yq 5) + b2 (yq 17) + b3 (yq 41)) + (b4 (yq 15) + b5 (yq 31) + b6 (yq 7) + b7 (yq 39)) + (b8 (yq 17) + b9 (yq 8) + b10 (yq 26) + b11 (yq 44)) + (b12 (yq 19) + b13 (yq 39) + b14 (yq 9)) + (b15 (yq 20) + b16 (yq 41) + b17 (yq 6) + b18 (yq 13) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 27) + b24 (yq 41) + b25 (yq 6) + b26 (yq 20) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 43) + b31 (yq 10) + b32 (yq 32)) + (b33 (yq 14) + b34 (yq 44) + b35 (yq 4) + b36 (yq 9) + b37 (yq 19) + b38 (yq 24) + b39 (yq 34) + b40 (yq 39)) + (b41 (yq 12) + b42 (yq 25) + b43 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a35 (xq 4) + b35 (yq 4)) + (a1 (xq 5) + b1 (yq 5)) + (a17 (xq 6) + a25 (xq 6) + b17 (yq 6) + b25 (yq 6)) + (a6 (xq 7) + b6 (yq 7)) + (a9 (xq 8) + b9 (yq 8)) + (a14 (xq 9) + a36 (xq 9) + b14 (yq 9) + b36 (yq 9)) + (a31 (xq 10) + b31 (yq 10)) + (m0 (q 11) + a0 (xq 11) + b0 (yq 11)) + (a41 (xq 12) + b41 (yq 12)) + (a18 (xq 13) + a22 (xq 13) + b18 (yq 13) + b22 (yq 13)) + (m1 (q 14) + a33 (xq 14) + b33 (yq 14)) + (m3 (q 15) + a4 (xq 15) + b4 (yq 15)) + (m5 (q 16)) + (m7 (q 17) + a2 (xq 17) + a8 (xq 17) + b2 (yq 17) + b8 (yq 17)) + (m8 (q 18)) + (m10 (q 19) + a12 (xq 19) + a37 (xq 19) + b12 (yq 19) + b37 (yq 19)) + (m12 (q 20) + a15 (xq 20) + a26 (xq 20) + b15 (yq 20) + b26 (yq 20)) + (m14 (q 21) + a29 (xq 21) + b29 (yq 21)) + (m16 (q 22)) + 0 + (a38 (xq 24) + b38 (yq 24)) + (a42 (xq 25) + b42 (yq 25)) + (a10 (xq 26) + b10 (yq 26)) + (a19 (xq 27) + a23 (xq 27) + b19 (yq 27) + b23 (yq 27)) + 0 + 0 + 0 + (m4 (q 31) + a5 (xq 31) + b5 (yq 31)) + (a32 (xq 32) + b32 (yq 32)) + (m6 (q 33)) + (a20 (xq 34) + a27 (xq 34) + a39 (xq 34) + b20 (yq 34) + b27 (yq 34) + b39 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a43 (xq 38) + b43 (yq 38)) + (m11 (q 39) + a7 (xq 39) + a13 (xq 39) + a40 (xq 39) + b7 (yq 39) + b13 (yq 39) + b40 (yq 39)) + 0 + (m13 (q 41) + a3 (xq 41) + a16 (xq 41) + a24 (xq 41) + b3 (yq 41) + b16 (yq 41) + b24 (yq 41)) + 0 + (m15 (q 43) + a30 (xq 43) + b30 (yq 43)) + (m2 (q 44) + a11 (xq 44) + a34 (xq 44) + b11 (yq 44) + b34 (yq 44)) + (m17 (q 45)) + 0 + 0 + (a21 (xq 48) + a28 (xq 48) + b21 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (512 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 834 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 768 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 1430 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 196 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 256 * Sx q 6 ^ 2 + 189 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 768 * Sx q 9 ^ 2 + 1024 * Sx q 20 ^ 2 + 512 * Sx q 10 ^ 2 + 105 * Sx q 21 ^ 2 + 768 * Sx q 14 ^ 2 + 481 * Sx q 7 ^ 2 + 1083 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 256 * Sy q 6 ^ 2 + 189 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 768 * Sy q 9 ^ 2 + 1024 * Sy q 20 ^ 2 + 512 * Sy q 10 ^ 2 + 105 * Sy q 21 ^ 2 + 768 * Sy q 14 ^ 2 + 1083 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 0 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 21), sq_nonneg (Sy q 21), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_15, h2d_16, h2d_17, h2d_18, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-14728) (-13960) (-13704) (-12565) (-13343) (-9909) 1) (f7 (-9965) (-11334) (-16045) (-13045) 1 (-13474) (-8289)) (f7 1 1 (-20049) 2 (-25135) 1 1) (f7 1 0 57888 1 0 (-11341) 0) (f7 (-14728) 56736 (-14728) (-12504) 0 0 (-25129)) (f7 1 (-14728) 0 (-20447) 1 (-14728) 59040) (f7 (-14728) (-18741) 1 (-23720) (-14728) 64800 0)
private def V : Fin 49 → ℤ := f49 (f7 0 36767 29326 27341 29321 36897 0) (f7 36783 25454 20325 18896 20325 25506 36925) (f7 29296 20325 16296 15512 16296 20325 29434) (f7 27283 18888 15512 14728 15512 18940 27415) (f7 29296 20330 16296 15512 16296 20330 29439) (f7 36782 25459 20335 18895 20330 25506 36919) (f7 0 36827 29386 27335 29381 36969 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-9523) (-7705) 0 0) (f7 0 0 0 (-11329) (-9512) 0 0) (f7 0 0 (-7785) 0 0 (-4014) 0) (f7 0 0 0 (-5221) 0 0 0) (f7 0 0 0 (-760) 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-11211) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-17676) 0 0 0 0) (f7 0 (-7271) 0 (-15309) 0 0 0) (f7 (-5) 0 (-9477) 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 165 41 0 41 0 0) (f7 331 124 0 (-41) 0 41 (-83)) (f7 289 83 (-41) (-83) (-41) (-83) (-41)) (f7 331 (-2058) 0 (-41) (-83) (-2184) (-83)) (f7 295 248 124 (-5046) (-3809) (-83) (-41)) (f7 661 455 248 124 83 41 83) (f7 0 661 455 331 289 248 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 248 124 83 124 83 0) (f7 413 207 (-3294) 41 0 41 83) (f7 367 248 124 0 (-41) 0 41) (f7 496 289 165 (-10127) 0 (-41) 0) (f7 620 (-3273) (-6793) 83 (-6798) 0 41) (f7 827 537 331 207 165 124 165) (f7 0 744 537 (-52) 372 331 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 636 508 636 1020 1660 0) (f7 380 (-4) (-1621) (-2425) 380 1020 1664) (f7 (-4) (-388) (-516) (-388) (-4) (-1597) 1024) (f7 (-132) (-3100) (-6469) (-516) (-6424) (-2459) 640) (f7 (-4) (-2296) (-516) (-640) (-512) (-1603) 512) (f7 (-388) (-260) (-384) (-512) (-384) 0 (-715)) (f7 0 (-388) (-4) (-128) 0 384 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 1024 1152 1536 1920 2560 0) (f7 508 384 (-4477) (-5227) 1280 (-1691) 2560) (f7 124 0 128 512 896 (-4381) 253) (f7 (-4) (-128) (-9675) 384 512 896 1536) (f7 124 0 128 (-9714) 128 512 248) (f7 508 380 0 (-128) 0 384 1024) (f7 0 512 128 0 128 512 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 309 1063 747 642 738 0) (f7 1590 1063 536 220 (-2301) 211 (-346)) (f7 1063 536 220 (-6786) (-201) (-105) 0) (f7 747 220 (-96) (-8131) (-6763) (-211) (-105)) (f7 642 (-2314) (-5408) (-6781) (-201) (-1754) 0) (f7 747 220 (-96) (-201) (-96) 211 316) (f7 0 325 9 (-96) 9 115 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 320 1054 738 632 738 0) (f7 1379 852 (-2296) 211 105 211 316) (f7 152 325 (-5413) (-105) (-211) (-105) 0) (f7 536 9 (-6752) (-8125) (-6757) (-211) (-105)) (f7 431 (-96) (-412) (-518) (-5413) (-307) 0) (f7 536 9 (-307) (-412) (-307) 0 105) (f7 0 325 9 (-96) 9 105 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 6204 5948 4373 6460 0 0) (f7 115 6339 6204 6338 6204 4911 (-28)) (f7 6455 6204 6450 5833 6450 6204 3576) (f7 6199 6455 6706 6450 5833 6293 6437) (f7 5943 6199 6450 6706 6450 6199 3571) (f7 6199 6340 6199 6450 6199 6288 6437) (f7 0 70 3623 6199 3628 (-71) 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-11758) (-11669) (-11925) (-11669) (-15057) 0) (f7 (-14943) (-12014) (-11925) (-12176) (-11925) (-12066) (-11925)) (f7 (-11907) (-11925) (-12176) (-13832) (-12176) (-11925) (-11669)) (f7 (-12163) (-12019) (-11920) (-12176) (-13832) (-12220) (-11925)) (f7 (-11907) (-11930) (-12176) (-11920) (-12176) (-11930) (-12639)) (f7 (-14942) (-11674) (-11930) (-12064) (-11930) (-12066) (-11925)) (f7 0 (-14987) (-12586) (-12215) (-11674) (-11930) 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 5 3 0 (-3) 0 0) (f7 0 3 0 3 0 (-3) (-5)) (f7 3 5 3 0 3 0 (-3)) (f7 5 (-4621) (-8688) 3 (-8903) 3 0) (f7 8 5 3 (-8966) 3 5 3) (f7 11 (-1683) (-4002) 3 0 3 5) (f7 0 5 3 0 (-3) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-3) 0 (-3) (-5) (-8) 0) (f7 (-7) (-5) (-3) (-5) (-9398) (-4834) (-13)) (f7 (-5) (-9545) (-5) (-3) (-15124) (-8) (-11)) (f7 (-3) (-5) (-3) 0 (-3) (-5) (-8)) (f7 0 (-3) (-5) (-3) (-5) (-7138) (-5)) (f7 3 0 (-3) (-5) (-3) (-5) (-3)) (f7 0 (-3) 0 (-3) (-5) (-8) 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 11842 9409 10035 11680 11610 0) (f7 6033 11554 11610 11680 11610 11322 5890) (f7 11322 11610 11898 11968 11680 11610 11322) (f7 11605 11893 11968 11680 11392 11680 9960) (f7 11893 11605 11893 11968 11680 11605 11317) (f7 6034 10556 11605 11893 11605 11502 5897) (f7 0 11029 9349 11605 9354 5847 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 (-14095) (-11886) (-11605) (-11881) (-11029) 0) (f7 (-11214) (-11502) (-11605) (-11920) (-11605) (-11317) (-14253)) (f7 (-11317) (-11605) (-11680) (-13768) (-11893) (-11605) (-11893)) (f7 (-11392) (-11680) (-11392) (-11680) (-13768) (-11964) (-11605)) (f7 (-11322) (-11610) (-12808) (-13768) (-12808) (-11610) (-11322)) (f7 (-11034) (-11322) (-11610) (-11680) (-11610) (-11554) (-14247)) (f7 0 (-14155) (-11680) (-11392) (-11554) (-11842) 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 4612 4612 4612 4612 4612 0) (f7 4612 4612 4612 4612 4612 4612 4612) (f7 4612 0 4612 4612 4612 4612 4612) (f7 4612 4612 (-4686) (-6478) 4612 4612 4612) (f7 4612 375 4612 4612 4612 4612 4612) (f7 4612 4612 4612 4612 70 4612 4612) (f7 0 4612 4612 4612 4612 4612 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-9439) 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-9444) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-14749) (-16477) (-17821) (-18781) (-19357) 0) (f7 (-12445) (-14557) (-16285) (-17629) (-18589) (-19165) (-19357)) (f7 (-11869) (-13981) (-15709) (-17053) (-18013) (-18589) (-18781)) (f7 (-10909) (-13021) (-14749) (-16093) (-17053) (-17629) (-17821)) (f7 (-9565) (-11677) (-13405) (-14749) (-15709) (-16285) (-16477)) (f7 (-7837) (-9949) (-11677) (-13021) (-13981) (-14557) (-14749)) (f7 0 (-7837) (-9565) (-10909) (-11869) (-12445) 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 (-8368) (-8368) (-8367) (-8366) (-8366) 0) (f7 (-8369) (-8369) (-8368) (-8367) (-8367) (-8366) (-9460)) (f7 (-8369) (-8368) (-8368) (-8368) (-12371) (-8366) (-8365)) (f7 (-8368) (-8367) (-8368) (-15077) (-13728) (-8367) (-8367)) (f7 (-8367) (-8367) (-8368) (-8368) (-8368) (-8368) (-8368)) (f7 (-8367) (-8367) (-8368) (-8368) (-8368) (-8368) (-8368)) (f7 0 (-8368) (-8368) (-8368) (-8367) (-8368) 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 4599 4599 4599 4600 4599 0) (f7 4600 3408 4599 4600 1091 4599 4599) (f7 4598 1015 4599 4600 (-2401) 4599 4598) (f7 4597 4597 4599 4600 4599 4599 4599) (f7 4597 4597 4598 4599 4600 1100 4600) (f7 4597 4597 1067 0 4599 4600 4601) (f7 0 4598 4597 4598 4599 4600 0)
private def m19 : Fin 49 → ℤ := f49 (f7 0 (-13589) (-13237) (-13234) (-14441) (-12885) 0) (f7 (-12885) (-13237) (-12885) (-12882) (-12885) (-13237) (-17581)) (f7 (-13237) (-12885) (-12988) (-13340) (-12988) (-12885) (-14554)) (f7 (-13153) (-12801) (-13340) (-12988) (-14024) (-12988) (-14023)) (f7 (-14416) (-12838) (-13190) (-13340) (-12988) (-12890) (-13242)) (f7 (-17438) (-13190) (-12838) (-12875) (-12890) (-13242) (-13594)) (f7 0 (-12838) (-14506) (-13227) (-14501) (-12890) 0)
private def m20 : Fin 49 → ℤ := f49 (f7 0 12890 13114 13227 13190 12838 0) (f7 13594 13242 12890 12875 12755 13190 11131) (f7 13242 12890 12988 10080 13190 12755 13007) (f7 13340 12988 13340 13692 13153 12801 13153) (f7 13237 12885 12988 13234 12988 12885 13237) (f7 13589 13237 12885 12882 12885 13237 11137) (f7 0 12885 13237 13234 13237 13589 0)
private def a0 : Fin 7 → ℤ := f7 69 27 (-14) 0 14 29 9
private def a1 : Fin 7 → ℤ := f7 5 (-14) 0 14 29 (-13) (-55)
private def a2 : Fin 7 → ℤ := f7 (-1) (-9) 13 50 0 (-9) (-41)
private def a3 : Fin 7 → ℤ := f7 (-2824) (-2856) (-2952) (-3786) (-2952) (-2860) (-2873)
private def b0 : Fin 7 → ℤ := f7 (-3322) (-3348) (-3374) (-3399) (-3425) (-3450) (-3460)
private def b1 : Fin 7 → ℤ := f7 3592 3566 3557 3531 3506 3480 3455
private def b2 : Fin 7 → ℤ := f7 0 (-8) 7 39 (-51) (-100) (-132)
private def b3 : Fin 7 → ℤ := f7 0 (-49) (-456) (-959) (-139) (-125) (-132)
private def a4 : Fin 7 → ℤ := f7 (-499) (-181) 5 (-186) 0 (-180) 53
private def a5 : Fin 7 → ℤ := f7 (-515) (-186) 0 (-196) (-5) (-138) 48
private def a6 : Fin 7 → ℤ := f7 19 (-45) (-109) (-50) (-114) (-50) 23
private def a7 : Fin 7 → ℤ := f7 136 72 8 (-2263) (-1388) 67 238
private def b4 : Fin 7 → ℤ := f7 (-6254) (-6417) (-6249) (-6412) (-6244) (-6976) (-6239)
private def b5 : Fin 7 → ℤ := f7 6256 6093 6261 6098 6266 6103 6271
private def b6 : Fin 7 → ℤ := f7 156 44 (-20) 44 (-15) 49 171
private def b7 : Fin 7 → ℤ := f7 15 (-97) (-161) (-97) (-156) (-92) 30
private def a8 : Fin 7 → ℤ := f7 5 3 0 0 (-3) (-3) (-6)
private def a9 : Fin 7 → ℤ := f7 1849 1846 1843 1843 (-462) 1840 1838
private def a10 : Fin 7 → ℤ := f7 (-6) (-3) (-99) (-97) (-94) (-3) 0
private def a11 : Fin 7 → ℤ := f7 0 3 (-93) (-90) (-149) 3 6
private def a12 : Fin 7 → ℤ := f7 (-2198) (-1750) (-2098) (-2683) (-1840) (-1750) (-1747)
private def b8 : Fin 7 → ℤ := f7 (-26) 0 25 (-26) (-76) (-51) (-25)
private def b9 : Fin 7 → ℤ := f7 25 51 0 (-51) (-25) 0 26
private def b10 : Fin 7 → ℤ := f7 132 92 24 (-16) (-79) 40 0
private def b11 : Fin 7 → ℤ := f7 132 92 24 (-16) (-56) 40 0
private def b12 : Fin 7 → ℤ := f7 16 (-24) (-385) (-919) (-336) (-76) (-116)
private def a13 : Fin 7 → ℤ := f7 11 (-3) (-67) 0 67 3 (-61)
private def a14 : Fin 7 → ℤ := f7 128 64 0 (-64) 3 70 6
private def a15 : Fin 7 → ℤ := f7 (-3) 1021 701 384 192 0 (-64)
private def b13 : Fin 7 → ℤ := f7 34 52 10 (-31) (-16) 0 18
private def b14 : Fin 7 → ℤ := f7 (-124) (-108) (-150) (-192) (-176) (-158) (-142)
private def b15 : Fin 7 → ℤ := f7 0 61 210 402 338 104 594
private def a16 : Fin 7 → ℤ := f7 0 0 (-104) 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 (-13092) (-13092) (-13092) (-13092) (-13092) (-13092) (-13092)
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a19 : Fin 7 → ℤ := f7 0 (-65) 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 (-19) (-4477) (-14) (-17) (-9) 0 9
private def b17 : Fin 7 → ℤ := f7 (-27) (-19) (-10) (-14) (-5) (-9) 0
private def b18 : Fin 7 → ℤ := f7 (-15) (-19) (-10) (-57) (-5) (-9) 0
private def b19 : Fin 7 → ℤ := f7 (-4321) (-4325) (-4316) (-4320) (-4311) (-4315) (-4306)
private def b20 : Fin 7 → ℤ := f7 4318 4305 4323 4319 4328 4324 4333
private def b21 : Fin 7 → ℤ := f7 (-71) (-10) (-1) (-5) 4 0 (-26)
private def a22 : Fin 7 → ℤ := f7 213 144 68 0 63 (-5) (-73)
private def a23 : Fin 7 → ℤ := f7 (-14) (-90) (-158) (-226) (-163) (-231) (-300)
private def a24 : Fin 7 → ℤ := f7 70 56 65 51 60 46 10
private def a25 : Fin 7 → ℤ := f7 0 (-36) (-73) (-86) (-78) (-103) (-128)
private def a26 : Fin 7 → ℤ := f7 14 (-23) (-36) (-50) (-41) (-55) (-46)
private def a27 : Fin 7 → ℤ := f7 (-45) (-9) 0 (-14) (-5) (-19) (-55)
private def b22 : Fin 7 → ℤ := f7 (-69) (-9) 0 (-55) 0 55 109
private def b23 : Fin 7 → ℤ := f7 (-64) (-9) 0 (-55) 0 55 109
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 13035 13035 13035 13035 12988 13035 13035
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 (-13035) (-13035) (-13035) (-13035) (-13035) (-13035) (-13035)
private def a28 : Fin 7 → ℤ := f7 52 46 58 70 56 0 (-7)
private def a29 : Fin 7 → ℤ := f7 10032 9976 9962 9955 9968 9980 9973
private def a30 : Fin 7 → ℤ := f7 (-280) (-127) 5 (-34) 0 (-126) (-1445)
private def a31 : Fin 7 → ℤ := f7 (-9752) (-9899) (-10026) (-9991) (-10068) (-9899) (-9746)
private def b28 : Fin 7 → ℤ := f7 294 289 284 278 273 (-114) 154
private def b29 : Fin 7 → ℤ := f7 39 0 (-80) (-85) (-91) (-96) (-102)
private def b30 : Fin 7 → ℤ := f7 (-193) (-113) (-33) (-28) 0 (-165) (-325)
private def b31 : Fin 7 → ℤ := f7 132 (-33) (-214) (-165) (-160) (-119) 0
private def a32 : Fin 7 → ℤ := f7 (-6755) (-7402) (-6755) (-6765) (-6754) (-6764) (-6754)
private def a33 : Fin 7 → ℤ := f7 (-1) (-11) (-1) (-11) (-258) (-10) 0
private def a34 : Fin 7 → ℤ := f7 (-11) 0 (-25) 0 (-10) 0 (-10)
private def a35 : Fin 7 → ℤ := f7 6446 6435 6446 6436 6446 6436 6446
private def a36 : Fin 7 → ℤ := f7 (-7021) (-7031) (-7021) (-8084) (-7534) (-7031) (-7020)
private def a37 : Fin 7 → ℤ := f7 554 564 554 564 554 564 (-1075)
private def a38 : Fin 7 → ℤ := f7 (-63) (-250) (-68) (-73) (-63) (-73) (-63)
private def a39 : Fin 7 → ℤ := f7 74 63 (-1394) (-64) 0 64 74
private def b32 : Fin 7 → ℤ := f7 22 0 (-22) (-45) (-67) (-693) (-112)
private def b33 : Fin 7 → ℤ := f7 22 0 (-22) (-45) (-67) (-90) (-112)
private def b34 : Fin 7 → ℤ := f7 (-1699) (-67) (-90) (-112) (-134) (-157) (-179)
private def b35 : Fin 7 → ℤ := f7 112 90 67 45 22 0 (-22)
private def b36 : Fin 7 → ℤ := f7 (-67) (-90) (-112) (-134) (-157) (-179) (-202)
private def b37 : Fin 7 → ℤ := f7 (-15607) (-13975) (-13997) (-14020) (-14042) (-14065) (-15739)
private def b38 : Fin 7 → ℤ := f7 11940 11917 11895 11873 11850 11828 11805
private def b39 : Fin 7 → ℤ := f7 2438 2416 887 (-147) 913 2326 2304
private def a40 : Fin 7 → ℤ := f7 (-1645) 0 (-51) (-26) (-45) 1 (-51)
private def a41 : Fin 7 → ℤ := f7 (-11663) (-11554) (-11605) (-11634) (-11599) (-11554) (-11605)
private def a42 : Fin 7 → ℤ := f7 9954 9935 9960 9909 9954 9935 9960
private def b40 : Fin 7 → ℤ := f7 63 52 (-33) 18 (-51) 0 (-85)
private def b41 : Fin 7 → ℤ := f7 63 52 (-33) 18 (-51) 0 (-85)
private def b42 : Fin 7 → ℤ := f7 103 34 (-113) 0 (-11) (-18) (-29)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 4 => a34 (xIdx s) + b34 (yIdx s)
  | 5 => a2 (xIdx s) + b2 (yIdx s)
  | 6 => a17 (xIdx s) + a24 (xIdx s) + b17 (yIdx s) + b24 (yIdx s)
  | 7 => a6 (xIdx s) + b6 (yIdx s)
  | 8 => a10 (xIdx s) + b10 (yIdx s)
  | 9 => a15 (xIdx s) + a35 (xIdx s) + b15 (yIdx s) + b35 (yIdx s)
  | 10 => a30 (xIdx s) + b30 (yIdx s)
  | 11 => m0 s + a0 (xIdx s) + b0 (yIdx s)
  | 12 => a40 (xIdx s) + b40 (yIdx s)
  | 13 => m2 s + a18 (xIdx s) + a22 (xIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 14 => m4 s + a32 (xIdx s) + b32 (yIdx s)
  | 15 => m6 s + a4 (xIdx s) + b4 (yIdx s)
  | 16 => m8 s
  | 17 => m10 s + a3 (xIdx s) + a8 (xIdx s) + b3 (yIdx s) + b8 (yIdx s)
  | 18 => m12 s
  | 19 => m14 s + a13 (xIdx s) + a36 (xIdx s) + b13 (yIdx s) + b36 (yIdx s)
  | 20 => m16 s + a16 (xIdx s) + a25 (xIdx s) + b16 (yIdx s) + b25 (yIdx s)
  | 21 => m17 s + a28 (xIdx s) + b28 (yIdx s)
  | 22 => m19 s
  | 24 => a37 (xIdx s) + b37 (yIdx s)
  | 25 => a41 (xIdx s) + b41 (yIdx s)
  | 26 => a11 (xIdx s) + b11 (yIdx s)
  | 27 => m3 s + a19 (xIdx s) + a23 (xIdx s) + b19 (yIdx s) + b23 (yIdx s)
  | 31 => m7 s + a5 (xIdx s) + b5 (yIdx s)
  | 32 => a31 (xIdx s) + b31 (yIdx s)
  | 33 => m9 s
  | 34 => a20 (xIdx s) + a26 (xIdx s) + a38 (xIdx s) + b20 (yIdx s) + b26 (yIdx s) + b38 (yIdx s)
  | 35 => m1 s + m11 s + a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 37 => m13 s
  | 38 => a42 (xIdx s) + b42 (yIdx s)
  | 39 => m15 s + a7 (xIdx s) + a14 (xIdx s) + a39 (xIdx s) + b7 (yIdx s) + b14 (yIdx s) + b39 (yIdx s)
  | 43 => m18 s + a29 (xIdx s) + b29 (yIdx s)
  | 44 => m5 s + a12 (xIdx s) + a33 (xIdx s) + b12 (yIdx s) + b33 (yIdx s)
  | 45 => m20 s
  | 48 => a21 (xIdx s) + a27 (xIdx s) + b21 (yIdx s) + b27 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 23 && i.val != 29 && i.val != 41 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 48 && s.val != 6 && s.val != 42 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_12_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 10 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 27 := by decide +kernel
private lemma b2_15_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 32 * ((-6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ -132 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 26 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -177 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -5726 := by decide +kernel
private lemma b2_18_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 11 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_20_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 4612 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m16 s0 - 48 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -19549 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 0 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -3764 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m19 s0 + m20 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(11, a0, 0, fun _ => 0), (35, a1, 0, fun s => 16 * s ^ 2), (5, a2, 0, fun _ => 0), (17, a3, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -2850 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a4, (-6), fun _ => 0), (31, a5, 0, fun s => 5 * s ^ 2), (7, a6, 6, fun _ => 0), (39, a7, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 77 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, a8, 0, fun _ => 0), (35, a9, 0, fun s => 23 * s ^ 2), (8, a10, 0, fun _ => 0), (26, a11, 0, fun _ => 0), (44, a12, 0, fun s => 24 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, a13, 0, fun _ => 0), (39, a14, 0, fun s => 32 * s ^ 2), (9, a15, (-6), fun s => 16 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a16, 6, fun _ => 0), (6, a17, 0, fun _ => 0), (13, a18, 0, fun _ => 0), (27, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -13092 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 6, fun _ => 0), (27, a23, 0, fun s => 13 * s ^ 2), (6, a24, 0, fun _ => 0), (20, a25, 0, fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun s => 9 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 3 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a28, 0, fun _ => 0), (43, a29, 0, fun s => 39 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 40 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 4 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, (-6), fun _ => 0), (44, a33, 0, fun _ => 0), (4, a34, 0, fun _ => 0), (9, a35, 0, fun _ => 0), (19, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun _ => 0), (39, a39, 0, fun s => 16 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -6763 := by decide +kernel
private def sx8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a40, 0, fun _ => 0), (25, a41, 0, fun _ => 0), (38, a42, 0, fun s => 48 * s ^ 2)]
private lemma dpX_8_ok : getL (dpList sx8 0 1) 0 ≤ -1644 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(11, b0, 0, fun _ => 0), (35, b1, 0, fun s => 16 * s ^ 2), (5, b2, 0, fun _ => 0), (17, b3, 0, fun s => 8 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 1 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b4, (-6), fun _ => 0), (31, b5, 0, fun s => 5 * s ^ 2), (7, b6, 6, fun _ => 0), (39, b7, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 23 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(17, b8, 0, fun _ => 0), (35, b9, 0, fun s => 23 * s ^ 2), (8, b10, 0, fun _ => 0), (26, b11, 0, fun _ => 0), (44, b12, 0, fun s => 24 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 2 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(19, b13, 0, fun _ => 0), (39, b14, 0, fun s => 32 * s ^ 2), (9, b15, 6, fun s => 16 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -106 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b16, (-6), fun _ => 0), (6, b17, 0, fun _ => 0), (13, b18, 0, fun _ => 0), (27, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 2 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, (-6), fun _ => 0), (27, b23, 0, fun s => 13 * s ^ 2), (6, b24, 0, fun _ => 0), (20, b25, 0, fun _ => 0), (34, b26, 0, fun _ => 0), (48, b27, 0, fun _ => 0)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 58 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b28, 0, fun _ => 0), (43, b29, 0, fun s => 39 * s ^ 2), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 40 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 4 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 6, fun _ => 0), (44, b33, 0, fun _ => 0), (4, b34, 0, fun _ => 0), (9, b35, 0, fun _ => 0), (19, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun _ => 0), (39, b39, 0, fun s => 16 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 2 := by decide +kernel
private def sy8 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b40, 0, fun _ => 0), (25, b41, 0, fun _ => 0), (38, b42, 0, fun s => 48 * s ^ 2)]
private lemma dpY_8_ok : getL (dpList sy8 0 1) 0 ≤ 52 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = -157318 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1121251 := by decide +kernel
theorem bound (q : Equiv.Perm (Fin 49)) (hq23 : q 23 = 48) (hq29 : q 29 = 6) (hq41 : q 41 = 42) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 963933 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_12 : (m0 (q 11) + m1 (q 35)) - 0 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) ≤ 0 := by
    have hne : q 11 ≠ q 35 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_12_ok (q 11) (q 35) hne (hokS 11 (by decide)) (hokS 35 (by decide))
    have heq : (Sx q 12 ^ 2 + Sy q 12 ^ 2) = (0 + X (q 11) + X (q 35)) ^ 2 + (0 + Y (q 11) + Y (q 35)) ^ 2 := by
      rw [Sx_12, Sy_12, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_14 : (m2 (q 13) + m3 (q 27)) - 10 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 27 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : (m4 (q 14) + m5 (q 44)) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ -132 := by
    have hne : q 14 ≠ q 44 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_15_ok (q 14) (q 44) hne (hokS 14 (by decide)) (hokS 44 (by decide))
    have heq : (Sx q 15 ^ 2 + Sy q 15 ^ 2) = (-6 + X (q 14) + X (q 44)) ^ 2 + (6 + Y (q 14) + Y (q 44)) ^ 2 := by
      rw [Sx_15, Sy_15, hq29, Xf_6, Yf_6]; try ring
    rw [heq]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -177 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -5726 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_18 : (m10 (q 17) + m11 (q 35)) - 0 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) ≤ 11 := by
    have hne : q 17 ≠ q 35 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_18_ok (q 17) (q 35) hne (hokS 17 (by decide)) (hokS 35 (by decide))
    have heq : (Sx q 18 ^ 2 + Sy q 18 ^ 2) = (0 + X (q 17) + X (q 35)) ^ 2 + (0 + Y (q 17) + Y (q 35)) ^ 2 := by
      rw [Sx_18, Sy_18]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_20 : (m14 (q 19) + m15 (q 39)) - 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) ≤ 4612 := by
    have hne : q 19 ≠ q 39 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_20_ok (q 19) (q 39) hne (hokS 19 (by decide)) (hokS 39 (by decide))
    have heq : (Sx q 20 ^ 2 + Sy q 20 ^ 2) = (0 + X (q 19) + X (q 39)) ^ 2 + (0 + Y (q 19) + Y (q 39)) ^ 2 := by
      rw [Sx_20, Sy_20]; try ring
    rw [heq]; linarith
  have h2d_21 : m16 (q 20) - 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ -19549 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m17 (q 21) + m18 (q 43)) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -3764 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m19 (q 22) + m20 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 11) + a1 (xq 35) + a2 (xq 5) + a3 (xq 17)) - (16 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2) ≤ -2850 := by
    convert chainVal_zero_le_dpList xq sx0 (-2850) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_12, Sx_6, hq23, hq29, hq41, hq47, Xf_48, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a4 (xq 15) + a5 (xq 31) + a6 (xq 7) + a7 (xq 39)) - (5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2) ≤ 77 := by
    convert chainVal_zero_le_dpList xq sx1 77 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, hq23, hq47, Xf_48, Xf_0]; ring
  have hcx_2 : (a8 (xq 17) + a9 (xq 35) + a10 (xq 8) + a11 (xq 26) + a12 (xq 44)) - (23 * Sx q 18 ^ 2 + 24 * Sx q 9 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx2 2 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_18, Sx_9]; ring
  have hcx_3 : (a13 (xq 19) + a14 (xq 39) + a15 (xq 9)) - (32 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_20, Sx_10, hq29, Xf_6]; ring
  have hcx_4 : (a16 (xq 20) + a17 (xq 6) + a18 (xq 13) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ -13092 := by
    convert chainVal_zero_le_dpList xq sx4 (-13092) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a22 (xq 13) + a23 (xq 27) + a24 (xq 6) + a25 (xq 20) + a26 (xq 34) + a27 (xq 48)) - (13 * Sx q 14 ^ 2 + 9 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx5 3 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_6 : (a28 (xq 21) + a29 (xq 43) + a30 (xq 10) + a31 (xq 32)) - (39 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx6 4 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_7 : (a32 (xq 14) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) - (16 * Sx q 5 ^ 2) ≤ -6763 := by
    convert chainVal_zero_le_dpList xq sx7 (-6763) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq29, Xf_6]; ring
  have hcx_8 : (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -1644 := by
    convert chainVal_zero_le_dpList xq sx8 (-1644) dpX_8_ok using 1
    simp only [sx8, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 11) + b1 (yq 35) + b2 (yq 5) + b3 (yq 17)) - (16 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy0 1 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_12, Sy_6, hq23, hq29, hq41, hq47, Yf_48, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b4 (yq 15) + b5 (yq 31) + b6 (yq 7) + b7 (yq 39)) - (5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2) ≤ 23 := by
    convert chainVal_zero_le_dpList yq sy1 23 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, hq23, hq47, Yf_48, Yf_0]; ring
  have hcy_2 : (b8 (yq 17) + b9 (yq 35) + b10 (yq 8) + b11 (yq 26) + b12 (yq 44)) - (23 * Sy q 18 ^ 2 + 24 * Sy q 9 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy2 2 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_18, Sy_9]; ring
  have hcy_3 : (b13 (yq 19) + b14 (yq 39) + b15 (yq 9)) - (32 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2) ≤ -106 := by
    convert chainVal_zero_le_dpList yq sy3 (-106) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_20, Sy_10, hq29, Yf_6]; ring
  have hcy_4 : (b16 (yq 20) + b17 (yq 6) + b18 (yq 13) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) - (2 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq41, Yf_42]; ring
  have hcy_5 : (b22 (yq 13) + b23 (yq 27) + b24 (yq 6) + b25 (yq 20) + b26 (yq 34) + b27 (yq 48)) - (13 * Sy q 14 ^ 2) ≤ 58 := by
    convert chainVal_zero_le_dpList yq sy5 58 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_6 : (b28 (yq 21) + b29 (yq 43) + b30 (yq 10) + b31 (yq 32)) - (39 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy6 4 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_7 : (b32 (yq 14) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) - (16 * Sy q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy7 2 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq29, Yf_6]; ring
  have hcy_8 : (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 52 := by
    convert chainVal_zero_le_dpList yq sy8 52 dpY_8_ok using 1
    simp only [sy8, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 11) + m1 (q 35)) + (m2 (q 13) + m3 (q 27)) + (m4 (q 14) + m5 (q 44)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 17) + m11 (q 35)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 19) + m15 (q 39)) + (m16 (q 20)) + (m17 (q 21) + m18 (q 43)) + (m19 (q 22) + m20 (q 45)) + (a0 (xq 11) + a1 (xq 35) + a2 (xq 5) + a3 (xq 17)) + (a4 (xq 15) + a5 (xq 31) + a6 (xq 7) + a7 (xq 39)) + (a8 (xq 17) + a9 (xq 35) + a10 (xq 8) + a11 (xq 26) + a12 (xq 44)) + (a13 (xq 19) + a14 (xq 39) + a15 (xq 9)) + (a16 (xq 20) + a17 (xq 6) + a18 (xq 13) + a19 (xq 27) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 27) + a24 (xq 6) + a25 (xq 20) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 21) + a29 (xq 43) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 44) + a34 (xq 4) + a35 (xq 9) + a36 (xq 19) + a37 (xq 24) + a38 (xq 34) + a39 (xq 39)) + (a40 (xq 12) + a41 (xq 25) + a42 (xq 38)) + (b0 (yq 11) + b1 (yq 35) + b2 (yq 5) + b3 (yq 17)) + (b4 (yq 15) + b5 (yq 31) + b6 (yq 7) + b7 (yq 39)) + (b8 (yq 17) + b9 (yq 35) + b10 (yq 8) + b11 (yq 26) + b12 (yq 44)) + (b13 (yq 19) + b14 (yq 39) + b15 (yq 9)) + (b16 (yq 20) + b17 (yq 6) + b18 (yq 13) + b19 (yq 27) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 27) + b24 (yq 6) + b25 (yq 20) + b26 (yq 34) + b27 (yq 48)) + (b28 (yq 21) + b29 (yq 43) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 44) + b34 (yq 4) + b35 (yq 9) + b36 (yq 19) + b37 (yq 24) + b38 (yq 34) + b39 (yq 39)) + (b40 (yq 12) + b41 (yq 25) + b42 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + 0 + 0 + (a34 (xq 4) + b34 (yq 4)) + (a2 (xq 5) + b2 (yq 5)) + (a17 (xq 6) + a24 (xq 6) + b17 (yq 6) + b24 (yq 6)) + (a6 (xq 7) + b6 (yq 7)) + (a10 (xq 8) + b10 (yq 8)) + (a15 (xq 9) + a35 (xq 9) + b15 (yq 9) + b35 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + (m0 (q 11) + a0 (xq 11) + b0 (yq 11)) + (a40 (xq 12) + b40 (yq 12)) + (m2 (q 13) + a18 (xq 13) + a22 (xq 13) + b18 (yq 13) + b22 (yq 13)) + (m4 (q 14) + a32 (xq 14) + b32 (yq 14)) + (m6 (q 15) + a4 (xq 15) + b4 (yq 15)) + (m8 (q 16)) + (m10 (q 17) + a3 (xq 17) + a8 (xq 17) + b3 (yq 17) + b8 (yq 17)) + (m12 (q 18)) + (m14 (q 19) + a13 (xq 19) + a36 (xq 19) + b13 (yq 19) + b36 (yq 19)) + (m16 (q 20) + a16 (xq 20) + a25 (xq 20) + b16 (yq 20) + b25 (yq 20)) + (m17 (q 21) + a28 (xq 21) + b28 (yq 21)) + (m19 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a41 (xq 25) + b41 (yq 25)) + (a11 (xq 26) + b11 (yq 26)) + (m3 (q 27) + a19 (xq 27) + a23 (xq 27) + b19 (yq 27) + b23 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a5 (xq 31) + b5 (yq 31)) + (a31 (xq 32) + b31 (yq 32)) + (m9 (q 33)) + (a20 (xq 34) + a26 (xq 34) + a38 (xq 34) + b20 (yq 34) + b26 (yq 34) + b38 (yq 34)) + (m1 (q 35) + m11 (q 35) + a1 (xq 35) + a9 (xq 35) + b1 (yq 35) + b9 (yq 35)) + 0 + (m13 (q 37)) + (a42 (xq 38) + b42 (yq 38)) + (m15 (q 39) + a7 (xq 39) + a14 (xq 39) + a39 (xq 39) + b7 (yq 39) + b14 (yq 39) + b39 (yq 39)) + 0 + 0 + 0 + (m18 (q 43) + a29 (xq 43) + b29 (yq 43)) + (m5 (q 44) + a12 (xq 44) + a33 (xq 44) + b12 (yq 44) + b33 (yq 44)) + (m20 (q 45)) + 0 + 0 + (a21 (xq 48) + a27 (xq 48) + b21 (yq 48) + b27 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 10 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 26 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 0 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 48 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 12 ^ 2 + 8 * Sx q 6 ^ 2 + 5 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 23 * Sx q 18 ^ 2 + 24 * Sx q 9 ^ 2 + 32 * Sx q 20 ^ 2 + 16 * Sx q 10 ^ 2 + 13 * Sx q 14 ^ 2 + 9 * Sx q 7 ^ 2 + 39 * Sx q 22 ^ 2 + 40 * Sx q 11 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 16 * Sy q 12 ^ 2 + 8 * Sy q 6 ^ 2 + 5 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 23 * Sy q 18 ^ 2 + 24 * Sy q 9 ^ 2 + 32 * Sy q 20 ^ 2 + 16 * Sy q 10 ^ 2 + 2 * Sy q 7 ^ 2 + 13 * Sy q 14 ^ 2 + 39 * Sy q 22 ^ 2 + 40 * Sy q 11 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 0 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 4), sq_nonneg (Sy q 4), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 18), sq_nonneg (Sy q 18), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_12, h2d_14, h2d_15, h2d_16, h2d_17, h2d_18, h2d_19, h2d_20, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcx_8, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7, hcy_8]
end L1


private lemma corner_cases (p : Fin 7 × Fin 7)
    (h : (2 * (p.1.val : ℤ) - 6) ^ 2 + (2 * (p.2.val : ℤ) - 6) ^ 2 = 72) :
    p = (0, 0) ∨ p = (6, 6) ∨ p = (0, 6) ∨ p = (6, 0) := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp_all

private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

private lemma obj_grid_sym (g f : Fin 49 → Fin 7 × Fin 7)
    (hf : (∀ i, (f i).1.val + (g i).1.val = 6 ∧ (f i).2 = (g i).2) ∨
          (∀ i, (f i).1 = (g i).1 ∧ (f i).2.val + (g i).2.val = 6) ∨
          (∀ i, (f i).1 = (g i).2 ∧ (f i).2 = (g i).1)) :
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
        (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) =
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((f i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
        (2 * ((f i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ s, (2 * ((f i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ s, (2 * ((f i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) := by
  refine Finset.sum_congr rfl fun d _ => ?_
  dsimp only
  rcases hf with hfx | hfy | hfs
  · have hx : ∀ i, (2 * ((f i).1.val : ℤ) - ((7 : ℤ) - 1)) = -(2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) := fun i => by
      have := (hfx i).1; omega
    have hy : ∀ i, (f i).2 = (g i).2 := fun i => (hfx i).2
    simp only [hx, hy, neg_sq, Finset.sum_neg_distrib]
  · have hx : ∀ i, (f i).1 = (g i).1 := fun i => (hfy i).1
    have hy : ∀ i, (2 * ((f i).2.val : ℤ) - ((7 : ℤ) - 1)) = -(2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) := fun i => by
      have := (hfy i).2; omega
    simp only [hx, hy, neg_sq, Finset.sum_neg_distrib]
  · have hx : ∀ i, (f i).1 = (g i).2 := fun i => (hfs i).1
    have hy : ∀ i, (f i).2 = (g i).1 := fun i => (hfs i).2
    simp only [hx, hy]
    congr 1
    have hsq : ∀ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1),
        (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 + (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 =
        (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 + (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 := fun _ _ => add_comm _ _
    rw [Finset.sum_congr rfl hsq]; ring

private lemma close_canon (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g)
    (h47 : g 47 = (0, 0)) (h23 : g 23 = (6, 6)) (h29 : g 29 = (0, 6))
    (hother : g 35 = (6, 0) ∨ g 41 = (6, 0)) :
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
        (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) ≤ 4 * (57192 : ℤ) := by
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  rw [obj_eq_grid g q hq]
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq29 : q 29 = 6 := Fin.ext (by simp [hq, h29])
  rcases hother with h35 | h41
  · exact L0.bound q hq23 hq29 (Fin.ext (by simp [hq, h35])) hq47
  · exact L1.bound q hq23 hq29 (Fin.ext (by simp [hq, h41])) hq47

private lemma close_swap (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g)
    (h47 : g 47 = (0, 0)) (h23 : g 23 = (6, 6))
    (h29c : (2 * ((g 29).1.val : ℤ) - 6) ^ 2 + (2 * ((g 29).2.val : ℤ) - 6) ^ 2 = 72)
    (hother : (2 * ((g 35).1.val : ℤ) - 6) ^ 2 + (2 * ((g 35).2.val : ℤ) - 6) ^ 2 = 72 ∨
              (2 * ((g 41).1.val : ℤ) - 6) ^ 2 + (2 * ((g 41).2.val : ℤ) - 6) ^ 2 = 72) :
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
        (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) ≤ 4 * (57192 : ℤ) := by
  have h29_2 : g 29 = (0, 6) ∨ g 29 = (6, 0) := by
    rcases corner_cases (g 29) h29c with h | h | h | h
    · exact absurd (hinj (h.trans h47.symm)) (by decide)
    · exact absurd (hinj (h.trans h23.symm)) (by decide)
    · exact Or.inl h
    · exact Or.inr h
  have step_at : ∀ f : Fin 49 → Fin 7 × Fin 7, Function.Injective f →
      f 47 = (0, 0) → f 23 = (6, 6) → f 29 = (0, 6) →
      ((2 * ((f 35).1.val : ℤ) - 6) ^ 2 + (2 * ((f 35).2.val : ℤ) - 6) ^ 2 = 72 ∨
       (2 * ((f 41).1.val : ℤ) - 6) ^ 2 + (2 * ((f 41).2.val : ℤ) - 6) ^ 2 = 72) →
      (∑ d ∈ Icc 1 (49 / 2),
        let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((f i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
          (2 * ((f i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
          (∑ i ∈ s, (2 * ((f i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
          (∑ i ∈ s, (2 * ((f i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) ≤ 4 * (57192 : ℤ) := by
    intro f hfi hf47 hf23 hf29 hfo
    refine close_canon f hfi hf47 hf23 hf29 ?_
    rcases hfo with h35c | h41c
    · rcases corner_cases (f 35) h35c with h | h | h | h
      · exact absurd (hfi (h.trans hf47.symm)) (by decide)
      · exact absurd (hfi (h.trans hf23.symm)) (by decide)
      · exact absurd (hfi (h.trans hf29.symm)) (by decide)
      · exact Or.inl h
    · rcases corner_cases (f 41) h41c with h | h | h | h
      · exact absurd (hfi (h.trans hf47.symm)) (by decide)
      · exact absurd (hfi (h.trans hf23.symm)) (by decide)
      · exact absurd (hfi (h.trans hf29.symm)) (by decide)
      · exact Or.inr h
  rcases h29_2 with h29 | h29
  · exact step_at g hinj h47 h23 h29 hother
  · let f (i : Fin 49) := Prod.swap (g i)
    have hfi : Function.Injective f := fun a b h => hinj (Prod.swap_injective h)
    rw [obj_grid_sym g f (Or.inr (Or.inr (fun _ => ⟨rfl, rfl⟩)))]
    refine step_at f hfi (by simp [f, h47]) (by simp [f, h23]) (by simp [f, h29]) ?_
    rcases hother with h35c | h41c
    · left; simp only [f, Prod.fst_swap, Prod.snd_swap]; linarith
    · right; simp only [f, Prod.fst_swap, Prod.snd_swap]; linarith

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro g hinj h47c hantip h29o
  dsimp only
  rcases corner_cases (g 47) h47c with h47 | h47 | h47 | h47
  · have h23 : g 23 = (6, 6) := by simp [h47] at hantip; ext <;> simp <;> omega
    exact close_swap g hinj h47 h23 h29o.1 h29o.2
  · let gx (i : Fin 49) := ((g i).1.rev, (g i).2)
    let gxy (i : Fin 49) := ((gx i).1, (gx i).2.rev)
    have hxi : Function.Injective gx := fun a b h => hinj (by
      simp only [gx, Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have hxyi : Function.Injective gxy := fun a b h => hxi (by
      simp only [gxy, Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h23 : g 23 = (0, 0) := by simp [h47] at hantip; ext <;> simp <;> omega
    have hR : ∀ i, (2 * ((gxy i).1.val : ℤ) - 6) ^ 2 + (2 * ((gxy i).2.val : ℤ) - 6) ^ 2 =
        (2 * ((g i).1.val : ℤ) - 6) ^ 2 + (2 * ((g i).2.val : ℤ) - 6) ^ 2 := by
      intro i; dsimp only [gxy, gx]
      have h1 : (g i).1.rev.val + (g i).1.val = 6 := by simp [Fin.val_rev]; omega
      have h2 : (g i).2.rev.val + (g i).2.val = 6 := by simp [Fin.val_rev]; omega
      nlinarith
    rw [obj_grid_sym g gx (Or.inl fun i => ⟨by simp [gx, Fin.val_rev]; omega, rfl⟩)]
    rw [obj_grid_sym gx gxy (Or.inr (Or.inl fun i => ⟨rfl, by simp [gxy, Fin.val_rev]; omega⟩))]
    refine close_swap gxy hxyi (by simp [gxy, gx, h47]) (by simp [gxy, gx, h23]) ?_ ?_
    · rw [hR]; exact h29o.1
    · rcases h29o.2 with h | h
      · left; rw [hR]; exact h
      · right; rw [hR]; exact h
  · let gy (i : Fin 49) := ((g i).1, (g i).2.rev)
    have hyi : Function.Injective gy := fun a b h => hinj (by
      simp only [gy, Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h23 : g 23 = (6, 0) := by simp [h47] at hantip; ext <;> simp <;> omega
    have hR : ∀ i, (2 * ((gy i).1.val : ℤ) - 6) ^ 2 + (2 * ((gy i).2.val : ℤ) - 6) ^ 2 =
        (2 * ((g i).1.val : ℤ) - 6) ^ 2 + (2 * ((g i).2.val : ℤ) - 6) ^ 2 := by
      intro i; dsimp only [gy]
      have h2 : (g i).2.rev.val + (g i).2.val = 6 := by simp [Fin.val_rev]; omega
      nlinarith
    rw [obj_grid_sym g gy (Or.inr (Or.inl fun i => ⟨rfl, by simp [gy, Fin.val_rev]; omega⟩))]
    refine close_swap gy hyi (by simp [gy, h47]) (by simp [gy, h23]) ?_ ?_
    · rw [hR]; exact h29o.1
    · rcases h29o.2 with h | h
      · left; rw [hR]; exact h
      · right; rw [hR]; exact h
  · let gx (i : Fin 49) := ((g i).1.rev, (g i).2)
    have hxi : Function.Injective gx := fun a b h => hinj (by
      simp only [gx, Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h23 : g 23 = (0, 6) := by simp [h47] at hantip; ext <;> simp <;> omega
    have hR : ∀ i, (2 * ((gx i).1.val : ℤ) - 6) ^ 2 + (2 * ((gx i).2.val : ℤ) - 6) ^ 2 =
        (2 * ((g i).1.val : ℤ) - 6) ^ 2 + (2 * ((g i).2.val : ℤ) - 6) ^ 2 := by
      intro i; dsimp only [gx]
      have h1 : (g i).1.rev.val + (g i).1.val = 6 := by simp [Fin.val_rev]; omega
      nlinarith
    rw [obj_grid_sym g gx (Or.inl fun i => ⟨by simp [gx, Fin.val_rev]; omega, rfl⟩)]
    refine close_swap gx hxi (by simp [gx, h47]) (by simp [gx, h23]) ?_ ?_
    · rw [hR]; exact h29o.1
    · rcases h29o.2 with h | h
      · left; rw [hR]; exact h
      · right; rw [hR]; exact h

end OMA.P_oeis_a261177_7x7_H2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.P_oeis_a261177_7x7_H2.solve
