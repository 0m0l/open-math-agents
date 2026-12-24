import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1: closes 7x7 Delacorte subcase via 5 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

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
private def U : Fin 49 → ℤ := f49 (f7 350585 399737 0 472028 0 1239040 0) (f7 672481 0 1152000 0 2143232 1 1361920) (f7 1443840 0 414720 2169856 443931 2196480 1956864) (f7 1361920 464627 3704832 449967 1197973 1 1607680) (f7 350585 2622464 350585 1 1115136 510761 703596) (f7 3741696 350585 534367 0 2515968 350585 3778560) (f7 350585 2089984 2276352 616071 350585 4147200 460261)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 331183 14767 (-83699) 0 318248 0) (f7 0 14875 (-250233) (-300409) (-250233) 0 576296) (f7 0 (-78255) (-300409) (-350585) (-300409) (-90597) 442745) (f7 581794 14983 (-250233) (-300409) (-250233) 216 0) (f7 0 331399 14983 (-80680) 216 316632 0) (f7 0 0 0 451800 593327 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-12935) 4150 (-1455) 4150 0 0) (f7 0 4150 (-12665) (-18270) (-94855) (-5605) 0) (f7 0 (-1455) (-18270) (-23875) (-18270) (-9108) (-3503)) (f7 20911 4096 (-12665) (-18270) (-92537) (-3503) 0) (f7 0 (-1509) (-7114) (-9108) (-3503) 13312 0) (f7 0 0 0 (-4581) 1024 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 7653 (-49691) (-14767) (-19294) (-13689) 0) (f7 0 (-9162) (-25977) (-173541) (-108544) (-19294) (-13689)) (f7 0 (-14767) (-31582) (-247916) (-31582) (-53248) (-16761)) (f7 7653 (-9162) (-98196) (-31582) (-25977) (-9162) 0) (f7 0 (-14767) (-20372) (-14767) (-9162) 0 0) (f7 0 0 0 (-18270) (-22420) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 650024 619304 609064 619304 650024 0) (f7 0 578344 547624 537384 547624 578344 629544) (f7 0 527144 496424 486184 496424 527144 578344) (f7 547624 496424 465704 455464 465704 496424 0) (f7 0 486184 455464 445224 455464 486184 0) (f7 0 0 0 455464 465704 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 17785 90112 54326 29750 21558 0) (f7 0 (-153762) 49152 (-444039) (-344495) (-148049) 5174) (f7 0 (-202375) (-424421) (-535606) (-436062) (-11210) (-3018)) (f7 98304 (-94046) 16384 (-384216) (-16384) (-88441) 0) (f7 0 10779 8192 0 (-8192) 16384 0) (f7 0 0 0 (-8192) 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 313775 272815 248239 223663 215471 0) (f7 0 40152 231855 (-250125) (-150582) 190895 199087) (f7 0 (-8461) (-230508) 182703 (-242149) 182703 190895) (f7 277504 240047 199087 (-190302) 166319 174511 0) (f7 0 226681 65698 0 174511 199087 0) (f7 0 0 0 185721 193913 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-82351) (-14767) 755 0 (-6144) 0) (f7 0 (-14875) 1617 (-31367) 1401 0 16384) (f7 0 (-4689) (-31367) 28241 (-31367) 7653 (-110969)) (f7 (-167074) (-14983) 1401 (-31367) 11857 (-216) 0) (f7 0 (-82567) (-14983) 1401 (-216) (-67800) 0) (f7 0 0 0 17785 (-178607) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 28456 12072 10456 26840 43224 0) (f7 0 11965 0 0 0 26840 (-11857)) (f7 0 4204 (-102831) (-160175) 0 9917 14174) (f7 (-4527) 11857 10456 0 0 26624 0) (f7 0 18001 11857 0 26624 32768 0) (f7 0 0 0 5120 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-41930) (-23498) (-12072) (-8731) (-65859) 0) (f7 0 (-23606) (-19618) (-56482) 9701 (-8731) 0) (f7 0 (-9000) (-56482) 61656 (-56482) (-5174) (-103316)) (f7 (-155325) (-23714) (-19618) (-56482) 9485 (-8947) 0) (f7 0 (-42146) (-23714) (-5282) (-8947) (-64243) 0) (f7 0 0 0 13150 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 27379 8947 (-4204) 23714 42146 0) (f7 0 8839 (-60901) (-122341) (-60901) 23714 5497) (f7 0 (-9647) (-122341) (-183781) (-122341) 2695 27432) (f7 0 8731 (-60901) (-122341) (-60901) 23606 0) (f7 0 27163 8731 12072 23498 41930 0) (f7 0 0 0 18378 41930 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-25762) (-3234) 0 11533 (-21019) 0) (f7 0 (-3341) 19294 (-68985) (-23929) 11533 (-10995)) (f7 0 (-5443) (-68985) (-114041) 11318 6899 (-50284)) (f7 (-5713) (-1617) (-23929) (-68985) (-23929) 11318 0) (f7 0 (-34169) (-3449) (-3018) 11318 (-11210) 0) (f7 0 0 0 (-59338) (-105634) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 11210 (-31798) (-53140) 3449 24145 0) (f7 0 (-31906) 11210 (-195853) (-126221) (-17031) 5713) (f7 0 (-58584) (-195853) (-265485) (-195853) (-46242) 27971) (f7 10995 (-11533) (-126221) (-195853) (-126221) (-17246) 0) (f7 0 10995 (-32013) (-56158) (-17246) 25762 0) (f7 0 0 0 22528 (-11318) 0 0)
private def a0 : Fin 7 → ℤ := f7 8623 0 8623 8623 8623 8623 8623
private def a1 : Fin 7 → ℤ := f7 1172426 1181049 1167144 1181049 1170648 1181049 1181049
private def a2 : Fin 7 → ℤ := f7 (-8623) 0 (-13474) 0 (-18001) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 401139 401139 401139 401139 401139 401139 401139
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 (-29642) (-323) 0
private def a4 : Fin 7 → ℤ := f7 6899 3234 0 (-2587) (-5821) (-8408) (-12072)
private def a5 : Fin 7 → ℤ := f7 13150 9485 5821 3234 0 (-2587) (-5821)
private def a6 : Fin 7 → ℤ := f7 18001 14228 10456 8408 6360 2587 (-9162)
private def a7 : Fin 7 → ℤ := f7 5821 2048 0 (-3773) (-7545) (-9593) (-11641)
private def b4 : Fin 7 → ℤ := f7 (-592573) (-593219) (-594728) (-593219) (-594728) (-593219) (-594728)
private def b5 : Fin 7 → ℤ := f7 565194 595267 593758 595267 593758 595267 593758
private def b6 : Fin 7 → ℤ := f7 0 (-2048) 0 108 2156 4204 2156
private def b7 : Fin 7 → ℤ := f7 (-4096) (-4204) (-6252) (-4204) (-4096) (-2048) 0
private def a8 : Fin 7 → ℤ := f7 2713 (-35678) 6737 0 (-53086) (-28888) 6521
private def a9 : Fin 7 → ℤ := f7 705392 667001 709416 702680 649593 685002 709201
private def a10 : Fin 7 → ℤ := f7 (-3809) 2335 216 (-1904) (-4024) 2120 0
private def a11 : Fin 7 → ℤ := f7 (-8264) 1976 4024 6000 8048 6000 (-47876)
private def b8 : Fin 7 → ℤ := f7 872502 874550 873310 886191 884952 883712 896593
private def b9 : Fin 7 → ℤ := f7 (-24091) (-22043) (-23283) (-10402) (-11641) (-12881) 0
private def b10 : Fin 7 → ℤ := f7 (-11210) (-14767) (-70063) (-9144) (-26768) 0 1814
private def b11 : Fin 7 → ℤ := f7 (-12719) 5713 11857 18001 28241 20588 61009
private def a12 : Fin 7 → ℤ := f7 162 108 54 0 (-54) (-108) (-162)
private def a13 : Fin 7 → ℤ := f7 162 108 54 0 (-54) (-108) (-162)
private def a14 : Fin 7 → ℤ := f7 54 108 54 0 (-54) (-108) (-377)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 (-5497) 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-69578)
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-69363)
private def b15 : Fin 7 → ℤ := f7 441775 450991 451045 456596 465812 471363 475082
private def b16 : Fin 7 → ℤ := f7 (-20318) (-14767) (-11048) (-104125) 54 9270 9324
private def b17 : Fin 7 → ℤ := f7 (-18486) (-9270) (-9216) (-3665) 5551 11102 14821
private def a18 : Fin 7 → ℤ := f7 (-3341) 216 (-3557) 0 (-3773) (-216) (-3988)
private def a19 : Fin 7 → ℤ := f7 (-3880) (-323) (-4096) (-539) (-4312) (-755) (-4527)
private def a20 : Fin 7 → ℤ := f7 (-7976) 4312 539 4096 0 3880 108
private def b18 : Fin 7 → ℤ := f7 292379 426415 428086 431643 435200 438757 418277
private def b19 : Fin 7 → ℤ := f7 (-26570) (-23013) (-21342) (-17785) (-14228) (-10671) (-31151)
private def b20 : Fin 7 → ℤ := f7 36864 16384 (-61063) 0 3557 7114 10671
private def a21 : Fin 7 → ℤ := f7 434553 439673 427385 431535 436655 441290 445925
private def a22 : Fin 7 → ℤ := f7 (-633533) (-628413) (-640701) (-636551) (-631431) (-626796) (-622161)
private def a23 : Fin 7 → ℤ := f7 574626 636066 623778 628413 633048 638168 642317
private def b21 : Fin 7 → ℤ := f7 (-12935) (-5120) (-3072) (-7815) 0 7815 (-90920)
private def b22 : Fin 7 → ℤ := f7 (-15629) (-7815) (-12557) (-10509) (-2695) 5120 377
private def b23 : Fin 7 → ℤ := f7 (-5120) 2695 (-38265) 0 7815 15629 10887
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + a15 (xIdx s) + b12 (yIdx s) + b15 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 10 => m2 s
  | 12 => a21 (xIdx s) + b21 (yIdx s)
  | 15 => m3 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m5 s
  | 18 => m7 s
  | 22 => m9 s
  | 24 => a19 (xIdx s) + b19 (yIdx s)
  | 25 => a22 (xIdx s) + b22 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m4 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m6 s
  | 34 => a13 (xIdx s) + a16 (xIdx s) + a20 (xIdx s) + b13 (yIdx s) + b16 (yIdx s) + b20 (yIdx s)
  | 37 => m8 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a23 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b23 (yIdx s)
  | 45 => m10 s
  | 48 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 21 && s.val != 35 && s.val != 34 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 34 && s.val == 34)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 256 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 1401 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -23867 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 2560 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 445224 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 2048 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 182703 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 4096 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 11857 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 4608 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 5632 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1189672 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 134 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 512 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -8395 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (7, a10, 0, fun s => 1024 * s ^ 2), (3, a11, 2, fun s => 512 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 715938 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-4), fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 13 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -106 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, (-4), fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, (-2), fun _ => 0), (24, a19, 0, fun _ => 0), (34, a20, 0, fun s => 1024 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -215 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a21, 0, fun _ => 0), (25, a22, 0, fun _ => 0), (38, a23, 0, fun s => 3072 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 441290 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 401139 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 134 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 512 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 26 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (7, b10, 2, fun s => 1024 * s ^ 2), (3, b11, 8, fun s => 512 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 873311 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, 2, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 1387 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 451048 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, (-8), fun _ => 0), (24, b19, 0, fun _ => 0), (34, b20, 0, fun s => 1024 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 428086 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 3072 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 52419642 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1117080 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq9 : q 9 = 21) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_34_34 : q 34 ≠ 34) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 256 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 256 * (∑ i : Fin 49, W i * R (q i)) ≤ 53536722 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 256 * W i * R (q i)) = 256 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 1401 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -23867 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m2 (q 10) - 2560 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 445224 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m3 (q 15) + m4 (q 31)) - 2048 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 182703 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m5 (q 16) + m6 (q 33)) - 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 11857 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m7 (q 18) + m8 (q 37)) - 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m9 (q 22) + m10 (q 45)) - 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 1189672 := by
    convert chainVal_zero_le_dpList xq sx0 1189672 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (134 * Sx q 9 ^ 2 + 512 * Sx q 3 ^ 2) ≤ -8395 := by
    convert chainVal_zero_le_dpList xq sx1 (-8395) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (1024 * Sx q 8 ^ 2 + 512 * Sx q 4 ^ 2) ≤ 715938 := by
    convert chainVal_zero_le_dpList xq sx2 715938 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) - (13 * Sx q 7 ^ 2) ≤ -106 := by
    convert chainVal_zero_le_dpList xq sx3 (-106) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 24) + a20 (xq 34)) - (1024 * Sx q 5 ^ 2) ≤ -215 := by
    convert chainVal_zero_le_dpList xq sx5 (-215) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_21, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) - (3072 * Sx q 13 ^ 2) ≤ 441290 := by
    convert chainVal_zero_le_dpList xq sx6 441290 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 401139 := by
    convert chainVal_zero_le_dpList yq sy0 401139 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (134 * Sy q 9 ^ 2 + 512 * Sy q 3 ^ 2) ≤ 26 := by
    convert chainVal_zero_le_dpList yq sy1 26 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (1024 * Sy q 8 ^ 2 + 512 * Sy q 4 ^ 2) ≤ 873311 := by
    convert chainVal_zero_le_dpList yq sy2 873311 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (1387 * Sy q 7 ^ 2) ≤ 451048 := by
    convert chainVal_zero_le_dpList yq sy4 451048 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 24) + b20 (yq 34)) - (1024 * Sy q 5 ^ 2) ≤ 428086 := by
    convert chainVal_zero_le_dpList yq sy5 428086 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_21, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (3072 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 64 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_21, Xf_47, Xf_13, Xf_1, Yf_21, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10)) + (m3 (q 15) + m4 (q 31)) + (m5 (q 16) + m6 (q 33)) + (m7 (q 18) + m8 (q 37)) + (m9 (q 22) + m10 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 24) + a20 (xq 34)) + (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 24) + b20 (yq 34)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + a15 (xq 6) + b12 (yq 6) + b15 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a21 (xq 12) + b21 (yq 12)) + 0 + 0 + (m3 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m5 (q 16)) + 0 + (m7 (q 18)) + 0 + 0 + 0 + (m9 (q 22)) + 0 + (a19 (xq 24) + b19 (yq 24)) + (a22 (xq 25) + b22 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m4 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m6 (q 33)) + (a13 (xq 34) + a16 (xq 34) + a20 (xq 34) + b13 (yq 34) + b16 (yq 34) + b20 (yq 34)) + 0 + 0 + (m8 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a23 (xq 38) + b3 (yq 38) + b7 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m10 (q 45)) + 0 + 0 + (a14 (xq 48) + a17 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (1401 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 2560 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 2048 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 4096 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 4608 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 5632 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 134 * Sx q 9 ^ 2 + 512 * Sx q 3 ^ 2 + 1024 * Sx q 8 ^ 2 + 512 * Sx q 4 ^ 2 + 13 * Sx q 7 ^ 2 + 1024 * Sx q 5 ^ 2 + 3072 * Sx q 13 ^ 2 + 134 * Sy q 9 ^ 2 + 512 * Sy q 3 ^ 2 + 1024 * Sy q 8 ^ 2 + 512 * Sy q 4 ^ 2 + 1387 * Sy q 7 ^ 2 + 1024 * Sy q 5 ^ 2 + 3072 * Sy q 13 ^ 2) + 79872 ≤ 256 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-14635) (-11563) 0 4308 0 77440 0) (f7 (-5532) 1 64000 0 133952 0 85120) (f7 90240 0 (-11051) 135616 (-10249) 137280 122304) (f7 85120 (-6443) 231552 (-8559) 0 0 100480) (f7 (-14635) 163904 (-14635) (-2657) 69696 (-3021) 0) (f7 233856 (-14635) (-1263) 3217 157248 (-14635) 236160) (f7 (-14635) 130624 142272 1331 (-14635) 259200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 56585 36297 30763 36203 55979 0) (f7 0 36809 20907 17771 20907 36109 72061) (f7 64235 31369 17771 14635 17771 30669 63603) (f7 73131 37483 20907 17771 20907 36783 0) (f7 0 0 37389 32239 37295 57071 0) (f7 0 0 0 65805 74327 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 419 0 (-140) 0 419 0) (f7 0 0 (-5738) (-559) (-419) 0 419) (f7 280 (-140) (-559) (-699) (-559) (-140) 559) (f7 (-140) (-559) (-699) (-559) (-419) 0 0) (f7 0 0 (-839) (-699) (-280) 419 0) (f7 0 0 0 (-559) (-419) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 419 (-839) (-140) 0 419 0) (f7 0 0 (-6380) (-559) (-419) 0 419) (f7 280 (-2587) (-559) (-699) (-559) (-140) 559) (f7 (-2075) (-559) (-699) (-559) (-419) 0 0) (f7 0 0 (-839) (-2676) (-280) 419 0) (f7 0 0 0 (-559) (-419) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3345 1425 785 1425 3345 0) (f7 0 (-1135) (-3055) (-3695) (-3055) (-1135) 2065) (f7 (-1135) (-4335) (-6255) (-6895) (-6255) (-4335) (-1135)) (f7 (-3055) (-6255) (-8175) (-8815) (-8175) (-6255) 0) (f7 0 0 (-8815) (-9455) (-8815) (-6895) 0) (f7 0 0 0 (-8815) (-8175) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1536) (-9216) 3167 (-9731) 1536 0) (f7 0 (-9290) (-21356) 607 (-21965) (-9455) 512) (f7 6751 (-12820) (-27190) (-929) (-27799) (-12985) 0) (f7 6239 2655 (-20736) (-27243) (-21345) (-9509) 0) (f7 0 0 607 (-13561) (-1441) (-1647) 0) (f7 0 0 0 (-417) 95 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 19809 27489 8020 23393 22881 0) (f7 0 12055 (-11) (-6518) (-620) 11890 21857) (f7 22422 8525 25135 (-12352) 0 20833 21345) (f7 27584 12001 609 (-5898) 0 21345 0) (f7 0 0 12277 21440 11762 22881 0) (f7 0 0 0 20928 21440 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 290 674 1024 768 1792 0) (f7 0 162 512 (-1536) 1024 862 (-9170)) (f7 (-6528) 512 (-1536) 512 (-1536) 1118 (-5896)) (f7 512 (-512) 512 (-1536) 512 188 0) (f7 0 0 (-418) (-452) (-324) (-4548) 0) (f7 0 0 0 (-8098) (-11436) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 836 324 452 418 1442 0) (f7 0 (-188) (-512) 512 (-512) 512 (-512)) (f7 (-94) (-1118) (-94) 0 512 (-512) (-102)) (f7 162 (-862) (-4446) 0 (-512) (-162) 0) (f7 0 0 (-768) (-1024) (-674) (-290) 0) (f7 0 0 0 (-2304) 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-2816) 1152 1246 1246 (-2210) 0) (f7 0 640 222 (-2082) 222 1340 (-7412)) (f7 (-5026) 708 (-2082) (-4386) (-2082) 1340 (-4394)) (f7 (-8482) (-34) 222 922 1306 666 0) (f7 0 0 60 (-230) 154 (-3302) 0) (f7 0 0 0 922 (-9678) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 486 (-154) 230 (-60) 1092 0) (f7 0 (-666) (-5692) (-9532) (-5692) 34 1186) (f7 (-188) (-2202) (-188) 230 444 (-708) 444) (f7 (-2108) (-1340) (-5692) (-94) (-222) (-640) 0) (f7 0 0 (-1246) (-3072) (-1152) 0 0) (f7 0 0 0 (-94) (-3304) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-2526) (-94) (-512) 0 1408 0) (f7 0 (-606) (-2560) (-5376) (-2560) 990 (-6098)) (f7 (-2458) (-1050) (-5376) (-8192) (-5376) (-418) (-3592)) (f7 (-7168) (-1280) (-2560) (-5376) (-2560) (-580) 0) (f7 0 0 (-1186) 1502 (-1092) (-3012) 0) (f7 0 0 0 (-5794) (-8364) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1988 (-94) (-1502) (-94) 2594 0) (f7 0 580 (-7262) (-11614) 1314 1280 1488) (f7 1826 418 1826 (-15966) 2458 (-2048) 2458) (f7 418 (-1374) (-7262) (-11614) (-7262) (-674) 0) (f7 0 0 0 (-3618) (-1186) 1502 0) (f7 0 0 0 1920 1502 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 (-11139) (-11139) (-11782) (-11139) (-11798) (-11139) (-11139)
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-10850) (-10844) (-10838) (-10844) (-10838) (-10832) (-10838)
private def b1 : Fin 7 → ℤ := f7 10809 10815 10821 10826 10821 10826 10832
private def b2 : Fin 7 → ℤ := f7 6 0 6 12 6 12 18
private def b3 : Fin 7 → ℤ := f7 (-6) (-12) (-6) 0 (-1156) 0 (-6)
private def a4 : Fin 7 → ℤ := f7 543 380 0 (-163) (-543) (-712) (-875)
private def a5 : Fin 7 → ℤ := f7 683 520 140 (-24) (-192) (-572) (-735)
private def a6 : Fin 7 → ℤ := f7 1335 1199 815 679 543 159 24
private def a7 : Fin 7 → ℤ := f7 (-208) (-80) (-136) (-8) (-392) (-528) (-664)
private def b4 : Fin 7 → ℤ := f7 (-85) 122 0 (-122) (-244) 366 244
private def b5 : Fin 7 → ℤ := f7 170 (-342) (-464) (-586) (-929) (-98) (-220)
private def b6 : Fin 7 → ℤ := f7 (-244) (-366) (-244) (-122) 0 220 (-146)
private def b7 : Fin 7 → ℤ := f7 488 122 0 122 244 464 586
private def a8 : Fin 7 → ℤ := f7 310 0 (-310) (-620) (-930) (-1240) (-1550)
private def a9 : Fin 7 → ℤ := f7 1550 1240 930 620 310 0 (-310)
private def a10 : Fin 7 → ℤ := f7 620 310 0 (-310) (-620) (-1276) (-1240)
private def a11 : Fin 7 → ℤ := f7 (-768) 128 0 (-54) 74 0 916
private def b8 : Fin 7 → ℤ := f7 18827 19191 19319 19682 19928 20056 20537
private def b9 : Fin 7 → ℤ := f7 (-1100) (-737) (-609) (-246) 0 128 609
private def b10 : Fin 7 → ℤ := f7 10461 10589 8139 11198 11326 11689 11935
private def b11 : Fin 7 → ℤ := f7 (-11485) (-10077) (-9693) (-9309) (-9599) (-7773) (-8157)
private def a12 : Fin 7 → ℤ := f7 580 290 0 (-384) (-674) (-964) (-1348)
private def a13 : Fin 7 → ℤ := f7 1834 1544 1254 964 580 290 0
private def a14 : Fin 7 → ℤ := f7 964 674 384 0 (-290) (-580) (-1732)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 7595 7595 7595 7595 7595 7569 7595
private def b14 : Fin 7 → ℤ := f7 (-7595) (-7595) (-7595) (-7595) (-7595) (-7595) (-10257)
private def b15 : Fin 7 → ℤ := f7 (-8073) (-7689) (-7305) (-7433) (-7211) (-6989) (-7117)
private def b16 : Fin 7 → ℤ := f7 (-222) (-350) (-128) 94 (-34) 350 734
private def b17 : Fin 7 → ℤ := f7 (-4224) (-478) (-94) (-384) 0 222 (-930)
private def a15 : Fin 7 → ℤ := f7 94 256 0 0 (-256) (-94) (-94)
private def a16 : Fin 7 → ℤ := f7 188 350 94 94 (-162) 0 0
private def a17 : Fin 7 → ℤ := f7 (-2142) (-350) (-808) (-188) (-444) (-444) (-700)
private def b18 : Fin 7 → ℤ := f7 (-9703) (-9609) (-9353) (-9259) (-9165) (-8909) (-9677)
private def b19 : Fin 7 → ℤ := f7 (-1238) (-1144) (-888) (-794) (-700) (-444) (-6178)
private def b20 : Fin 7 → ℤ := f7 768 0 (-4062) 0 92 188 444
private def a18 : Fin 7 → ℤ := f7 674 674 0 0 (-81) (-418) (-755)
private def a19 : Fin 7 → ℤ := f7 0 0 (-1084) (-674) (-1011) (-1092) (-1429)
private def a20 : Fin 7 → ℤ := f7 (-3166) 674 (-842) 0 (-337) (-418) (-418)
private def b21 : Fin 7 → ℤ := f7 (-9609) (-9609) (-9771) (-9677) (-9677) (-8909) (-8977)
private def b22 : Fin 7 → ℤ := f7 (-777) (-777) (-1417) (-845) (-1323) (-145) (-145)
private def b23 : Fin 7 → ℤ := f7 (-534) (-602) (-602) (-670) (-670) 98 0
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a15 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + b12 (yIdx s) + b15 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 10 => m2 s
  | 12 => a18 (xIdx s) + b21 (yIdx s)
  | 15 => m3 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m5 s
  | 18 => m7 s
  | 22 => m9 s
  | 24 => a16 (xIdx s) + b19 (yIdx s)
  | 25 => a19 (xIdx s) + b22 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m4 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m6 s
  | 34 => a13 (xIdx s) + a17 (xIdx s) + b13 (yIdx s) + b16 (yIdx s) + b20 (yIdx s)
  | 37 => m8 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a20 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b23 (yIdx s)
  | 45 => m10 s
  | 48 => a14 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 36 && s.val != 35 && s.val != 34 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 34 && s.val == 34)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 34 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -246 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 160 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -9455 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 128 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 20928 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -11139 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 61 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -711 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (7, a10, 0, fun s => 64 * s ^ 2), (3, a11, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -1240 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-4), fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 96 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a15, 2, fun _ => 0), (24, a16, 0, fun _ => 0), (34, a17, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -94 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a18, 0, fun _ => 0), (25, a19, 0, fun _ => 0), (38, a20, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -418 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 3 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 61 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 30 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 8 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (7, b10, 2, fun s => 64 * s ^ 2), (3, b11, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 20537 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, 2, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 96 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -7433 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, (-6), fun _ => 0), (24, b19, 0, fun _ => 0), (34, b20, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -9609 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -10356 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2502138 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1171552 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_34_34 : q 34 ≠ 34) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3673690 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 34 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -246 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m2 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -9455 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m3 (q 15) + m4 (q 31)) - 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 20928 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m5 (q 16) + m6 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m7 (q 18) + m8 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m9 (q 22) + m10 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ -11139 := by
    convert chainVal_zero_le_dpList xq sx0 (-11139) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (61 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ -711 := by
    convert chainVal_zero_le_dpList xq sx1 (-711) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ -1240 := by
    convert chainVal_zero_le_dpList xq sx2 (-1240) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) - (96 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a15 (xq 4) + a16 (xq 24) + a17 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ -94 := by
    convert chainVal_zero_le_dpList xq sx5 (-94) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_36, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -418 := by
    convert chainVal_zero_le_dpList xq sx6 (-418) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy0 3 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (61 * Sy q 9 ^ 2 + 30 * Sy q 3 ^ 2) ≤ 8 := by
    convert chainVal_zero_le_dpList yq sy1 8 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 20537 := by
    convert chainVal_zero_le_dpList yq sy2 20537 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (96 * Sy q 7 ^ 2) ≤ -7433 := by
    convert chainVal_zero_le_dpList yq sy4 (-7433) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 24) + b20 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ -9609 := by
    convert chainVal_zero_le_dpList yq sy5 (-9609) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_36, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -10356 := by
    convert chainVal_zero_le_dpList yq sy6 (-10356) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_47, Xf_13, Xf_1, Yf_36, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10)) + (m3 (q 15) + m4 (q 31)) + (m5 (q 16) + m6 (q 33)) + (m7 (q 18) + m8 (q 37)) + (m9 (q 22) + m10 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 4) + a16 (xq 24) + a17 (xq 34)) + (a18 (xq 12) + a19 (xq 25) + a20 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 24) + b20 (yq 34)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a15 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + b12 (yq 6) + b15 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a18 (xq 12) + b21 (yq 12)) + 0 + 0 + (m3 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m5 (q 16)) + 0 + (m7 (q 18)) + 0 + 0 + 0 + (m9 (q 22)) + 0 + (a16 (xq 24) + b19 (yq 24)) + (a19 (xq 25) + b22 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m4 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m6 (q 33)) + (a13 (xq 34) + a17 (xq 34) + b13 (yq 34) + b16 (yq 34) + b20 (yq 34)) + 0 + 0 + (m8 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a20 (xq 38) + b3 (yq 38) + b7 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m10 (q 45)) + 0 + 0 + (a14 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (34 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 61 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 61 * Sy q 9 ^ 2 + 30 * Sy q 3 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 96 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 4224 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-3718) (-2950) 0 (-1272) 0 19360 1) (f7 695 1 0 0 33488 0 21280) (f7 22560 1 (-3206) 33904 (-2566) 34320 30576) (f7 21280 (-1959) 57888 (-2672) 37 1 25120) (f7 (-3718) 40976 (-3718) 1 17424 (-396) 2265) (f7 58464 (-3718) (-396) 0 39312 (-3718) 59040) (f7 (-3718) 32656 35568 597 (-3718) 64800 (-1974))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 14168 9096 7647 9030 14011 0) (f7 0 9224 5286 4502 5286 9067 17819) (f7 16040 7864 4502 3718 4502 7771 15947) (f7 18744 9416 5309 4502 5286 9259 0) (f7 0 14680 9453 8015 9387 14379 0) (f7 0 0 0 16589 18685 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 358 187 130 187 358 0) (f7 0 (-118) 16 (-40) (-1302) 187 358) (f7 398 130 (-2385) (-97) (-2223) 130 415) (f7 228 57 0 (-40) 16 187 0) (f7 0 0 (-57) 0 171 455 0) (f7 0 0 0 57 114 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 146 171 114 171 341 0) (f7 0 171 (-1481) (-57) 0 171 341) (f7 382 114 (-2402) (-114) (-57) 114 398) (f7 211 (-152) (-16) (-57) 0 171 0) (f7 0 (-16) (-73) (-16) 77 439 0) (f7 0 0 0 40 97 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1088 1280 1600 2048 2624 0) (f7 0 640 832 1152 1600 2176 2880) (f7 256 320 512 832 1280 1856 2560) (f7 64 128 320 640 1088 1664 0) (f7 0 64 256 576 1024 1600 0) (f7 0 0 0 640 1088 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 881 401 241 401 881 0) (f7 0 (-239) (-719) (-879) (-719) (-239) 561) (f7 (-239) (-1039) (-1519) (-1679) (-1519) (-1039) (-239)) (f7 (-719) (-1519) (-1999) (-2159) (-1999) (-1519) 0) (f7 0 (-1679) (-2159) (-2319) (-2159) (-1679) 0) (f7 0 0 0 (-2159) (-1999) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1792 (-1585) (-2662) (-1822) 256 0) (f7 0 (-2304) (-5423) 128 (-5725) (-2642) 0) (f7 1664 768 (-6671) (-256) (-384) (-256) (-160)) (f7 834 640 (-4483) (-384) (-512) (-384) 0) (f7 0 512 (-1379) (-256) (-1616) 256 0) (f7 0 0 0 (-128) 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 7995 7355 3541 4381 6459 0) (f7 0 3899 2287 (-962) 478 3561 6203) (f7 6747 6971 1039 (-2210) 5819 5947 6075) (f7 7037 4669 6203 0 5691 5819 0) (f7 0 6747 6331 3736 5819 6459 0) (f7 0 0 0 6075 6203 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 543 591 847 656 (-437) 0) (f7 0 463 719 0 875 619 (-1653)) (f7 (-1169) 527 0 0 0 619 (-1077)) (f7 (-2577) 271 490 0 555 427 0) (f7 0 (-1105) 234 376 299 (-805) 0) (f7 0 0 0 (-1718) (-2518) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-171) (-299) (-376) (-234) (-175) 0) (f7 0 (-427) (-1530) (-2426) (-1530) (-271) (-623)) (f7 (-523) (-619) (-2426) (-363) (-2426) (-527) (-431)) (f7 (-363) (-619) (-875) (-2426) (-1530) (-463) 0) (f7 0 (-400) (-656) (-898) (-591) (-543) 0) (f7 0 0 0 (-591) (-335) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 31 271 559 336 (-565) 0) (f7 0 143 0 (-576) 587 299 (-1653)) (f7 (-145) 143 527 0 0 235 (-1141)) (f7 (-17) (-49) 0 0 267 107 0) (f7 0 (-337) (-86) 202 (-21) (-181) 0) (f7 0 0 0 490 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 181 21 (-202) 86 337 0) (f7 0 (-107) (-1402) (-2362) (-1402) 49 17) (f7 53 (-491) (-2362) (-3322) (-2362) (-239) 145) (f7 (-907) (-299) (-1424) (-2362) (-1402) (-143) 0) (f7 0 (-48) (-336) (-642) (-271) (-31) 0) (f7 0 0 0 (-271) 17 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 352 265 369 300 0) (f7 0 352 704 (-1055) (-351) 332 (-980)) (f7 (-304) 48 (-1055) (-1759) (-1055) 140 (-596)) (f7 (-1904) (-16) (-373) (-1055) (-351) 140 0) (f7 0 (-368) (-16) 336 12 (-516) 0) (f7 0 0 0 688 (-1845) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 212 (-12) (-755) 16 368 0) (f7 0 (-140) (-2139) 16 (-2139) 16 368) (f7 212 (-972) 212 (-4315) (-3227) (-48) 304) (f7 20 (-652) (-2161) (-3227) (-2139) (-496) 0) (f7 0 (-300) (-689) (-1123) (-352) 0 0) (f7 0 0 0 (-337) 0 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 (-13) 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-423) (-423) (-423) (-423) (-423) (-423) (-423)
private def a3 : Fin 7 → ℤ := f7 423 423 423 423 423 423 423
private def b0 : Fin 7 → ℤ := f7 (-2634) (-2634) (-2634) (-2634) (-2634) (-2634) (-2634)
private def b1 : Fin 7 → ℤ := f7 2634 2634 2634 2634 2556 2634 2634
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 175 103 0 (-71) (-175) (-246) (-349)
private def a5 : Fin 7 → ℤ := f7 349 278 175 103 0 (-71) (-175)
private def a6 : Fin 7 → ℤ := f7 419 387 256 160 128 32 (-99)
private def a7 : Fin 7 → ℤ := f7 163 195 128 32 (-64) (-96) (-227)
private def b4 : Fin 7 → ℤ := f7 (-2818) (-2860) (-2904) (-2946) (-2989) (-2898) (-2941)
private def b5 : Fin 7 → ℤ := f7 81 38 (-5) (-48) (-90) 0 (-42)
private def b6 : Fin 7 → ℤ := f7 (-281) (-206) (-211) (-216) (-188) (-113) (-195)
private def b7 : Fin 7 → ℤ := f7 113 32 (-407) 0 27 102 97
private def a8 : Fin 7 → ℤ := f7 3267 3954 4641 4353 3679 3391 4078
private def a9 : Fin 7 → ℤ := f7 (-2061) (-1374) (-687) (-975) (-1649) (-1937) (-1250)
private def a10 : Fin 7 → ℤ := f7 (-28) 659 384 96 0 96 (-179)
private def a11 : Fin 7 → ℤ := f7 (-192) (-32) 0 (-192) (-128) (-96) (-192)
private def b8 : Fin 7 → ℤ := f7 (-57) 39 135 341 437 533 740
private def b9 : Fin 7 → ℤ := f7 (-932) (-836) (-2247) (-533) (-437) (-341) (-135)
private def b10 : Fin 7 → ℤ := f7 (-78) 18 (-563) 320 416 318 718
private def b11 : Fin 7 → ℤ := f7 (-544) (-192) (-32) 128 288 448 672
private def a12 : Fin 7 → ℤ := f7 261 178 96 0 (-96) (-178) (-274)
private def a13 : Fin 7 → ℤ := f7 165 82 0 (-96) (-192) (-274) (-370)
private def a14 : Fin 7 → ℤ := f7 82 178 96 0 (-96) (-178) (-466)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-980)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-823)
private def a15 : Fin 7 → ℤ := f7 (-1994) (-1994) (-1994) (-1994) (-1994) (-1994) (-1994)
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 (-91) (-46) 0 20 65 111 131
private def b16 : Fin 7 → ℤ := f7 (-111) (-91) (-46) 0 20 65 111
private def b17 : Fin 7 → ℤ := f7 (-202) (-65) (-20) 0 46 91 (-46)
private def a18 : Fin 7 → ℤ := f7 240 176 64 0 (-112) (-192) (-288)
private def a19 : Fin 7 → ℤ := f7 1339 1227 1163 1050 986 384 810
private def a20 : Fin 7 → ℤ := f7 432 368 256 192 80 0 (-112)
private def a21 : Fin 7 → ℤ := f7 (-144) 432 352 288 176 112 0
private def b18 : Fin 7 → ℤ := f7 (-2488) (-2424) (-2447) (-2383) (-2395) (-2331) (-3707)
private def b19 : Fin 7 → ℤ := f7 206 57 (-92) (-39) (-583) 13 0
private def b20 : Fin 7 → ℤ := f7 (-7) 57 20 98 85 149 0
private def b21 : Fin 7 → ℤ := f7 (-98) (-435) (-278) (-1989) (-278) (-291) (-227)
private def a22 : Fin 7 → ℤ := f7 (-2126) (-2086) (-2278) (-2291) (-2335) (-2443) (-2551)
private def a23 : Fin 7 → ℤ := f7 (-83) (-96) (-288) (-248) (-356) (-464) (-508)
private def a24 : Fin 7 → ℤ := f7 (-712) 248 0 96 (-12) (-109) (-69)
private def b22 : Fin 7 → ℤ := f7 (-109) (-133) (-96) (-120) (-144) 24 0
private def b23 : Fin 7 → ℤ := f7 (-133) (-156) (-305) (-421) (-168) 0 (-24)
private def b24 : Fin 7 → ℤ := f7 144 120 96 133 (-119) 277 253
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + a15 (xIdx s) + b12 (yIdx s) + b15 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => m3 s
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 15 => m4 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m5 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m7 s
  | 34 => a13 (xIdx s) + a16 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b16 (yIdx s) + b21 (yIdx s)
  | 37 => m9 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b24 (yIdx s)
  | 45 => m11 s
  | 48 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 34 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 9 && s.val == 21)) && (!(i.val == 9 && s.val == 36)) && (!(i.val == 34 && s.val == 34)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 14 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 350 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 16 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -2319 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 32 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 5947 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 9 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -107 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (7, a10, 0, fun s => 16 * s ^ 2), (3, a11, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 3391 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-4), fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 24 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -274 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, (-4), fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -1994 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, (-2), fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1467 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -2443 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 9 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 6 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -3039 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (7, b10, 2, fun s => 16 * s ^ 2), (3, b11, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, 2, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 11 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, (-2), fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -2318 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 608198 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 309184 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq13 : q 13 = 34) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_9_21 : q 9 ≠ 21) (hne_9_36 : q 9 ≠ 36) (hne_34_34 : q 34 ≠ 34) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 21)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 21) = false := beq_false_of_ne (fun e => hne_9_21 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 9 && (q i).val == 36)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 36) = false := beq_false_of_ne (fun e => hne_9_36 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 917382 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 14 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 350 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -2319 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 5947 := by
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
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (9 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ -107 := by
    convert chainVal_zero_le_dpList xq sx1 (-107) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 3391 := by
    convert chainVal_zero_le_dpList xq sx2 3391 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ -274 := by
    convert chainVal_zero_le_dpList xq sx3 (-274) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_34, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) - (0) ≤ -1994 := by
    convert chainVal_zero_le_dpList xq sx4 (-1994) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 1467 := by
    convert chainVal_zero_le_dpList xq sx5 1467 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -2443 := by
    convert chainVal_zero_le_dpList xq sx6 (-2443) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (9 * Sy q 9 ^ 2 + 6 * Sy q 3 ^ 2) ≤ -3039 := by
    convert chainVal_zero_le_dpList yq sy1 (-3039) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (11 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_34, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -2318 := by
    convert chainVal_zero_le_dpList yq sy5 (-2318) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + a15 (xq 6) + b12 (yq 6) + b15 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a19 (xq 9) + b19 (yq 9)) + (m3 (q 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + 0 + 0 + (m4 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m7 (q 33)) + (a13 (xq 34) + a16 (xq 34) + a21 (xq 34) + b13 (yq 34) + b16 (yq 34) + b21 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a24 (xq 38) + b3 (yq 38) + b7 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a14 (xq 48) + a17 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (14 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 9 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 24 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 9 * Sy q 9 ^ 2 + 6 * Sy q 3 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 11 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 992 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-12490) (-9418) 0 5804 0 77440 1) (f7 (-3820) 1 1 0 133952 0 85120) (f7 90240 0 (-8522) 135616 (-7242) 137280 122304) (f7 85120 (-6858) 231552 (-7195) 775 1 100480) (f7 (-12490) 163904 (-12490) 1 69696 (-1738) 10321) (f7 233856 (-12490) (-458) 4548 157248 (-12490) 236160) (f7 (-12490) 130624 142272 5046 (-12490) 259200 (-6225))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 55626 34806 28955 34442 54730 0) (f7 0 35338 18762 15626 18762 34442 0) (f7 62555 29258 15626 12490 15626 29049 62346) (f7 70912 35338 18762 15626 18762 34442 69928) (f7 0 55640 35338 29790 34974 55262 0) (f7 0 0 0 63202 71842 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1280 320 0 (-172) (-492) 0) (f7 0 320 (-640) (-10749) (-640) (-1142) 0) (f7 960 0 (-10068) (-14471) (-960) (-492) (-320)) (f7 640 (-320) (-640) (-960) (-640) 320 0) (f7 0 (-458) (-778) (-640) (-320) 640 0) (f7 0 0 0 (-320) (-640) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 141 1620 1300 1620 1300 0) (f7 0 (-542) (-5086) 340 660 980 0) (f7 2260 (-1320) 340 20 (-8680) 1300 1438) (f7 1940 980 660 340 660 1620 1300) (f7 0 1300 980 660 980 1940 0) (f7 0 0 0 1472 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 14228 14996 16276 18068 20372 0) (f7 0 12436 13204 14484 16276 18580 0) (f7 10900 11156 11924 13204 14996 17300 20116) (f7 10132 10388 11156 12436 14228 16532 19348) (f7 0 10132 10900 12180 13972 16276 0) (f7 0 0 0 12436 14228 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 5794 3874 3234 3874 5794 0) (f7 0 1314 (-606) (-1246) (-606) 1314 0) (f7 1314 (-1886) (-3806) (-4446) (-3806) (-1886) 1314) (f7 (-606) (-3806) (-5726) (-6366) (-5726) (-3806) (-606)) (f7 0 (-4446) (-6366) (-7006) (-6366) (-4446) 0) (f7 0 0 0 (-6366) (-5726) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-2038) 4243 2314 (-8315) 771 0) (f7 0 (-10349) 1543 (-27124) (-21235) (-386) 0) (f7 2700 (-13524) (-26501) (-33243) (-27353) (-771) (-386)) (f7 1543 (-386) (-1543) (-1928) (-21969) (-386) 0) (f7 0 (-771) (-1928) (-14157) (-1928) (-1543) 0) (f7 0 0 0 (-1928) (-1543) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 33258 32101 30173 29016 28630 0) (f7 0 26705 16672 29016 15820 27473 0) (f7 30558 28630 1357 (-5384) 505 27087 27473) (f7 27865 27473 6742 0 26316 27473 27859) (f7 0 27087 18031 13701 25930 26316 0) (f7 0 0 0 25930 26316 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-5632) (-364) 660 0 (-4736) 0) (f7 0 (-896) 128 1684 128 0 0) (f7 (-7377) 0 (-1920) 660 (-364) 209 (-7168)) (f7 (-10550) (-896) 128 1152 128 0 (-9566)) (f7 0 (-5645) (-896) 128 (-532) (-5268) 0) (f7 0 0 0 (-8024) (-11480) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1024 532 (-128) 896 1920 0) (f7 0 0 (-128) (-7168) (-3584) 896 0) (f7 815 (-640) 364 (-10752) (-7168) (-431) 1024) (f7 1024 0 (-3584) (-7168) (-660) 896 (-990)) (f7 0 (-141) 0 (-1172) 364 1388 0) (f7 0 0 0 364 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1004) (-364) 788 0 (-3968) 0) (f7 0 (-896) (-640) 896 (-640) 0 0) (f7 (-896) (-256) (-2944) (-5248) 2048 (-47) (-6144)) (f7 256 (-896) (-640) (-2944) (-640) 0 (-8286)) (f7 0 (-4877) (-896) 256 (-532) (-4500) 0) (f7 0 0 0 (-7000) 620 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1152 532 (-256) 896 2048 0) (f7 0 0 (-4352) (-8192) (-4352) 896 0) (f7 1199 (-896) (-2048) (-12032) 1408 (-687) 896) (f7 1152 0 (-4352) (-8192) (-4352) 896 2048) (f7 0 627 0 (-1428) 364 1004 0) (f7 0 0 0 364 1516 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 404 1812 2264 2189 781 0) (f7 0 1280 0 0 0 2176 0) (f7 0 1408 0 876 2189 1617 0) (f7 1408 1280 0 (-532) 0 2176 0) (f7 0 (-128) 1280 876 1644 (-788) 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-768) (-2412) (-4049) (-2048) 128 0) (f7 0 (-2944) (-8832) 532 (-8832) (-1280) 0) (f7 (-209) (-1617) (-2189) (-17536) (-13184) (-4143) 0) (f7 (-768) (-2176) (-781) (-13184) (-8832) (-2048) 128) (f7 0 (-781) (-2944) (-2264) (-1812) (-404) 0) (f7 0 0 0 (-856) (-2008) 0 0)
private def a0 : Fin 7 → ℤ := f7 81 0 (-445) (-162) (-243) (-323) (-404)
private def a1 : Fin 7 → ℤ := f7 283 202 121 40 (-499) (-121) (-202)
private def a2 : Fin 7 → ℤ := f7 269 189 108 27 (-54) (-135) (-216)
private def a3 : Fin 7 → ℤ := f7 (-27) 0 (-27) 0 (-81) (-162) (-243)
private def b0 : Fin 7 → ℤ := f7 (-8185) (-8185) (-8185) (-8185) (-8185) (-8185) (-8185)
private def b1 : Fin 7 → ℤ := f7 0 0 (-499) 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 165 0 (-293) (-458) (-717) (-883) (-1142)
private def a5 : Fin 7 → ℤ := f7 883 684 424 259 0 (-165) (-458)
private def a6 : Fin 7 → ℤ := f7 505 202 101 0 (-101) (-404) (-505)
private def a7 : Fin 7 → ℤ := f7 707 808 505 404 101 0 (-101)
private def b4 : Fin 7 → ℤ := f7 2718 2654 2462 2398 2334 2392 2328
private def b5 : Fin 7 → ℤ := f7 256 192 0 (-64) (-128) (-71) (-135)
private def b6 : Fin 7 → ℤ := f7 391 263 135 7 135 34 (-94)
private def b7 : Fin 7 → ℤ := f7 357 229 101 (-27) (-128) 0 (-128)
private def a8 : Fin 7 → ℤ := f7 1036 0 760 734 1494 1469 2228
private def a9 : Fin 7 → ℤ := f7 (-2887) (-2127) (-10563) (-1393) (-633) (-659) 101
private def a10 : Fin 7 → ℤ := f7 (-1236) 6218 5814 5942 6548 6676 6804
private def a11 : Fin 7 → ℤ := f7 (-6326) (-5686) (-5834) (-5962) (-5834) (-5450) (-5066)
private def b8 : Fin 7 → ℤ := f7 18851 20652 19421 20019 20273 20780 21378
private def b9 : Fin 7 → ℤ := f7 (-5344) (-5080) (-6311) (-5713) (-5459) (-4952) (-4354)
private def b10 : Fin 7 → ℤ := f7 3800 3928 4056 3800 3928 4824 5548
private def b11 : Fin 7 → ℤ := f7 (-5164) (-4268) (-3884) (-3756) (-3372) (-2732) (-1836)
private def a12 : Fin 7 → ℤ := f7 1442 674 418 256 0 (-162) (-930)
private def a13 : Fin 7 → ℤ := f7 1442 1186 418 162 0 (-256) (-418)
private def a14 : Fin 7 → ℤ := f7 1603 566 579 418 162 0 (-4561)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-3752)
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 (-4493) 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 (-6589) (-6218) (-6056) (-6333) (-5693) (-5322) (-5329)
private def b16 : Fin 7 → ℤ := f7 (-728) (-734) (-4345) (-202) 0 162 323
private def b17 : Fin 7 → ℤ := f7 (-1267) (-155) 7 0 371 741 (-371)
private def a18 : Fin 7 → ℤ := f7 256 303 47 0 47 (-229) (-256)
private def a19 : Fin 7 → ℤ := f7 236 283 (-6232) (-20) 27 (-229) (-276)
private def a20 : Fin 7 → ℤ := f7 (-606) (-559) (-815) (-862) (-815) (-1071) (-1118)
private def a21 : Fin 7 → ℤ := f7 (-2910) (-606) 559 512 256 303 256
private def b18 : Fin 7 → ℤ := f7 (-7754) (-7498) (-7754) (-7498) (-7545) (-7289) (-8569)
private def b19 : Fin 7 → ℤ := f7 (-1071) (-1543) (-6009) (-2567) (-2614) (-2358) (-2614)
private def b20 : Fin 7 → ℤ := f7 303 559 148 559 512 768 0
private def b21 : Fin 7 → ℤ := f7 519 (-249) (-721) (-977) (-721) (-768) (-512)
private def a22 : Fin 7 → ℤ := f7 290 640 0 350 47 108 (-243)
private def a23 : Fin 7 → ℤ := f7 (-640) (-290) (-930) (-579) (-883) (-593) (-1172)
private def a24 : Fin 7 → ℤ := f7 (-2304) 0 (-2587) (-290) 0 (-303) 47
private def b22 : Fin 7 → ℤ := f7 (-7801) (-7848) (-7882) (-7835) (-7882) (-7242) (-7289)
private def b23 : Fin 7 → ℤ := f7 34 (-13) 34 0 (-47) 593 546
private def b24 : Fin 7 → ℤ := f7 0 (-47) (-81) (-34) (-1085) 559 512
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + a15 (xIdx s) + b12 (yIdx s) + b15 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => m3 s
  | 12 => a22 (xIdx s) + b22 (yIdx s)
  | 15 => m4 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a23 (xIdx s) + b23 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m5 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m7 s
  | 34 => a13 (xIdx s) + a16 (xIdx s) + a21 (xIdx s) + b13 (yIdx s) + b16 (yIdx s) + b21 (yIdx s)
  | 37 => m9 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a24 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b24 (yIdx s)
  | 45 => m11 s
  | 48 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 20 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 34 && s.val == 34)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 80 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 660 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 9876 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 160 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -7006 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 96 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 25578 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun s => 6 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -432 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 16 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 25 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -720 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 31 * s ^ 2), (7, a10, 0, fun s => 64 * s ^ 2), (3, a11, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1489 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-8), fun _ => 0), (34, a13, 0, fun _ => 0), (48, a14, 0, fun s => 64 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, (-8), fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, (-2), fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun _ => 0), (34, a21, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -229 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a22, 0, fun _ => 0), (25, a23, 0, fun _ => 0), (38, a24, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -242 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -8185 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 16 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 2463 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 31 * s ^ 2), (7, b10, 2, fun s => 64 * s ^ 2), (3, b11, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 14962 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, 2, fun _ => 0), (34, b13, 0, fun _ => 0), (48, b14, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun s => 92 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -6047 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, (-2), fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -8569 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -7289 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2479657 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1168257 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_34_34 : q 34 ≠ 34) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk5 : i = 5
    · subst hk5; rw [hq5]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3647914 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 80 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 660 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 9876 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -7006 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 96 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 25578 := by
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
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (6 * Sx q 3 ^ 2) ≤ -432 := by
    convert chainVal_zero_le_dpList xq sx0 (-432) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (16 * Sx q 9 ^ 2 + 25 * Sx q 3 ^ 2) ≤ -720 := by
    convert chainVal_zero_le_dpList xq sx1 (-720) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (31 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 1489 := by
    convert chainVal_zero_le_dpList xq sx2 1489 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) - (64 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ -229 := by
    convert chainVal_zero_le_dpList xq sx5 (-229) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -242 := by
    convert chainVal_zero_le_dpList xq sx6 (-242) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ -8185 := by
    convert chainVal_zero_le_dpList yq sy0 (-8185) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (16 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 2463 := by
    convert chainVal_zero_le_dpList yq sy1 2463 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (31 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 14962 := by
    convert chainVal_zero_le_dpList yq sy2 14962 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (92 * Sy q 7 ^ 2) ≤ -6047 := by
    convert chainVal_zero_le_dpList yq sy4 (-6047) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ -8569 := by
    convert chainVal_zero_le_dpList yq sy5 (-8569) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -7289 := by
    convert chainVal_zero_le_dpList yq sy6 (-7289) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 48 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_20, Xf_2, Xf_42, Yf_20, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 34) + a14 (xq 48)) + (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 9) + a20 (xq 24) + a21 (xq 34)) + (a22 (xq 12) + a23 (xq 25) + a24 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 34) + b14 (yq 48)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 9) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + a15 (xq 6) + b12 (yq 6) + b15 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a19 (xq 9) + b19 (yq 9)) + (m3 (q 10)) + 0 + (a22 (xq 12) + b22 (yq 12)) + 0 + 0 + (m4 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a23 (xq 25) + b23 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m7 (q 33)) + (a13 (xq 34) + a16 (xq 34) + a21 (xq 34) + b13 (yq 34) + b16 (yq 34) + b21 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a24 (xq 38) + b3 (yq 38) + b7 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a14 (xq 48) + a17 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (80 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 6 * Sx q 3 ^ 2 + 16 * Sx q 9 ^ 2 + 25 * Sx q 3 ^ 2 + 31 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 64 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 16 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 31 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 92 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 3968 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-3768) (-3000) 1 0 0 19360 0) (f7 (-839) 1 0 0 33488 0 0) (f7 22560 1 (-3000) 33904 (-2680) 34320 30576) (f7 21280 (-1777) 57888 (-1034) 1 0 25120) (f7 (-3768) 40976 (-3768) 1806 17424 (-764) 1378) (f7 58464 (-3768) (-444) 1 39312 (-3768) 59040) (f7 (-3768) 32656 35568 168 (-3768) 64800 (-1876))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 14450 9320 7796 9192 14232 0) (f7 0 9448 5336 4552 5336 9164 17938) (f7 16258 7928 4552 3768 4552 7834 16233) (f7 18480 9480 5336 4552 5336 9224 17970) (f7 0 14546 9452 7964 9324 14362 0) (f7 0 0 0 16458 18618 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 (-174) 0 0 0 0 0) (f7 0 0 (-2248) (-3238) 0 0 0) (f7 0 0 0 0 (-1255) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 (-174) (-1326) 0 (-1389) (-107) 0) (f7 0 0 (-2248) 0 0 0 0) (f7 0 0 (-1295) 0 (-1358) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1088 1280 1600 2048 2624 0) (f7 0 640 832 1152 1600 2176 2880) (f7 256 320 512 832 1280 1856 2560) (f7 64 128 320 640 1088 1664 2368) (f7 0 64 256 576 1024 1600 0) (f7 0 0 0 640 1088 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 932 452 292 452 932 0) (f7 0 (-188) (-668) (-828) (-668) (-188) 612) (f7 (-188) (-988) (-1468) (-1628) (-1468) (-988) (-188)) (f7 (-668) (-1468) (-1948) (-2108) (-1948) (-1468) (-668)) (f7 0 (-1628) (-2108) (-2268) (-2108) (-1628) 0) (f7 0 0 0 (-2108) (-1948) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 6051 6336 2697 5593 5469 0) (f7 0 6206 5717 5345 (-496) 2599 5221) (f7 6206 2398 5215 4974 4850 4974 4691) (f7 5834 3114 4843 (-1965) (-465) 2570 5221) (f7 0 5091 4719 4596 2590 4974 0) (f7 0 0 0 4719 4843 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4973 4354 3865 560 3369 0) (f7 0 4106 (-2356) 3363 (-2596) 500 3121) (f7 3524 3487 3115 2991 2867 0 2997) (f7 3734 3115 2743 2619 (-2565) 2867 3121) (f7 0 2991 2619 53 2619 2991 0) (f7 0 0 0 2619 2743 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1081) 160 416 288 (-864) 0) (f7 0 32 316 (-256) 544 316 60) (f7 (-1594) 256 (-256) (-768) (-256) 350 (-1569)) (f7 (-2520) 0 256 540 412 256 (-2009)) (f7 0 (-1178) 28 220 156 0 0) (f7 0 0 0 (-1794) (-2658) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-156) (-284) (-28) 228 0) (f7 0 (-256) (-1212) (-2108) (-1212) 0 256) (f7 (-374) (-350) (-2108) (-284) (-2108) (-350) (-349)) (f7 (-60) (-316) (-1212) (-288) (-1212) (-60) 224) (f7 0 (-60) (-288) (-480) (-160) (-158) 0) (f7 0 0 0 (-574) (-1054) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-34) 160 348 288 (-672) 0) (f7 0 60 348 (-512) 64 316 28) (f7 (-1338) 288 (-512) (-1088) (-512) 406 (-1313)) (f7 0 0 64 352 444 256 (-1689)) (f7 0 (-986) 28 156 156 (-802) 0) (f7 0 0 0 604 (-2338) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 32 (-156) (-316) (-28) 164 0) (f7 0 (-256) (-444) (-2364) (-64) 0 0) (f7 (-118) (-406) (-156) (-3324) (-2364) (-414) 0) (f7 (-28) (-316) (-64) (-60) (-1404) (-60) 0) (f7 0 (-28) (-288) (-544) (-160) 34 0) (f7 0 0 0 (-318) 128 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-768) (-94) (-67) 90 (-262) 0) (f7 0 (-231) (-583) (-1287) (-583) 53 (-1281)) (f7 (-1089) (-199) (-1287) (-1991) 90 (-105) (-457)) (f7 (-1823) (-262) 90 704 (-583) (-7) (-105)) (f7 0 (-865) (-224) (-235) (-7) (-681) 0) (f7 0 0 0 (-1289) 345 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 359 (-128) (-352) 0 576 0) (f7 0 7 (-352) (-704) (-352) 262 614) (f7 457 105 (-90) (-352) 0 (-514) 447) (f7 299 (-53) 262 419 (-1760) 231 583) (f7 0 262 (-90) 67 94 446 0) (f7 0 0 0 419 446 0 0)
private def a0 : Fin 7 → ℤ := f7 (-3239) (-3239) (-3271) (-3181) (-3181) (-3181) (-3181)
private def a1 : Fin 7 → ℤ := f7 (-247) (-247) (-280) (-247) (-247) (-247) (-247)
private def a2 : Fin 7 → ℤ := f7 (-59) 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 436 412 436 436 436 436 (-1418)
private def b1 : Fin 7 → ℤ := f7 70 70 70 70 0 70 70
private def b2 : Fin 7 → ℤ := f7 (-506) (-506) (-506) (-506) (-506) (-506) (-506)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 66 153 0 (-104) (-64) 22 (-48)
private def a5 : Fin 7 → ℤ := f7 147 201 48 (-22) 17 104 0
private def a6 : Fin 7 → ℤ := f7 227 170 113 57 0 (-57) (-113)
private def a7 : Fin 7 → ℤ := f7 170 202 145 89 32 (-25) (-81)
private def b4 : Fin 7 → ℤ := f7 50 (-184) (-248) (-250) (-218) 0 32
private def b5 : Fin 7 → ℤ := f7 332 64 0 32 64 282 280
private def b6 : Fin 7 → ℤ := f7 0 (-32) 0 21 5 37 (-27)
private def b7 : Fin 7 → ℤ := f7 27 (-37) (-69) (-37) (-64) (-32) 0
private def a8 : Fin 7 → ℤ := f7 31 (-978) 0 (-84) (-31) (-115) (-62)
private def a9 : Fin 7 → ℤ := f7 162 78 131 (-359) 100 (-471) 69
private def a10 : Fin 7 → ℤ := f7 1526 1558 1462 1494 1431 1461 1433
private def a11 : Fin 7 → ℤ := f7 (-1624) (-1464) (-1496) (-1528) (-1496) (-1400) (-2366)
private def b8 : Fin 7 → ℤ := f7 (-512) (-963) (-2457) (-236) (-200) (-164) 40
private def b9 : Fin 7 → ℤ := f7 (-348) (-312) (-276) (-72) (-36) 0 204
private def b10 : Fin 7 → ℤ := f7 288 320 (-359) 560 592 624 799
private def b11 : Fin 7 → ℤ := f7 (-672) (-192) (-96) (-124) 124 92 (-737)
private def a12 : Fin 7 → ℤ := f7 0 (-160) 0 0 0 0 (-1118)
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 (-1599) 0 0
private def a14 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-448) (-352) (-256) (-224) (-128) (-96) 0
private def b13 : Fin 7 → ℤ := f7 (-352) (-256) (-3488) (-128) (-96) 0 96
private def b14 : Fin 7 → ℤ := f7 (-32) 64 96 192 224 320 416
private def b15 : Fin 7 → ℤ := f7 (-448) (-160) (-64) (-32) 64 96 (-576)
private def a16 : Fin 7 → ℤ := f7 2476 2408 1092 2727 2631 2563 2467
private def a17 : Fin 7 → ℤ := f7 (-1520) (-1588) (-1788) (-1752) (-1848) (-1916) (-2012)
private def a18 : Fin 7 → ℤ := f7 213 628 560 492 396 328 232
private def a19 : Fin 7 → ℤ := f7 (-544) (-64) 0 (-68) (-164) (-232) (-520)
private def b16 : Fin 7 → ℤ := f7 4704 3456 2400 1536 864 384 96
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1377)
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 66 36 0 (-30) (-60) (-96) (-126)
private def a21 : Fin 7 → ℤ := f7 156 126 96 60 30 0 (-36)
private def a22 : Fin 7 → ℤ := f7 162 132 96 66 36 0 (-36)
private def a23 : Fin 7 → ℤ := f7 60 30 0 (-36) (-66) (-96) (-132)
private def b20 : Fin 7 → ℤ := f7 (-2384) (-2420) (-2456) (-2392) (-2428) (-2364) (-3963)
private def b21 : Fin 7 → ℤ := f7 1426 1390 1198 938 902 966 930
private def b22 : Fin 7 → ℤ := f7 (-1446) (-1482) (-1518) (-1454) (-1490) (-1426) (-3024)
private def b23 : Fin 7 → ℤ := f7 228 36 (-28) (-64) 0 (-36) 28
private def a24 : Fin 7 → ℤ := f7 70 164 0 24 (-60) 32 22
private def a25 : Fin 7 → ℤ := f7 48 140 (-24) 0 (-84) 9 (-2)
private def a26 : Fin 7 → ℤ := f7 (-1141) (-181) (-82) (-127) 0 (-84) (-60)
private def b24 : Fin 7 → ℤ := f7 (-2517) (-2512) (-2531) (-2520) (-2556) (-2364) (-2370)
private def b25 : Fin 7 → ℤ := f7 (-562) (-598) (-587) (-606) (-601) (-420) (-445)
private def b26 : Fin 7 → ℤ := f7 601 576 587 568 562 754 718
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
  | 13 => a13 (xIdx s) + a16 (xIdx s) + b13 (yIdx s) + b16 (yIdx s)
  | 15 => m4 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a22 (xIdx s) + b22 (yIdx s)
  | 25 => a25 (xIdx s) + b25 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m5 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m7 s
  | 34 => a14 (xIdx s) + a18 (xIdx s) + a23 (xIdx s) + b14 (yIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 37 => m9 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b26 (yIdx s)
  | 45 => m11 s
  | 48 => a15 (xIdx s) + a19 (xIdx s) + b15 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 13 && s.val == 20)) && (!(i.val == 13 && s.val == 34)) && (!(i.val == 34 && s.val == 34)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 16 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -2268 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 30 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 7794 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -3428 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 24 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 1 * s ^ 2), (7, a10, 0, fun s => 16 * s ^ 2), (3, a11, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-6), fun _ => 0), (13, a13, 0, fun _ => 0), (34, a14, 0, fun _ => 0), (48, a15, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a16, 0, fun _ => 0), (6, a17, (-6), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun s => 24 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1139 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a20, (-2), fun _ => 0), (9, a21, 0, fun _ => 0), (24, a22, 0, fun _ => 0), (34, a23, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 36 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a24, 0, fun _ => 0), (25, a25, 0, fun _ => 0), (38, a26, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 80 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 24 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 1 * s ^ 2), (7, b10, 2, fun s => 16 * s ^ 2), (3, b11, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, (-4), fun _ => 0), (13, b13, 0, fun _ => 0), (34, b14, 0, fun _ => 0), (48, b15, 0, fun s => 24 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b16, (-8), fun s => 24 * s ^ 2), (6, b17, 4, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b20, (-2), fun _ => 0), (9, b21, 0, fun _ => 0), (24, b22, 0, fun _ => 0), (34, b23, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -2428 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b24, 0, fun _ => 0), (25, b25, 0, fun _ => 0), (38, b26, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -2364 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 588303 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 328991 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_13_20 : q 13 ≠ 20) (hne_13_34 : q 13 ≠ 34) (hne_34_34 : q 34 ≠ 34) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 13 && (q i).val == 20)) = true := by
      by_cases hi : i = 13
      · subst hi; have : ((q 13).val == 20) = false := beq_false_of_ne (fun e => hne_13_20 (Fin.ext e)); simp [this]
      · have : (i.val == 13) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 13 && (q i).val == 34)) = true := by
      by_cases hi : i = 13
      · subst hi; have : ((q 13).val == 34) = false := beq_false_of_ne (fun e => hne_13_34 (Fin.ext e)); simp [this]
      · have : (i.val == 13) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 34)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 34) = false := beq_false_of_ne (fun e => hne_34_34 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 917294 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -2268 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 30 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 7794 := by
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
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ -3428 := by
    convert chainVal_zero_le_dpList xq sx0 (-3428) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (24 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (1 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx2 1 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ 1139 := by
    convert chainVal_zero_le_dpList xq sx4 1139 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 36 := by
    convert chainVal_zero_le_dpList xq sx5 36 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 80 := by
    convert chainVal_zero_le_dpList xq sx6 80 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (24 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (1 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 13) + b14 (yq 34) + b15 (yq 48)) - (24 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b16 (yq 13) + b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (24 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_5 : (b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -2428 := by
    convert chainVal_zero_le_dpList yq sy5 (-2428) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -2364 := by
    convert chainVal_zero_le_dpList yq sy6 (-2364) dpY_6_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 34) + a15 (xq 48)) + (a16 (xq 13) + a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 4) + a21 (xq 9) + a22 (xq 24) + a23 (xq 34)) + (a24 (xq 12) + a25 (xq 25) + a26 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 13) + b14 (yq 34) + b15 (yq 48)) + (b16 (yq 13) + b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 4) + b21 (yq 9) + b22 (yq 24) + b23 (yq 34)) + (b24 (yq 12) + b25 (yq 25) + b26 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a20 (xq 4) + b20 (yq 4)) + 0 + (a12 (xq 6) + a17 (xq 6) + b12 (yq 6) + b17 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a21 (xq 9) + b21 (yq 9)) + (m3 (q 10)) + 0 + (a24 (xq 12) + b24 (yq 12)) + (a13 (xq 13) + a16 (xq 13) + b13 (yq 13) + b16 (yq 13)) + 0 + (m4 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a22 (xq 24) + b22 (yq 24)) + (a25 (xq 25) + b25 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m7 (q 33)) + (a14 (xq 34) + a18 (xq 34) + a23 (xq 34) + b14 (yq 34) + b18 (yq 34) + b23 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a26 (xq 38) + b3 (yq 38) + b7 (yq 38) + b26 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a15 (xq 48) + a19 (xq 48) + b15 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 30 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 24 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 1 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 24 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 24 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 1 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 24 * Sy q 7 ^ 2 + 24 * Sy q 14 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 800 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L4


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 he_14_44 hn_7_21 hn_34_45 hn_34_34
  let q := toPerm g hinj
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
  have hne_7_21 : q 7 ≠ 21 := fun e => hn_7_21 (by
    have hv : 7 * (g 7).1.val + (g 7).2.val = 21 := congrArg Fin.val e
    have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
  have hne_34_45 : q 34 ≠ 45 := fun e => hn_34_45 (by
    have hv : 7 * (g 34).1.val + (g 34).2.val = 45 := congrArg Fin.val e
    have hlt := (g 34).2.isLt; ext <;> (try simp) <;> omega)
  have hne_34_34 : q 34 ≠ 34 := fun e => hn_34_34 (by
    have hv : 7 * (g 34).1.val + (g 34).2.val = 34 := congrArg Fin.val e
    have hlt := (g 34).2.isLt; ext <;> (try simp) <;> omega)
  by_cases heq_13_34 : q 13 = 34
  · by_cases heq_9_21 : q 9 = 21
    · exact L0.bound q hq_5_4 heq_9_21 hq11 heq_13_34 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 hne_34_34 hne_34_45
    ·
      by_cases heq_9_36 : q 9 = 36
      · exact L1.bound q hq_5_4 heq_9_36 hq11 heq_13_34 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 hne_34_34 hne_34_45
      · exact L2.bound q hq_5_4 hq11 heq_13_34 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 heq_9_21 heq_9_36 hne_34_34 hne_34_45
  ·
    by_cases heq_13_20 : q 13 = 20
    · exact L3.bound q hq_5_4 hq11 heq_13_20 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 hne_34_34 hne_34_45
    · exact L4.bound q hq_5_4 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 heq_13_20 heq_13_34 hne_34_34 hne_34_45

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.solve
