import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4: closes pinned 7x7 outer configuration via 3 coupled-chain LP certificates (d >= 3). -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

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
private def U : Fin 49 → ℤ := f49 (f7 (-152093) (-127517) 0 (-78387) 1 1 1) (f7 5262 1 0 (-97457) 1071616 (-115229) 54378) (f7 1 114485 (-131591) 1084928 (-114924) 1098240 0) (f7 0 (-104154) 1852416 (-112745) 0 1 1) (f7 (-152093) 1311232 (-152093) 104532 2313 (-57217) 28335) (f7 1870848 (-152093) (-53404) (-17963) 1257984 (-152093) 1889280) (f7 (-152093) 1044992 1138176 (-12974) (-152093) 2073600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 617222 554674 615602 842723 0) (f7 0 492207 333788 286114 330759 490159 0) (f7 621899 333999 202269 177181 202269 330759 614992) (f7 557739 286753 177181 152093 177181 284705 550832) (f7 620700 334209 202269 177181 202269 330970 615991) (f7 0 492417 334209 285344 331181 489389 0) (f7 0 0 617883 550869 621470 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 3987 6231 8475 (-57802) 0) (f7 0 12273 0 2244 8976 10618 0) (f7 3297 0 (-2244) 0 6732 17953 28563) (f7 3798 2244 0 2244 8976 20197 35905) (f7 6042 8286 6732 8976 15709 26929 42638) (f7 0 15019 17953 20197 26929 14343 0) (f7 0 0 31759 35905 42638 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 712 6231 8475 (-57802) 0) (f7 0 12273 0 2244 8976 15709 0) (f7 3297 0 (-2244) 0 6732 17953 29173) (f7 3798 2244 (-70692) 2244 8976 (-11228) 35905) (f7 6042 8286 6732 8976 15709 26929 42638) (f7 0 15019 17263 (-8526) 26929 38149 0) (f7 0 0 28483 35215 42638 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-16319) (-6079) 8257 26689 0) (f7 0 (-40895) (-34751) (-24511) (-10175) 8257 0) (f7 (-57279) (-55231) (-49087) (-38847) (-24511) (-6079) 16449) (f7 (-67519) (-65471) (-59327) (-49087) (-34751) (-16319) 6209) (f7 (-73663) (-71615) (-65471) (-55231) (-40895) (-22463) 65) (f7 0 (-73663) (-67519) (-57279) (-42943) (-24511) 0) (f7 0 0 (-65471) (-55231) (-40895) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 8497 5563 8497 0 0) (f7 0 14365 5563 (-64940) 0 8497 0) (f7 31969 (-35048) (-120004) 0 (-2934) 0 8802) (f7 40771 20538 (-162010) (-205635) (-163629) (-2934) 5868) (f7 44010 23472 8802 (-162631) (-120625) 0 8802) (f7 0 13690 (-44787) 8802 (-43378) 8802 0) (f7 0 0 32274 23472 20538 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-305) (-3239) (-305) 8497 0) (f7 0 5563 (-80177) (-6173) (-78768) 5563 0) (f7 23167 (-104949) (-305) (-3239) (-5868) (-2934) 0) (f7 31969 (-124797) 8497 (-315813) (-2934) (-5868) (-2934)) (f7 46639 31969 17299 8497 0 (-2934) 0) (f7 0 40771 26101 17299 (-71847) 5868 0) (f7 0 0 40771 31969 23472 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 81920 118784 163840 217088 0) (f7 0 40960 69632 106496 151552 204800 0) (f7 16384 36864 65536 102400 147456 200704 262144) (f7 20480 40960 69632 106496 151552 204800 266240) (f7 32768 53248 81920 118784 163840 217088 278528) (f7 0 73728 102400 139264 184320 237568 0) (f7 0 0 131072 167936 212992 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 61727 45483 12922 32488 0) (f7 0 11360 38986 (-103659) 19493 16244 0) (f7 55230 38986 (-173654) (-221013) 9746 6498 9746) (f7 (-5909) (-81561) 12995 (-268014) 0 3249 6498) (f7 29239 12995 3249 0 (-169068) 0 9746) (f7 0 9746 0 (-3249) 0 3249 0) (f7 0 0 3249 0 3249 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 51981 (-11930) 25990 18105 0) (f7 0 (-21154) 35737 19493 9746 634 0) (f7 (-7726) (-89232) (-183401) (-230759) (-179813) (-3249) 0) (f7 29239 12995 (-230402) 0 (-3249) (-6498) (-3249)) (f7 19493 3249 (-6498) (-9746) (-6498) (-3249) 0) (f7 0 (-22768) (-90458) (-12995) (-9746) 0 0) (f7 0 0 (-6498) (-9746) (-6498) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-70910) 9812 16384 8192 0) (f7 0 2092 5164 11366 8192 0 0) (f7 (-3239) 4953 13145 (-4118) 16384 8192 14496) (f7 4742 12448 20640 29529 (-4118) 14496 6304) (f7 (-3450) 4742 12934 21126 13145 7981 (-69679)) (f7 0 2861 4742 12934 7771 (-211) 0) (f7 0 0 (-71571) 4742 12934 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-12934) (-4742) 3450 5331 0) (f7 0 211 (-7771) (-12934) (-4742) (-2861) 0) (f7 (-27082) (-7981) (-13145) (-66204) (-13145) (-4742) 3450) (f7 (-6304) (-14496) (-66204) (-94876) (-21337) (-12448) (-4742)) (f7 (-14496) (-8192) (-37532) (-21337) (-13145) (-4953) 3239) (f7 0 0 (-8192) (-11366) (-5164) (-2092) 0) (f7 0 0 (-23065) (-9812) (-26653) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 4408 (-48070) 4408 1765 0) (f7 0 (-29122) (-1264) 4408 1765 (-7451) 0) (f7 (-10690) (-1474) 7742 (-1474) 7742 1765 9216) (f7 (-4844) 4372 13588 (-37169) 16747 9216 0) (f7 (-70576) (-1685) 7531 16747 7531 1554 (-65866)) (f7 0 (-10901) (-1685) 7531 1344 (-7662) 0) (f7 0 0 (-10901) (-44264) (-71346) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 7872 1685 10901 20117 0) (f7 0 7662 (-1344) (-7531) 1685 10901 0) (f7 7662 (-1554) (-7531) (-67969) (-37249) 1685 10901) (f7 0 (-9216) (-16747) (-7531) (-67969) (-4372) 4844) (f7 (-9216) (-1765) (-37249) 1474 (-7742) 1474 10690) (f7 0 7451 (-1765) (-4408) 1264 10480 0) (f7 0 0 (-4408) 4808 (-4408) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 44882 25246 11220 2805 0) (f7 0 72933 47687 28051 14026 5610 0) (f7 112204 81348 56102 36466 22441 14026 11220) (f7 126230 95374 70128 50492 36466 28051 25246) (f7 145866 115009 89763 70128 56102 47687 44882) (f7 0 140255 115009 95374 81348 72933 0) (f7 0 0 145866 126230 112204 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 63818 63818 63818 63818 0) (f7 0 63818 63818 63818 63818 63818 0) (f7 63818 63818 63818 63818 63818 63818 63818) (f7 63818 63818 63818 63818 63818 63818 63818) (f7 63818 63818 63818 63818 63818 63818 63818) (f7 0 63818 63818 63818 63818 63818 0) (f7 0 0 63818 63818 63818 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 8504 (-2760) (-35288) 11475 0) (f7 0 (-2818) 8446 8504 11475 211 0) (f7 (-3028) 8236 19500 19768 22739 11475 211) (f7 (-1278) 9986 (-25411) 19500 (-25411) 16892 5628) (f7 (-40386) 8025 19289 (-25411) 0 11264 (-35677)) (f7 0 (-3239) 8025 13828 11264 (-4307) 0) (f7 0 0 (-3239) 2564 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2564) 3239 (-50997) 0) (f7 0 0 (-11264) (-33523) (-18265) 3239 0) (f7 0 (-11264) 0 (-104303) (-19289) (-8025) 3239) (f7 (-5628) (-34162) (-104303) (-139119) (-8236) (-9986) 1278) (f7 (-211) (-11475) (-69487) (-104303) (-69487) (-8236) 3028) (f7 0 (-211) (-11475) (-8504) (-8446) 2818 0) (f7 0 0 (-211) 2760 (-8504) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 1024 4096 6568 3126 22952 34216
private def a1 : Fin 7 → ℤ := f7 (-121083) (-121083) (-121083) (-121083) (-121083) (-121083) (-121083)
private def a2 : Fin 7 → ℤ := f7 (-99648) (-99648) (-99648) (-99648) (-99648) (-102546) (-99648)
private def a3 : Fin 7 → ℤ := f7 68587 68587 68587 68587 68587 68587 68587
private def a4 : Fin 7 → ℤ := f7 152144 152144 152144 152144 152144 152144 152144
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 29118 20207 5581 5457 5762 5044 6373
private def b1 : Fin 7 → ℤ := f7 (-305) 0 305 610 915 1220 1525
private def b2 : Fin 7 → ℤ := f7 49519 49824 50129 50434 50739 51044 51349
private def b3 : Fin 7 → ℤ := f7 0 305 610 915 1220 1525 1830
private def b4 : Fin 7 → ℤ := f7 (-1220) (-915) (-610) (-305) 0 305 610
private def b5 : Fin 7 → ℤ := f7 (-50129) (-49824) (-49519) (-49214) (-55249) (-48604) (-48299)
private def b6 : Fin 7 → ℤ := f7 (-1525) (-1220) (-915) (-610) (-305) 0 305
private def b7 : Fin 7 → ℤ := f7 (-1220) (-915) (-610) (-305) 0 305 610
private def a8 : Fin 7 → ℤ := f7 15 0 (-15) (-29) (-8403) (-58) (-73)
private def a9 : Fin 7 → ℤ := f7 15 0 (-15) (-29) (-44) (-58) (-73)
private def a10 : Fin 7 → ℤ := f7 (-65) 450 15 (-501) 15 (-530) (-58695)
private def a11 : Fin 7 → ℤ := f7 (-516) 0 (-796) (-1060) (-825) (-1370) (-1496)
private def a12 : Fin 7 → ℤ := f7 2283 1847 2363 (-7718) 1302 1256 1302
private def a13 : Fin 7 → ℤ := f7 (-1382) (-1927) (-2443) (-4026) (-3503) (-5086) (-3532)
private def a14 : Fin 7 → ℤ := f7 516 0 (-545) (-29) (-545) (-980) (-465)
private def a15 : Fin 7 → ℤ := f7 545 29 (-516) 0 (-545) (-951) (-436)
private def b8 : Fin 7 → ℤ := f7 109 0 (-109) (-218) (-327) 2484 (-26922)
private def b9 : Fin 7 → ℤ := f7 109 0 (-109) (-218) (-327) 2484 2375
private def b10 : Fin 7 → ℤ := f7 0 719 1438 1547 828 1547 1752
private def b11 : Fin 7 → ℤ := f7 (-3996) (-3277) (-2767) (-2048) (-1329) (-610) (-5144)
private def b12 : Fin 7 → ℤ := f7 (-1438) (-2157) (-2048) (-1329) (-819) (-710) (-610)
private def b13 : Fin 7 → ℤ := f7 (-14406) (-13687) (-12968) (-12249) (-410) 719 0
private def b14 : Fin 7 → ℤ := f7 (-109) 610 (-109) 0 719 1438 2157
private def b15 : Fin 7 → ℤ := f7 (-2266) (-1547) (-2266) (-2157) (-2506) (-1787) 0
private def a16 : Fin 7 → ℤ := f7 (-2402) (-3566) 0 (-2151) (-999) (-2163) 1403
private def a17 : Fin 7 → ℤ := f7 (-239) (-1403) 2163 12 1164 0 3566
private def a18 : Fin 7 → ℤ := f7 23904 20832 19529 19834 18530 21602 27710
private def a19 : Fin 7 → ℤ := f7 0 (-1024) 3675 (-581) 1627 (-1445) (-5578)
private def a20 : Fin 7 → ℤ := f7 (-11939) (-17059) (-21119) (-33407) (-22459) (-23483) (-24507)
private def b16 : Fin 7 → ℤ := f7 3998 (-20565) 5381 3588 1794 0 3178
private def b17 : Fin 7 → ℤ := f7 21534 19740 22918 21124 19330 0 20714
private def b18 : Fin 7 → ℤ := f7 (-21738) (-22685) (-25326) (-26272) (-25248) (-20637) (-17087)
private def b19 : Fin 7 → ℤ := f7 (-30710) (-9129) (-6057) (-5592) (-3028) (-2564) 0
private def b20 : Fin 7 → ℤ := f7 465 1489 3493 4009 3493 8105 13225
private def a21 : Fin 7 → ℤ := f7 0 (-22944) 0 (-7119) (-14238) (-14238) (-14238)
private def a22 : Fin 7 → ℤ := f7 (-59082) (-22944) (-22944) (-22944) (-22944) (-22944) (-30063)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 (-788) 0 (-7119)
private def a24 : Fin 7 → ℤ := f7 0 (-28846) 0 0 0 (-30230) (-14238)
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 90587 54723 25537 3029 (-12801) (-21954) (-24537)
private def b22 : Fin 7 → ℤ := f7 (-74899) (-74035) (-73280) (-72416) (-71660) (-70796) (-105154)
private def b23 : Fin 7 → ℤ := f7 (-864) 0 864 1620 2484 (-3479) 4103
private def b24 : Fin 7 → ℤ := f7 193612 194367 195232 195987 196851 197606 198471
private def b25 : Fin 7 → ℤ := f7 (-1620) (-755) 0 864 1620 2484 3239
private def b26 : Fin 7 → ℤ := f7 (-105839) (-103246) (-102491) (-101627) (-100871) (-100007) (-104328)
private def a27 : Fin 7 → ℤ := f7 0 (-4648) (-1314) (-2317) (-1525) (-4183) (-10216)
private def a28 : Fin 7 → ℤ := f7 0 (-4648) (-1866) (-2869) (-1525) (-4183) (-2840)
private def a29 : Fin 7 → ℤ := f7 (-3849) (-3195) (-4060) (-3406) (-4270) (-3617) (-29062)
private def a30 : Fin 7 → ℤ := f7 3072 0 654 (-211) 443 (-421) 232
private def a31 : Fin 7 → ℤ := f7 2629 (-443) 211 (-654) 0 (-864) (-211)
private def a32 : Fin 7 → ℤ := f7 0 3072 2208 2861 1997 2651 (-12709)
private def b27 : Fin 7 → ℤ := f7 552 (-11533) 0 (-138) 0 (-138) 0
private def b28 : Fin 7 → ℤ := f7 (-12317) 0 138 0 138 0 138
private def b29 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b30 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b31 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b32 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a33 : Fin 7 → ℤ := f7 152660 (-9209) 0 (-3936) (-999) (-8439) (-8526)
private def a34 : Fin 7 → ℤ := f7 (-13523) (-8490) (-3457) (-5033) (-3341) (-7720) (-9477)
private def a35 : Fin 7 → ℤ := f7 4445 2687 (-1692) 0 (-1576) 3457 8490
private def b33 : Fin 7 → ℤ := f7 118769 74796 7785 6703 4198 0 2150
private def b34 : Fin 7 → ℤ := f7 (-4096) (-1990) 0 2106 3028 58 (-2912)
private def b35 : Fin 7 → ℤ := f7 1990 (-980) (-3951) (-3028) (-2106) 0 1990
private def a36 : Fin 7 → ℤ := f7 (-10850) 12716 14125 12077 0 11438 12847
private def a37 : Fin 7 → ℤ := f7 (-115491) (-114082) (-114082) (-112673) (-114721) (-113312) (-161237)
private def a38 : Fin 7 → ℤ := f7 94321 94321 95730 95730 97139 98548 96500
private def a39 : Fin 7 → ℤ := f7 (-1540) (-131) (-131) 1278 (-770) 639 (-1409)
private def a40 : Fin 7 → ℤ := f7 770 (-1278) 131 131 1540 1540 2949
private def b36 : Fin 7 → ℤ := f7 0 (-36929) (-35804) (-36929) (-117943) (-34881) (-33756)
private def b37 : Fin 7 → ℤ := f7 (-1126) 0 922 2048 922 2048 (-34881)
private def b38 : Fin 7 → ℤ := f7 (-4176) (-5302) (-5861) (-16137) (-37075) (-5018) (-5861)
private def b39 : Fin 7 → ℤ := f7 (-2331) (-1206) (-283) 842 (-283) 842 0
private def b40 : Fin 7 → ℤ := f7 1285 2128 1285 2411 1285 937 3333
private def a41 : Fin 7 → ℤ := f7 (-46189) 4771 0 2535 0 5541 3515
private def a42 : Fin 7 → ℤ := f7 (-47805) (-45270) (-50042) (-47507) (-46026) (-44501) (-46527)
private def a43 : Fin 7 → ℤ := f7 3893 5374 5164 3137 0 6144 8679
private def b41 : Fin 7 → ℤ := f7 (-1554) 22 0 (-1576) 0 2070 2048
private def b42 : Fin 7 → ℤ := f7 (-7960) (-472) (-2048) (-2070) (-494) 1576 0
private def b43 : Fin 7 → ℤ := f7 472 2048 472 450 (-530) 4096 2520
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a10 (xIdx s) + b1 (yIdx s) + b10 (yIdx s)
  | 3 => a19 (xIdx s) + b19 (yIdx s)
  | 4 => a37 (xIdx s) + b37 (yIdx s)
  | 5 => a0 (xIdx s) + a11 (xIdx s) + b0 (yIdx s) + b11 (yIdx s)
  | 6 => a22 (xIdx s) + a29 (xIdx s) + b22 (yIdx s) + b29 (yIdx s)
  | 7 => a18 (xIdx s) + b18 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a8 (xIdx s) + b2 (yIdx s) + b8 (yIdx s)
  | 9 => m2 s + a38 (xIdx s) + b38 (yIdx s)
  | 10 => a34 (xIdx s) + b34 (yIdx s)
  | 12 => a41 (xIdx s) + b41 (yIdx s)
  | 13 => m3 s + a23 (xIdx s) + a27 (xIdx s) + b23 (yIdx s) + b27 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a12 (xIdx s) + a36 (xIdx s) + b3 (yIdx s) + b12 (yIdx s) + b36 (yIdx s)
  | 15 => m6 s + a16 (xIdx s) + b16 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 20 => m12 s + a4 (xIdx s) + a13 (xIdx s) + a21 (xIdx s) + a30 (xIdx s) + b4 (yIdx s) + b13 (yIdx s) + b21 (yIdx s) + b30 (yIdx s)
  | 21 => m13 s + a33 (xIdx s) + b33 (yIdx s)
  | 22 => m14 s
  | 24 => a39 (xIdx s) + b39 (yIdx s)
  | 25 => a42 (xIdx s) + b42 (yIdx s)
  | 26 => m1 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 27 => m4 s + a20 (xIdx s) + a24 (xIdx s) + a28 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b28 (yIdx s)
  | 31 => m7 s + a17 (xIdx s) + b17 (yIdx s)
  | 32 => a6 (xIdx s) + a14 (xIdx s) + a35 (xIdx s) + b6 (yIdx s) + b14 (yIdx s) + b35 (yIdx s)
  | 33 => m9 s
  | 34 => a25 (xIdx s) + a31 (xIdx s) + a40 (xIdx s) + b25 (yIdx s) + b31 (yIdx s) + b40 (yIdx s)
  | 37 => m11 s
  | 38 => a7 (xIdx s) + a15 (xIdx s) + a43 (xIdx s) + b7 (yIdx s) + b15 (yIdx s) + b43 (yIdx s)
  | 45 => m15 s
  | 48 => a26 (xIdx s) + a32 (xIdx s) + b26 (yIdx s) + b32 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 1 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 561 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 10031 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 512 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -75711 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 733 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2665 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 1024 * ((2 + X s0) ^ 2 + (10 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 812 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -3233 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 701 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 58 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 0 * ((-6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 63818 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 256 * s ^ 2), (2, a1, 6, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (20, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (32, a6, 0, fun _ => 0), (38, a7, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a8, 6, fun _ => 0), (26, a9, 0, fun s => 132 * s ^ 2), (2, a10, 6, fun _ => 0), (5, a11, 0, fun _ => 0), (14, a12, 0, fun _ => 0), (20, a13, 0, fun _ => 0), (32, a14, 0, fun _ => 0), (38, a15, 0, fun s => 136 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a16, (-6), fun _ => 0), (31, a17, 0, fun s => 211 * s ^ 2), (7, a18, 2, fun s => 512 * s ^ 2), (3, a19, (-4), fun _ => 0), (27, a20, 0, fun s => 256 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1750 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a21, 6, fun _ => 0), (6, a22, 0, fun _ => 0), (13, a23, 0, fun _ => 0), (27, a24, 0, fun _ => 0), (34, a25, 0, fun _ => 0), (48, a26, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -22944 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a27, 6, fun _ => 0), (27, a28, 0, fun s => 34 * s ^ 2), (6, a29, 0, fun _ => 0), (20, a30, 0, fun _ => 0), (34, a31, 0, fun _ => 0), (48, a32, 0, fun s => 768 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 19 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a33, (-6), fun s => 1280 * s ^ 2), (10, a34, 0, fun _ => 0), (32, a35, 0, fun s => 1280 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -13558 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a36, 2, fun _ => 0), (4, a37, 0, fun _ => 0), (9, a38, 0, fun _ => 0), (24, a39, 0, fun _ => 0), (34, a40, 0, fun s => 512 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a41, 0, fun _ => 0), (25, a42, 0, fun _ => 0), (38, a43, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -36591 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 256 * s ^ 2), (2, b1, 4, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (20, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (32, b6, 0, fun _ => 0), (38, b7, 0, fun s => 76 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 5960 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b8, 6, fun _ => 0), (26, b9, 0, fun s => 206 * s ^ 2), (2, b10, (-6), fun _ => 0), (5, b11, 0, fun _ => 0), (14, b12, 0, fun _ => 0), (20, b13, 0, fun _ => 0), (32, b14, 0, fun _ => 0), (38, b15, 0, fun s => 179 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 16 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b16, (-6), fun _ => 0), (31, b17, 0, fun s => 211 * s ^ 2), (7, b18, 0, fun s => 512 * s ^ 2), (3, b19, 2, fun _ => 0), (27, b20, 0, fun s => 256 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 29 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b21, (-6), fun s => 834 * s ^ 2), (6, b22, 0, fun _ => 0), (13, b23, 0, fun _ => 0), (27, b24, 0, fun _ => 0), (34, b25, 0, fun _ => 0), (48, b26, 0, fun s => 216 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 13 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b27, (-6), fun _ => 0), (27, b28, 0, fun s => 34 * s ^ 2), (6, b29, 0, fun _ => 0), (20, b30, 0, fun _ => 0), (34, b31, 0, fun _ => 0), (48, b32, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b33, (-4), fun s => 1280 * s ^ 2), (10, b34, 0, fun _ => 0), (32, b35, 0, fun s => 1280 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -922 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b36, 10, fun _ => 0), (4, b37, 0, fun _ => 0), (9, b38, 0, fun _ => 0), (24, b39, 0, fun _ => 0), (34, b40, 0, fun s => 512 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b41, 0, fun _ => 0), (25, b42, 0, fun _ => 0), (38, b43, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 2048 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 13914411 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 15439451 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 1) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, Bool.and_true]
  have hlink : ∀ i : Fin 49, 128 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 29353862 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 561 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 10031 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -75711 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_13, Xf_7, Yf_41, Yf_13, Yf_7]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 733 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 2665 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m5 (q 14) - 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_47, Yf_13, Yf_47]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 812 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -3233 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m12 (q 20) - 701 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 58 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : m13 (q 21) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 63818 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_1, Yf_1]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) - (256 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) - (132 * Sx q 9 ^ 2 + 136 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27)) - (211 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2) ≤ 1750 := by
    convert chainVal_zero_le_dpList xq sx2 1750 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_1, Xf_0]; ring
  have hcx_3 : (a21 (xq 20) + a22 (xq 6) + a23 (xq 13) + a24 (xq 27) + a25 (xq 34) + a26 (xq 48)) - (0) ≤ -22944 := by
    convert chainVal_zero_le_dpList xq sx3 (-22944) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a27 (xq 13) + a28 (xq 27) + a29 (xq 6) + a30 (xq 20) + a31 (xq 34) + a32 (xq 48)) - (34 * Sx q 14 ^ 2 + 768 * Sx q 7 ^ 2) ≤ 19 := by
    convert chainVal_zero_le_dpList xq sx4 19 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a33 (xq 21) + a34 (xq 10) + a35 (xq 32)) - (1280 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2) ≤ -13558 := by
    convert chainVal_zero_le_dpList xq sx5 (-13558) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_1]; ring
  have hcx_6 : (a36 (xq 14) + a37 (xq 4) + a38 (xq 9) + a39 (xq 24) + a40 (xq 34)) - (512 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_13, Xf_7, Xf_47]; ring
  have hcx_7 : (a41 (xq 12) + a42 (xq 25) + a43 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ -36591 := by
    convert chainVal_zero_le_dpList xq sx7 (-36591) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) - (256 * Sy q 6 ^ 2 + 76 * Sy q 3 ^ 2) ≤ 5960 := by
    convert chainVal_zero_le_dpList yq sy0 5960 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_1 : (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) - (206 * Sy q 9 ^ 2 + 179 * Sy q 3 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy1 16 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27)) - (211 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2) ≤ 29 := by
    convert chainVal_zero_le_dpList yq sy2 29 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_1, Yf_0]; ring
  have hcy_3 : (b21 (yq 20) + b22 (yq 6) + b23 (yq 13) + b24 (yq 27) + b25 (yq 34) + b26 (yq 48)) - (834 * Sy q 21 ^ 2 + 216 * Sy q 7 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList yq sy3 13 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_4 : (b27 (yq 13) + b28 (yq 27) + b29 (yq 6) + b30 (yq 20) + b31 (yq 34) + b32 (yq 48)) - (34 * Sy q 14 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_5 : (b33 (yq 21) + b34 (yq 10) + b35 (yq 32)) - (1280 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2) ≤ -922 := by
    convert chainVal_zero_le_dpList yq sy5 (-922) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_1]; ring
  have hcy_6 : (b36 (yq 14) + b37 (yq 4) + b38 (yq 9) + b39 (yq 24) + b40 (yq 34)) - (512 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_13, Yf_7, Yf_47]; ring
  have hcy_7 : (b41 (yq 12) + b42 (yq 25) + b43 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ 2048 := by
    convert chainVal_zero_le_dpList yq sy7 2048 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_7, Yf_41, Yf_7]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 20)) + (m13 (q 21)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) + (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) + (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27)) + (a21 (xq 20) + a22 (xq 6) + a23 (xq 13) + a24 (xq 27) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 13) + a28 (xq 27) + a29 (xq 6) + a30 (xq 20) + a31 (xq 34) + a32 (xq 48)) + (a33 (xq 21) + a34 (xq 10) + a35 (xq 32)) + (a36 (xq 14) + a37 (xq 4) + a38 (xq 9) + a39 (xq 24) + a40 (xq 34)) + (a41 (xq 12) + a42 (xq 25) + a43 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) + (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) + (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27)) + (b21 (yq 20) + b22 (yq 6) + b23 (yq 13) + b24 (yq 27) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 13) + b28 (yq 27) + b29 (yq 6) + b30 (yq 20) + b31 (yq 34) + b32 (yq 48)) + (b33 (yq 21) + b34 (yq 10) + b35 (yq 32)) + (b36 (yq 14) + b37 (yq 4) + b38 (yq 9) + b39 (yq 24) + b40 (yq 34)) + (b41 (yq 12) + b42 (yq 25) + b43 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a10 (xq 2) + b1 (yq 2) + b10 (yq 2)) + (a19 (xq 3) + b19 (yq 3)) + (a37 (xq 4) + b37 (yq 4)) + (a0 (xq 5) + a11 (xq 5) + b0 (yq 5) + b11 (yq 5)) + (a22 (xq 6) + a29 (xq 6) + b22 (yq 6) + b29 (yq 6)) + (a18 (xq 7) + b18 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a8 (xq 8) + b2 (yq 8) + b8 (yq 8)) + (m2 (q 9) + a38 (xq 9) + b38 (yq 9)) + (a34 (xq 10) + b34 (yq 10)) + 0 + (a41 (xq 12) + b41 (yq 12)) + (m3 (q 13) + a23 (xq 13) + a27 (xq 13) + b23 (yq 13) + b27 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a12 (xq 14) + a36 (xq 14) + b3 (yq 14) + b12 (yq 14) + b36 (yq 14)) + (m6 (q 15) + a16 (xq 15) + b16 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + (m12 (q 20) + a4 (xq 20) + a13 (xq 20) + a21 (xq 20) + a30 (xq 20) + b4 (yq 20) + b13 (yq 20) + b21 (yq 20) + b30 (yq 20)) + (m13 (q 21) + a33 (xq 21) + b33 (yq 21)) + (m14 (q 22)) + 0 + (a39 (xq 24) + b39 (yq 24)) + (a42 (xq 25) + b42 (yq 25)) + (m1 (q 26) + a5 (xq 26) + a9 (xq 26) + b5 (yq 26) + b9 (yq 26)) + (m4 (q 27) + a20 (xq 27) + a24 (xq 27) + a28 (xq 27) + b20 (yq 27) + b24 (yq 27) + b28 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a17 (xq 31) + b17 (yq 31)) + (a6 (xq 32) + a14 (xq 32) + a35 (xq 32) + b6 (yq 32) + b14 (yq 32) + b35 (yq 32)) + (m9 (q 33)) + (a25 (xq 34) + a31 (xq 34) + a40 (xq 34) + b25 (yq 34) + b31 (yq 34) + b40 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a7 (xq 38) + a15 (xq 38) + a43 (xq 38) + b7 (yq 38) + b15 (yq 38) + b43 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a26 (xq 48) + a32 (xq 48) + b26 (yq 48) + b32 (yq 48)) = _; abel
  have hbud : (561 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 733 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 812 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 701 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 256 * Sx q 6 ^ 2 + 132 * Sx q 9 ^ 2 + 136 * Sx q 3 ^ 2 + 211 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2 + 34 * Sx q 14 ^ 2 + 768 * Sx q 7 ^ 2 + 1280 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 256 * Sy q 6 ^ 2 + 76 * Sy q 3 ^ 2 + 206 * Sy q 9 ^ 2 + 179 * Sy q 3 ^ 2 + 211 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2 + 834 * Sy q 21 ^ 2 + 216 * Sy q 7 ^ 2 + 34 * Sy q 14 ^ 2 + 1280 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 5120 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 21), sq_nonneg (Sy q 21)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 43496 45032 45598 0 0 0 48979) (f7 47761 49953 0 46248 66976 1 0) (f7 0 60752 46085 67808 45224 68640 0) (f7 0 46661 115776 47884 49676 0 1) (f7 43496 81952 43496 60174 1 48076 172514) (f7 116928 43496 50216 0 78624 43496 118080) (f7 43496 50240 71136 51980 43496 129600 47116)
private def V : Fin 49 → ℤ := f49 (f7 0 (-1229) (-14667) (-18283) (-14219) 0 0) (f7 0 (-22027) (-32200) (-35034) (-32200) (-22027) 0) (f7 (-14475) (-32200) (-40360) (-41928) (-40360) (-32200) (-14475)) (f7 (-18248) (-35112) (-41928) (-43496) (-41928) (-35112) (-18376)) (f7 (-14347) (-32200) (-40360) (-41928) (-40360) (-32200) (-14248)) (f7 0 (-22312) (-32200) (-35112) (-32200) (-22312) 0) (f7 0 0 0 (-18518) (-14259) 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-149) (-280) (-216) (-85) (-3938) 0) (f7 0 120 (-400) (-1118) 45 437 0) (f7 (-64) (-400) (-2896) (-400) (-2451) 607 1260) (f7 (-195) (-1091) (-400) (-6915) 122 775 1651) (f7 (-64) 0 (-8) (-4480) 514 1167 2081) (f7 0 392 383 514 906 745 0) (f7 0 0 0 1167 1559 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 4659 4651 4715 4845 639 0) (f7 0 5051 4531 4584 4715 4960 0) (f7 4566 4531 4400 4531 2035 5237 4566) (f7 4736 4661 0 4661 0 5629 6281) (f7 4867 4931 4800 54 2038 5975 4342) (f7 0 5322 5192 5322 4554 5322 0) (f7 0 0 0 5975 4356 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 3328 3712 4352 5248 6400 0) (f7 0 2176 2560 3200 4096 5248 0) (f7 1152 1280 1664 2304 3200 4352 5760) (f7 512 640 1024 1664 2560 3712 5120) (f7 128 256 640 1280 2176 3328 4736) (f7 0 128 512 1152 2048 3200 0) (f7 0 0 0 1280 2176 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 768 192 0 192 (-384) 0) (f7 0 576 0 (-192) (-384) (-205) 0) (f7 1728 (-2611) (-8465) (-384) (-576) (-384) (-589)) (f7 2304 960 (-10990) (-576) (-10542) (-576) (-781)) (f7 2496 (-2384) 192 (-10478) (-576) (-3164) (-589)) (f7 0 973 (-3153) (-4049) 0 192 0) (f7 0 0 0 1152 960 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 1165 589 384 192 384 0) (f7 0 (-257) 397 192 0 192 0) (f7 2125 (-7566) 589 13 (-192) (-7117) (-192)) (f7 1805 1728 (-15945) (-18197) (-384) (-8298) (-384)) (f7 2224 (-7339) 960 384 (-14016) (-384) (-192)) (f7 0 2496 1536 (-5291) 384 192 0) (f7 0 0 0 1920 1344 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 4760 3310 (-399) 1653 (-123) 0) (f7 0 3314 (-4915) (-6676) (-5043) 411 0) (f7 3314 (-5050) (-10983) (-14010) (-4) (-211) (-4)) (f7 (-218) (-6245) (-13523) (-16549) (-211) (-418) (-211)) (f7 1657 (-4822) (-10756) (-207) (-10884) (-211) (-4)) (f7 0 414 (-4822) (-414) (-207) 0 0) (f7 0 0 0 (-207) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 4764 2152 1173 1657 1450 0) (f7 0 (-990) (-4911) (-6672) 621 414 0) (f7 1561 (-5046) (-10980) 621 0 (-207) 0) (f7 1034 1246 621 (-16738) (-207) (-414) (-207)) (f7 1660 625 4 (-207) (-414) (-207) 0) (f7 0 418 (-4819) (-411) (-207) 0 0) (f7 0 0 0 (-204) 4 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 (-11159) (-1436) (-924) (-412) (-12388) 0) (f7 0 (-3321) (-924) (-683) (-924) (-1436) 0) (f7 (-604) (-924) (-412) (-171) (-412) (-924) (-5689)) (f7 (-1116) (-604) (-924) (-412) (-1564) (-476) (-924)) (f7 (-604) (-924) (-412) (-924) (-412) (-924) (-5916)) (f7 0 (-3036) (-924) (-412) (-924) (-832) 0) (f7 0 0 0 (-4238) (-1436) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 1344 1436 924 (-256) (-4395) 0) (f7 0 832 924 412 924 832 0) (f7 1436 924 412 924 412 924 0) (f7 412 476 (-2788) 683 924 604 1116) (f7 (-128) 924 (-996) (-2788) 412 924 604) (f7 0 1436 924 683 924 1116 0) (f7 0 0 0 924 1436 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-8634) (-3356) (-2460) 690 (-9864) 0) (f7 0 (-1436) 576 690 576 (-1436) 0) (f7 1024 576 576 1692 1116 576 0) (f7 448 1024 (-576) (-1728) 1692 1116 (-2368)) (f7 0 576 1116 (-576) 1116 576 0) (f7 0 (-1152) 576 1116 576 (-1152) 0) (f7 0 0 0 540 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 576 0 (-540) (-1116) (-4872) 0) (f7 0 0 (-576) (-1116) (-576) 0 0) (f7 0 (-576) (-1116) (-540) (-1116) (-576) 0) (f7 (-540) (-1116) (-4800) (-6720) (-4800) (-1024) (-448)) (f7 0 (-576) (-1116) (-4800) (-1116) (-576) (-1024)) (f7 0 0 (-576) (-1116) (-576) 0 0) (f7 0 0 0 (-114) (-1077) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1153 288 0) (f7 0 0 0 0 0 576 0) (f7 0 0 0 0 0 0 1153) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 56499 56196 56015 55955 56015 0) (f7 0 56559 56257 56075 56015 56075 0) (f7 57163 56740 56438 56257 56196 56257 56438) (f7 57466 57043 56740 56559 56499 56559 56740) (f7 57889 57466 57163 56982 56922 56982 57163) (f7 0 58010 57707 57526 57466 57526 0) (f7 0 0 0 58191 58131 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 420 277 (-427) 277 (-7972) 0) (f7 0 (-825) 420 277 420 (-825) 0) (f7 (-284) 420 1124 (-1756) 1124 420 (-2425)) (f7 (-1628) 356 420 (-3164) (-1756) 740 (-1500)) (f7 (-2553) 420 1124 (-1756) 1124 576 (-128)) (f7 0 (-540) 704 704 576 (-128) 0) (f7 0 0 0 0 (-128) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 832 128 0 (-320) (-3307) 0) (f7 0 128 (-576) (-704) (-704) 0 0) (f7 128 (-576) (-1124) (-6308) (-1124) (-420) 284) (f7 (-36) (-740) (-6308) 284 (-420) (-1892) 348) (f7 284 (-420) (-1124) (-420) (-4132) (-420) 284) (f7 0 284 (-420) (-277) (-420) 284 0) (f7 0 0 0 427 (-277) 0 0)
private def a0 : Fin 7 → ℤ := f7 53195 53259 53451 53544 53338 54795 55499
private def a1 : Fin 7 → ℤ := f7 (-54) (-54) (-54) (-54) (-54) (-54) (-54)
private def a2 : Fin 7 → ℤ := f7 54 0 54 54 (-343) 54 54
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 1344 768 256 0 (-192) (-256) (-192)
private def b1 : Fin 7 → ℤ := f7 (-3904) 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-445) 0 0
private def b3 : Fin 7 → ℤ := f7 (-45483) (-45483) (-45483) (-45483) (-45483) (-45483) (-45483)
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 45483 45483 45483 45483 45483 45483 45483
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 107 54 0 51 (-3) (-24) (-6)
private def a9 : Fin 7 → ℤ := f7 54 0 (-54) (-3) (-57) (-77) (-60)
private def a10 : Fin 7 → ℤ := f7 (-14) (-64) 0 (-64) 0 (-64) (-128)
private def a11 : Fin 7 → ℤ := f7 (-64) 0 (-64) (-128) (-178) (-228) (-178)
private def a12 : Fin 7 → ℤ := f7 158301 158251 158315 158251 158187 158137 158187
private def a13 : Fin 7 → ℤ := f7 (-158315) (-158379) (-158443) (-158507) (-158557) (-158621) (-158670)
private def a14 : Fin 7 → ℤ := f7 114 50 (-14) (-64) (-14) (-64) 0
private def a15 : Fin 7 → ℤ := f7 64 0 (-64) 0 (-64) 0 (-50)
private def b8 : Fin 7 → ℤ := f7 353 353 353 353 353 0 353
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-3776)
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-54260) (-54260) (-54260) (-54260) (-54260) (-54260) (-54260)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 54260 54260 54260 54260 54260 54260 54260
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 (-135) (-308) 0 (-532) (-228) (-401) (-92)
private def a17 : Fin 7 → ℤ := f7 (-1303) 92 401 60 173 0 308
private def a18 : Fin 7 → ℤ := f7 6052 5732 5796 5505 5569 6017 6095
private def a19 : Fin 7 → ℤ := f7 47400 47592 47400 47336 47400 47592 47528
private def a20 : Fin 7 → ℤ := f7 (-53693) (-53885) (-53949) (-53885) (-53971) (-53501) (-54205)
private def b16 : Fin 7 → ℤ := f7 7 (-301) (-128) (-173) 0 (-173) 128
private def b17 : Fin 7 → ℤ := f7 (-1260) (-128) 45 0 173 0 301
private def b18 : Fin 7 → ℤ := f7 (-170) (-490) (-426) (-490) (-365) (-362) (-42)
private def b19 : Fin 7 → ℤ := f7 256 320 128 (-64) 128 320 256
private def b20 : Fin 7 → ℤ := f7 (-256) (-64) (-256) (-2283) (-256) (-427) 0
private def a21 : Fin 7 → ℤ := f7 219083 218912 218848 218678 218614 218443 218379
private def a22 : Fin 7 → ℤ := f7 (-472) (-171) (-377) (-377) (-377) (-420) (-590)
private def a23 : Fin 7 → ℤ := f7 111 412 412 249 185 14 (-50)
private def a24 : Fin 7 → ℤ := f7 235 64 0 (-164) (-206) (-2268) (-249)
private def a25 : Fin 7 → ℤ := f7 441 270 206 43 0 (-43) (-43)
private def a26 : Fin 7 → ℤ := f7 (-704) (-192) (-356) (-398) (-398) (-441) (-1294)
private def b21 : Fin 7 → ℤ := f7 0 0 0 (-426) (-661) 96 (-43)
private def b22 : Fin 7 → ℤ := f7 1045 1289 1331 1331 1331 1289 (-887)
private def b23 : Fin 7 → ℤ := f7 (-43) 0 1246 1490 798 781 1533
private def b24 : Fin 7 → ℤ := f7 116319 116361 115496 116319 116319 116276 116319
private def b25 : Fin 7 → ℤ := f7 (-119268) (-119311) (-119311) (-119311) (-119311) (-119311) (-119268)
private def b26 : Fin 7 → ℤ := f7 0 43 85 85 85 43 (-171)
private def a27 : Fin 7 → ℤ := f7 0 (-592) 0 0 0 (-306) 0
private def a28 : Fin 7 → ℤ := f7 2538 0 2538 1706 2538 2232 2232
private def a29 : Fin 7 → ℤ := f7 (-3130) (-3379) (-3130) (-3130) (-3130) (-3130) (-3130)
private def a30 : Fin 7 → ℤ := f7 0 (-1546) 0 0 0 0 0
private def a31 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a32 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 54938 55679 55679 54987 55679 55679 55679
private def b28 : Fin 7 → ℤ := f7 (-2061) 0 0 0 0 0 0
private def b29 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b30 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b31 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b32 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a33 : Fin 7 → ℤ := f7 320 0 (-242) (-484) (-548) (-612) (-676)
private def a34 : Fin 7 → ℤ := f7 (-640) (-320) 0 64 0 (-242) (-562)
private def a35 : Fin 7 → ℤ := f7 242 (-398) (-334) (-384) (-320) 0 320
private def b33 : Fin 7 → ℤ := f7 2944 (-261) 711 252 505 0 839
private def b34 : Fin 7 → ℤ := f7 (-128) 192 512 498 512 192 0
private def b35 : Fin 7 → ℤ := f7 (-716) (-908) (-1228) (-1214) (-1602) (-908) (-588)
private def a36 : Fin 7 → ℤ := f7 (-862) (-862) 0 (-676) 0 (-78) 0
private def a37 : Fin 7 → ℤ := f7 97696 100846 100846 100924 100846 100924 100846
private def a38 : Fin 7 → ℤ := f7 (-4204) (-1018) (-1737) (-940) (-940) (-862) (-940)
private def a39 : Fin 7 → ℤ := f7 (-5120) (-1970) (-1970) (-1892) (-1970) (-1892) (-1892)
private def a40 : Fin 7 → ℤ := f7 1892 1372 1892 1892 1970 1970 2048
private def b36 : Fin 7 → ℤ := f7 1024 2190 3868 1196 6144 9358 13084
private def b37 : Fin 7 → ℤ := f7 (-58196) (-54932) (-55046) (-54932) (-55046) (-54932) (-55046)
private def b38 : Fin 7 → ℤ := f7 55160 55046 55160 55046 53176 51974 50452
private def b39 : Fin 7 → ℤ := f7 (-114) 0 (-114) 0 (-114) 0 (-114)
private def b40 : Fin 7 → ℤ := f7 (-228) (-306) (-228) (-114) (-228) (-306) (-228)
private def a41 : Fin 7 → ℤ := f7 42690 45840 45800 45859 45864 46024 46084
private def a42 : Fin 7 → ℤ := f7 0 59 19 78 184 344 303
private def a43 : Fin 7 → ℤ := f7 (-367) (-363) (-303) (-344) (-184) (-78) (-19)
private def b41 : Fin 7 → ℤ := f7 (-3131) 133 0 73 0 133 0
private def b42 : Fin 7 → ℤ := f7 123 197 64 0 (-95) 197 64
private def b43 : Fin 7 → ℤ := f7 52416 52342 52411 52283 51963 52342 52416
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a10 (xIdx s) + b1 (yIdx s) + b10 (yIdx s)
  | 3 => a19 (xIdx s) + b19 (yIdx s)
  | 4 => a37 (xIdx s) + b37 (yIdx s)
  | 5 => a0 (xIdx s) + a11 (xIdx s) + b0 (yIdx s) + b11 (yIdx s)
  | 6 => a22 (xIdx s) + a29 (xIdx s) + b22 (yIdx s) + b29 (yIdx s)
  | 7 => a18 (xIdx s) + b18 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a8 (xIdx s) + b2 (yIdx s) + b8 (yIdx s)
  | 9 => m2 s + a38 (xIdx s) + b38 (yIdx s)
  | 10 => a34 (xIdx s) + b34 (yIdx s)
  | 12 => a41 (xIdx s) + b41 (yIdx s)
  | 13 => m3 s + a23 (xIdx s) + a27 (xIdx s) + b23 (yIdx s) + b27 (yIdx s)
  | 14 => a3 (xIdx s) + a12 (xIdx s) + a36 (xIdx s) + b3 (yIdx s) + b12 (yIdx s) + b36 (yIdx s)
  | 15 => m5 s + a16 (xIdx s) + b16 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 20 => m11 s + a4 (xIdx s) + a13 (xIdx s) + a21 (xIdx s) + a30 (xIdx s) + b4 (yIdx s) + b13 (yIdx s) + b21 (yIdx s) + b30 (yIdx s)
  | 21 => m12 s + a33 (xIdx s) + b33 (yIdx s)
  | 22 => m13 s
  | 24 => a39 (xIdx s) + b39 (yIdx s)
  | 25 => a42 (xIdx s) + b42 (yIdx s)
  | 26 => m1 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 27 => m4 s + a20 (xIdx s) + a24 (xIdx s) + a28 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b28 (yIdx s)
  | 31 => m6 s + a17 (xIdx s) + b17 (yIdx s)
  | 32 => a6 (xIdx s) + a14 (xIdx s) + a35 (xIdx s) + b6 (yIdx s) + b14 (yIdx s) + b35 (yIdx s)
  | 33 => m8 s
  | 34 => a25 (xIdx s) + a31 (xIdx s) + a40 (xIdx s) + b25 (yIdx s) + b31 (yIdx s) + b40 (yIdx s)
  | 37 => m10 s
  | 38 => a7 (xIdx s) + a15 (xIdx s) + a43 (xIdx s) + b7 (yIdx s) + b15 (yIdx s) + b43 (yIdx s)
  | 45 => m14 s
  | 48 => a26 (xIdx s) + a32 (xIdx s) + b26 (yIdx s) + b32 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 44 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true)
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 32 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 4572 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 48 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -384 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 51 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -336 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m11 s0 - 72 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 1 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 15 * ((6 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 55971 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 16 * s ^ 2), (2, a1, 6, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (20, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (32, a6, 0, fun _ => 0), (38, a7, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 53195 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a8, 6, fun _ => 0), (26, a9, 0, fun s => 3 * s ^ 2), (2, a10, 6, fun _ => 0), (5, a11, 0, fun _ => 0), (14, a12, 0, fun _ => 0), (20, a13, 0, fun _ => 0), (32, a14, 0, fun _ => 0), (38, a15, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 54 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a16, (-6), fun _ => 0), (31, a17, 0, fun s => 12 * s ^ 2), (7, a18, 2, fun s => 32 * s ^ 2), (3, a19, 8, fun _ => 0), (27, a20, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -393 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a21, 6, fun _ => 0), (6, a22, 0, fun _ => 0), (13, a23, 0, fun _ => 0), (27, a24, 0, fun _ => 0), (34, a25, 0, fun _ => 0), (48, a26, 0, fun s => 42 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 218915 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a27, 6, fun _ => 0), (27, a28, 0, fun _ => 0), (6, a29, 0, fun _ => 0), (20, a30, 0, fun _ => 0), (34, a31, 0, fun _ => 0), (48, a32, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -592 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a33, 6, fun _ => 0), (10, a34, 0, fun _ => 0), (32, a35, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a36, 2, fun _ => 0), (4, a37, 0, fun _ => 0), (9, a38, 0, fun _ => 0), (24, a39, 0, fun _ => 0), (34, a40, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 99984 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a41, 0, fun _ => 0), (25, a42, 0, fun _ => 0), (38, a43, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 45841 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 16 * s ^ 2), (2, b1, 4, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (20, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (32, b6, 0, fun _ => 0), (38, b7, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -256 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b8, 6, fun _ => 0), (26, b9, 0, fun _ => 0), (2, b10, (-6), fun _ => 0), (5, b11, 0, fun _ => 0), (14, b12, 0, fun _ => 0), (20, b13, 0, fun _ => 0), (32, b14, 0, fun _ => 0), (38, b15, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 353 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b16, (-6), fun _ => 0), (31, b17, 0, fun s => 12 * s ^ 2), (7, b18, 0, fun s => 32 * s ^ 2), (3, b19, 4, fun _ => 0), (27, b20, 0, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -166 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b21, (-6), fun s => 23 * s ^ 2), (6, b22, 0, fun _ => 0), (13, b23, 0, fun _ => 0), (27, b24, 0, fun _ => 0), (34, b25, 0, fun _ => 0), (48, b26, 0, fun s => 10 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 6 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b27, (-6), fun _ => 0), (27, b28, 0, fun _ => 0), (6, b29, 0, fun _ => 0), (20, b30, 0, fun _ => 0), (34, b31, 0, fun _ => 0), (48, b32, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 55679 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b33, (-2), fun s => 52 * s ^ 2), (10, b34, 0, fun _ => 0), (32, b35, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -197 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b36, 10, fun s => 64 * s ^ 2), (4, b37, 0, fun _ => 0), (9, b38, 0, fun _ => 0), (24, b39, 0, fun _ => 0), (34, b40, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b41, 0, fun _ => 0), (25, b42, 0, fun _ => 0), (38, b43, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 52613 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2280164 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -1034640 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq43 : q 43 = 44) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1245524 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 32 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 4572 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_13, Xf_7, Yf_41, Yf_13, Yf_7]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -384 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 51 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -336 := by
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
  have h2d_21 : m11 (q 20) - 72 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 1 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : m12 (q 21) - 15 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 55971 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_44, Yf_44]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) - (16 * Sx q 6 ^ 2) ≤ 53195 := by
    convert chainVal_zero_le_dpList xq sx0 53195 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) - (3 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 54 := by
    convert chainVal_zero_le_dpList xq sx1 54 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27)) - (12 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ -393 := by
    convert chainVal_zero_le_dpList xq sx2 (-393) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_44, Xf_0]; ring
  have hcx_3 : (a21 (xq 20) + a22 (xq 6) + a23 (xq 13) + a24 (xq 27) + a25 (xq 34) + a26 (xq 48)) - (42 * Sx q 7 ^ 2) ≤ 218915 := by
    convert chainVal_zero_le_dpList xq sx3 218915 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq41, Xf_42]; ring
  have hcx_4 : (a27 (xq 13) + a28 (xq 27) + a29 (xq 6) + a30 (xq 20) + a31 (xq 34) + a32 (xq 48)) - (0) ≤ -592 := by
    convert chainVal_zero_le_dpList xq sx4 (-592) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a33 (xq 21) + a34 (xq 10) + a35 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_44]; ring
  have hcx_6 : (a36 (xq 14) + a37 (xq 4) + a38 (xq 9) + a39 (xq 24) + a40 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 99984 := by
    convert chainVal_zero_le_dpList xq sx6 99984 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_13, Xf_7, Xf_47]; ring
  have hcx_7 : (a41 (xq 12) + a42 (xq 25) + a43 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 45841 := by
    convert chainVal_zero_le_dpList xq sx7 45841 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) - (16 * Sy q 6 ^ 2) ≤ -256 := by
    convert chainVal_zero_le_dpList yq sy0 (-256) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) - (0) ≤ 353 := by
    convert chainVal_zero_le_dpList yq sy1 353 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27)) - (12 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ -166 := by
    convert chainVal_zero_le_dpList yq sy2 (-166) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_44, Yf_0]; ring
  have hcy_3 : (b21 (yq 20) + b22 (yq 6) + b23 (yq 13) + b24 (yq 27) + b25 (yq 34) + b26 (yq 48)) - (23 * Sy q 21 ^ 2 + 10 * Sy q 7 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList yq sy3 6 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_21, Sy_7, hq41, Yf_42]; ring
  have hcy_4 : (b27 (yq 13) + b28 (yq 27) + b29 (yq 6) + b30 (yq 20) + b31 (yq 34) + b32 (yq 48)) - (0) ≤ 55679 := by
    convert chainVal_zero_le_dpList yq sy4 55679 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b33 (yq 21) + b34 (yq 10) + b35 (yq 32)) - (52 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2) ≤ -197 := by
    convert chainVal_zero_le_dpList yq sy5 (-197) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_44]; ring
  have hcy_6 : (b36 (yq 14) + b37 (yq 4) + b38 (yq 9) + b39 (yq 24) + b40 (yq 34)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_13, Yf_7, Yf_47]; ring
  have hcy_7 : (b41 (yq 12) + b42 (yq 25) + b43 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ 52613 := by
    convert chainVal_zero_le_dpList yq sy7 52613 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_7, Yf_41, Yf_7]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 20)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) + (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) + (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27)) + (a21 (xq 20) + a22 (xq 6) + a23 (xq 13) + a24 (xq 27) + a25 (xq 34) + a26 (xq 48)) + (a27 (xq 13) + a28 (xq 27) + a29 (xq 6) + a30 (xq 20) + a31 (xq 34) + a32 (xq 48)) + (a33 (xq 21) + a34 (xq 10) + a35 (xq 32)) + (a36 (xq 14) + a37 (xq 4) + a38 (xq 9) + a39 (xq 24) + a40 (xq 34)) + (a41 (xq 12) + a42 (xq 25) + a43 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) + (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) + (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27)) + (b21 (yq 20) + b22 (yq 6) + b23 (yq 13) + b24 (yq 27) + b25 (yq 34) + b26 (yq 48)) + (b27 (yq 13) + b28 (yq 27) + b29 (yq 6) + b30 (yq 20) + b31 (yq 34) + b32 (yq 48)) + (b33 (yq 21) + b34 (yq 10) + b35 (yq 32)) + (b36 (yq 14) + b37 (yq 4) + b38 (yq 9) + b39 (yq 24) + b40 (yq 34)) + (b41 (yq 12) + b42 (yq 25) + b43 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a10 (xq 2) + b1 (yq 2) + b10 (yq 2)) + (a19 (xq 3) + b19 (yq 3)) + (a37 (xq 4) + b37 (yq 4)) + (a0 (xq 5) + a11 (xq 5) + b0 (yq 5) + b11 (yq 5)) + (a22 (xq 6) + a29 (xq 6) + b22 (yq 6) + b29 (yq 6)) + (a18 (xq 7) + b18 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a8 (xq 8) + b2 (yq 8) + b8 (yq 8)) + (m2 (q 9) + a38 (xq 9) + b38 (yq 9)) + (a34 (xq 10) + b34 (yq 10)) + 0 + (a41 (xq 12) + b41 (yq 12)) + (m3 (q 13) + a23 (xq 13) + a27 (xq 13) + b23 (yq 13) + b27 (yq 13)) + (a3 (xq 14) + a12 (xq 14) + a36 (xq 14) + b3 (yq 14) + b12 (yq 14) + b36 (yq 14)) + (m5 (q 15) + a16 (xq 15) + b16 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + (m11 (q 20) + a4 (xq 20) + a13 (xq 20) + a21 (xq 20) + a30 (xq 20) + b4 (yq 20) + b13 (yq 20) + b21 (yq 20) + b30 (yq 20)) + (m12 (q 21) + a33 (xq 21) + b33 (yq 21)) + (m13 (q 22)) + 0 + (a39 (xq 24) + b39 (yq 24)) + (a42 (xq 25) + b42 (yq 25)) + (m1 (q 26) + a5 (xq 26) + a9 (xq 26) + b5 (yq 26) + b9 (yq 26)) + (m4 (q 27) + a20 (xq 27) + a24 (xq 27) + a28 (xq 27) + b20 (yq 27) + b24 (yq 27) + b28 (yq 27)) + 0 + 0 + 0 + (m6 (q 31) + a17 (xq 31) + b17 (yq 31)) + (a6 (xq 32) + a14 (xq 32) + a35 (xq 32) + b6 (yq 32) + b14 (yq 32) + b35 (yq 32)) + (m8 (q 33)) + (a25 (xq 34) + a31 (xq 34) + a40 (xq 34) + b25 (yq 34) + b31 (yq 34) + b40 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a7 (xq 38) + a15 (xq 38) + a43 (xq 38) + b7 (yq 38) + b15 (yq 38) + b43 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a26 (xq 48) + a32 (xq 48) + b26 (yq 48) + b32 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 48 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 51 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 72 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 15 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 6 ^ 2 + 3 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2 + 12 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 42 * Sx q 7 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 6 ^ 2 + 12 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 23 * Sy q 21 ^ 2 + 10 * Sy q 7 ^ 2 + 52 * Sy q 22 ^ 2 + 80 * Sy q 11 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 320 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 15), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 21), sq_nonneg (Sy q 21), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-26991) (-23919) (-22978) (-28400) (-31361) 0 (-20006)) (f7 1 (-26884) 1 (-20359) 133952 (-22442) 1) (f7 1 1 (-22894) 135616 (-22570) 137280 0) (f7 (-613) (-17254) 231552 (-18431) (-23182) (-13534) 20730) (f7 (-26991) 163904 (-26991) 7856 (-7266) (-16792) (-4616)) (f7 233856 (-26991) (-14066) 1 157248 (-26991) 236160) (f7 (-26991) 10687 142272 (-13472) (-26991) 259200 (-20743))
private def V : Fin 49 → ℤ := f49 (f7 0 113263 85410 77321 85163 115070 0) (f7 0 69905 49831 44164 49531 69614 0) (f7 86285 49831 33263 30127 33263 49437 85156) (f7 78050 43960 30127 26991 30127 43669 77015) (f7 85875 49770 33263 30127 33263 49377 85403) (f7 0 69546 49676 43702 49377 69153 0) (f7 0 0 85123 76772 84971 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 (-8367) (-8367) (-8367) (-8367) (-8367) 0) (f7 0 (-8367) (-8367) (-8367) (-8367) (-8367) 0) (f7 (-8367) (-8367) (-8367) (-8367) (-8367) (-8367) (-8367)) (f7 (-8367) (-8367) (-8367) (-8367) (-8367) (-8367) (-8367)) (f7 (-8367) (-8367) (-8367) (-8367) (-8367) (-8367) (-8367)) (f7 0 (-8367) (-8367) (-8367) (-8367) (-8367) 0) (f7 0 0 (-8367) (-8367) (-8367) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 13229 13069 13229 13388 3952 0) (f7 0 13691 12591 12751 13229 14026 0) (f7 11662 12591 12432 12591 13069 13867 12758) (f7 12893 12751 3974 0 3962 14026 15142) (f7 13053 13212 8080 4106 13691 13329 12749) (f7 0 13691 13531 13691 12532 14966 0) (f7 0 0 14328 14488 14966 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-159) 0 159 (-9344) 0) (f7 0 462 (-638) (-2225) 0 797 0) (f7 (-495) (-638) (-797) (-638) (-159) 638 1754) (f7 (-335) (-478) (-638) (-478) 0 (-1502) 1913) (f7 (-176) (-17) (-176) (-8800) 462 1259 1089) (f7 0 462 302 462 940 1737 0) (f7 0 0 1099 1259 1737 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 6656 7424 8704 10496 12800 0) (f7 0 4352 5120 6400 8192 10496 0) (f7 2304 2560 3328 4608 6400 8704 11520) (f7 1024 1280 2048 3328 5120 7424 10240) (f7 256 512 1280 2560 4352 6656 9472) (f7 0 256 1024 2304 4096 6400 0) (f7 0 0 1280 2560 4352 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 854 0 (-285) 0 (-4483) 0) (f7 0 1139 (-7494) 0 (-285) 0 0) (f7 2847 (-4162) 569 (-21813) (-16549) (-285) (-569)) (f7 3701 2278 (-21591) 0 (-21839) 0 (-854)) (f7 3504 (-3854) 1139 285 0 (-6991) (-569)) (f7 0 3416 1993 (-8094) 854 1139 0) (f7 0 0 3416 2562 2278 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 1708 854 0 (-285) 0 0) (f7 0 (-105) 569 285 (-10053) 285 0) (f7 3132 1708 854 (-33762) (-28370) (-14123) (-285)) (f7 3986 (-16601) (-31475) (-38482) 0 (-285) 0) (f7 5409 (-13738) 1993 1139 285 0 285) (f7 0 4840 (-8475) 1993 1139 854 0) (f7 0 0 4840 3416 910 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 6656 10240 14848 20480 27136 0) (f7 0 5120 8704 13312 18944 25600 0) (f7 2048 4608 8192 12800 18432 25088 32768) (f7 2560 5120 8704 13312 18944 25600 33280) (f7 4096 6656 10240 14848 20480 27136 34816) (f7 0 9216 12800 17408 23040 29696 0) (f7 0 0 16384 20992 26624 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 16387 10030 11462 10126 8104 0) (f7 0 4650 11043 9235 (-3455) 4347 0) (f7 14161 11043 8816 7480 (-15342) (-3631) 6563) (f7 9285 (-6449) 7480 (-26924) 5698 5672 6118) (f7 10597 (-3123) (-14943) (-20923) 5253 5698 6563) (f7 0 5282 6589 6144 5698 6144 0) (f7 0 0 7034 6589 7034 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 10689 7572 5345 4008 3563 0) (f7 0 8462 (-6614) (-10063) (-6466) 1336 0) (f7 8043 (-9277) 4008 (-27288) 445 0 445) (f7 3471 (-11993) (-26758) 1336 0 (-445) 0) (f7 4480 (-8970) (-21061) 471 445 0 445) (f7 0 1807 (-6921) 26 471 1336 0) (f7 0 0 917 471 917 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 (-376) (-10676) (-1016) (-10428) (-24783) 0) (f7 0 (-1400) (-1016) 8 (-716) (-1646) 0) (f7 (-11550) (-1016) 0 (-2048) 308 (-622) (-1646)) (f7 (-956) (-329) (-2048) (-4096) 1311 287 (-7464)) (f7 68 (-956) 0 1024 462 (-562) (-10668)) (f7 0 (-5180) (-861) 0 (-562) (-1586) 0) (f7 0 0 (-1885) (-7221) (-10236) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 2610 1586 (-49) 1885 2909 0) (f7 0 648 562 0 861 1885 0) (f7 1586 562 (-462) (-6614) 0 956 (-1163)) (f7 737 (-287) (-6614) (-287) 1024 329 956) (f7 1646 622 (-308) (-6614) 0 1016 (-1411)) (f7 0 1646 716 (-8) 1016 1400 0) (f7 0 0 1740 1016 (-978) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 (-19973) (-1212) (-5791) 166 (-21780) 0) (f7 0 (-1212) (-60) 166 239 (-819) 0) (f7 (-1212) (-60) 1092 1814 188 333 1485) (f7 (-781) 371 2244 (-4420) (-490) 662 (-5484)) (f7 (-1152) 0 1152 1814 662 394 (-8433)) (f7 0 (-1058) 94 662 394 (-758) 0) (f7 0 0 (-1058) (-5242) (-8000) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 1420 (-1584) 0 567 1719 0) (f7 0 (-30) (-884) (-1152) (-585) 567 0) (f7 268 (-884) (-1152) (-2304) (-1642) (-490) 662) (f7 (-824) (-1152) 0 (-12924) (-2734) (-1582) 291) (f7 (-2049) (-824) (-1152) (-2304) (-1582) (-430) 722) (f7 0 328 (-730) (-1152) (-430) 722 0) (f7 0 0 (-657) 495 722 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 19200 12288 6912 3072 768 0) (f7 0 19968 13056 7680 3840 1536 0) (f7 30720 22272 15360 9984 6144 3840 3072) (f7 34560 26112 19200 13824 9984 7680 6912) (f7 39936 31488 24576 19200 15360 13056 12288) (f7 0 38400 31488 26112 22272 19968 0) (f7 0 0 39936 34560 30720 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 (-12) (-24) (-12) 24 (-3988) 0) (f7 0 (-24) (-12) 0 12 (-735) 0) (f7 0 (-7015) 0 (-21559) (-16373) 12 0) (f7 12 0 (-21192) 0 (-21392) 0 12) (f7 0 (-12) 0 (-12) (-24) (-12) 0) (f7 0 0 (-12) (-24) (-36) (-24) 0) (f7 0 0 0 (-36) (-48) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 36 48 12 0 12 0) (f7 0 24 36 24 12 0 0) (f7 0 12 (-27653) 12 (-28152) 12 0) (f7 (-12) (-14389) 12 (-39760) 12 0 (-12)) (f7 0 (-12) 0 12 (-28240) 12 0) (f7 0 0 (-12) 0 (-13936) 24 0) (f7 0 0 (-24) (-12) 24 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 (-18632) (-3382) (-4509) (-8388) (-2422) 0) (f7 0 (-5034) (-2816) (-3101) (-2517) (-4744) 0) (f7 (-4224) (-2816) (-1408) 0 (-1408) (-2422) (-8381)) (f7 (-4305) (-2897) 0 (-9736) 0 (-2606) (-4014)) (f7 (-3197) (-2354) (-946) 462 (-656) (-2064) (-2606)) (f7 0 (-3762) (-2354) (-2640) (-2064) (-3472) 0) (f7 0 0 (-3762) (-4048) (-3472) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 4880 3472 4048 3762 5170 0) (f7 0 3472 2064 (-739) 1381 3762 0) (f7 2606 2064 656 (-9166) 946 2354 3197) (f7 4014 (-535) (-9166) (-13518) (-9166) (-244) 4305) (f7 3830 2422 1408 (-9166) 1408 2816 4224) (f7 0 3830 1237 (-278) 1536 4224 0) (f7 0 0 3830 4509 3382 0 0)
private def a0 : Fin 7 → ℤ := f7 0 128 512 1152 265 3200 4608
private def a1 : Fin 7 → ℤ := f7 (-7666) 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 (-1727) 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 3694 226 1646 725 622 494 128
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 (-494) (-494) (-494) (-494) (-494) (-18470) (-494)
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 (-144) 0 (-493) 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 277 138 0 (-100) (-239) 497 (-433)
private def a9 : Fin 7 → ℤ := f7 138 0 (-138) (-239) (-699) 359 220
private def a10 : Fin 7 → ℤ := f7 (-9) 45 100 45 100 23 78
private def a11 : Fin 7 → ℤ := f7 0 55 (-22) (-265) (-22) 10 (-22)
private def a12 : Fin 7 → ℤ := f7 (-6337) (-9084) (-6228) (-7385) (-6250) (-6305) (-6250)
private def a13 : Fin 7 → ℤ := f7 6228 6151 6206 6151 6009 6064 6009
private def a14 : Fin 7 → ℤ := f7 (-65) (-10) (-87) (-32) (-87) (-32) 22
private def a15 : Fin 7 → ℤ := f7 (-55) 0 (-77) (-22) (-99) (-22) 32
private def b8 : Fin 7 → ℤ := f7 (-22) (-17) (-11) (-6) 0 (-62) 11
private def b9 : Fin 7 → ℤ := f7 (-6) 0 6 11 17 22 (-1219)
private def b10 : Fin 7 → ℤ := f7 (-28) (-22) (-17) (-11) (-6) 0 6
private def b11 : Fin 7 → ℤ := f7 0 6 (-1249) 17 22 28 34
private def b12 : Fin 7 → ℤ := f7 (-6) 0 6 11 17 22 28
private def b13 : Fin 7 → ℤ := f7 (-56) (-50) (-45) (-39) 0 6 11
private def b14 : Fin 7 → ℤ := f7 (-39) (-34) (-28) (-22) (-17) (-11) (-6)
private def b15 : Fin 7 → ℤ := f7 (-28) (-22) (-17) (-11) (-6) 0 6
private def a16 : Fin 7 → ℤ := f7 (-3128) (-315) 0 (-390) (-247) (-588) 156
private def a17 : Fin 7 → ℤ := f7 (-3805) (-4099) (-677) (-1371) (-924) (-3638) (-522)
private def a18 : Fin 7 → ℤ := f7 9455 9132 9208 8885 9078 9593 10004
private def a19 : Fin 7 → ℤ := f7 (-8978) (-9045) (-9108) (-9176) (-9048) (-8964) (-11192)
private def a20 : Fin 7 → ℤ := f7 253 0 (-128) (-190) (-697) (-321) (-237)
private def a21 : Fin 7 → ℤ := f7 270 0 (-128) (-173) (-241) (-158) (-30)
private def b16 : Fin 7 → ℤ := f7 (-3425) 0 487 323 639 594 1081
private def b17 : Fin 7 → ℤ := f7 (-4485) (-1331) (-572) (-737) (-421) (-466) 21
private def b18 : Fin 7 → ℤ := f7 (-17239) (-17085) (-17330) (-17081) (-17178) (-16794) (-16203)
private def b19 : Fin 7 → ℤ := f7 16030 18718 18729 18857 19029 19112 17735
private def b20 : Fin 7 → ℤ := f7 (-6701) (-5293) (-5864) (-6435) (-5027) (-4935) (-4844)
private def b21 : Fin 7 → ℤ := f7 3467 333 3606 2281 3905 3916 4044
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 (-34) 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 (-600) 0 0 0 0 (-1425) 0
private def a25 : Fin 7 → ℤ := f7 0 (-4655) 0 (-1968) 0 0 0
private def a26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 (-4757) (-4757) (-4733) (-3483) 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-4479)
private def b24 : Fin 7 → ℤ := f7 (-4757) (-3507) (-24) 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 (-1250) 0 (-554) 0 0 (-480) 0
private def b26 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a28 : Fin 7 → ℤ := f7 333 247 86 0 (-161) (-247) (-408)
private def a29 : Fin 7 → ℤ := f7 0 (-161) (-247) (-408) (-494) (-4604) (-742)
private def a30 : Fin 7 → ℤ := f7 (-4749) (-371) (-358) (-311) (-297) (-250) (-4200)
private def a31 : Fin 7 → ℤ := f7 (-147) (-2422) (-791) (-778) (-731) (-718) (-671)
private def a32 : Fin 7 → ℤ := f7 644 260 0 13 60 73 121
private def a33 : Fin 7 → ℤ := f7 (-4115) 229 277 324 337 384 (-768)
private def b28 : Fin 7 → ℤ := f7 659 312 0 112 224 335 447
private def b29 : Fin 7 → ℤ := f7 311 (-36) (-348) (-236) (-124) (-13) 99
private def b30 : Fin 7 → ℤ := f7 (-496) (-347) (-299) (-150) 0 47 197
private def b31 : Fin 7 → ℤ := f7 (-267) (-117) 33 80 230 379 427
private def b32 : Fin 7 → ℤ := f7 (-543) (-496) (-347) (-197) (-150) 0 150
private def b33 : Fin 7 → ℤ := f7 (-693) (-244) (-197) (-47) 103 150 (-299)
private def a34 : Fin 7 → ℤ := f7 357 0 558 201 420 63 621
private def a35 : Fin 7 → ℤ := f7 (-745) (-1102) (-882) (-1239) (-682) (-1039) (-481)
private def a36 : Fin 7 → ℤ := f7 (-1332) (-692) 0 124 60 (-230) (-870)
private def a37 : Fin 7 → ℤ := f7 994 354 (-286) 0 (-26) 764 1455
private def b34 : Fin 7 → ℤ := f7 (-210) (-200) (-10) 0 190 (-170) 20
private def b35 : Fin 7 → ℤ := f7 1375 1015 1205 1215 1405 1415 1604
private def b36 : Fin 7 → ℤ := f7 (-1737) (-939) (-299) (-329) 0 (-597) (-1194)
private def b37 : Fin 7 → ℤ := f7 (-1017) (-997) (-1605) (-1265) (-1369) (-655) (-15)
private def a38 : Fin 7 → ℤ := f7 5858 8378 8634 8490 8746 8746 8746
private def a39 : Fin 7 → ℤ := f7 9210 9466 9560 9816 9560 9928 4058
private def a40 : Fin 7 → ℤ := f7 (-16777) (-12879) (-10278) (-10103) (-9928) (-9672) (-9816)
private def a41 : Fin 7 → ℤ := f7 (-6786) (-829) (-736) (-480) (-624) (-368) (-368)
private def a42 : Fin 7 → ℤ := f7 480 335 591 685 941 1035 1291
private def b38 : Fin 7 → ℤ := f7 0 (-1634) (-2824) (-9991) (-3942) (-3869) (-5503)
private def b39 : Fin 7 → ℤ := f7 (-727) (-654) (-581) (-509) (-436) (-363) (-1554)
private def b40 : Fin 7 → ℤ := f7 3797 3869 3942 2751 1118 (-1881) 0
private def b41 : Fin 7 → ℤ := f7 (-3361) (-3288) (-3215) (-3143) (-3070) (-2997) (-2925)
private def b42 : Fin 7 → ℤ := f7 (-436) (-363) (-291) (-218) (-145) (-569) 0
private def a43 : Fin 7 → ℤ := f7 (-141) 38 0 179 0 500 321
private def a44 : Fin 7 → ℤ := f7 (-781) (-603) (-640) (-462) (-640) (-141) (-320)
private def a45 : Fin 7 → ℤ := f7 179 0 (-457) 141 320 462 640
private def b43 : Fin 7 → ℤ := f7 (-6827) 63 59 0 73 354 (-5792)
private def b44 : Fin 7 → ℤ := f7 9615 9688 9629 9514 9134 9979 9920
private def b45 : Fin 7 → ℤ := f7 (-10051) (-9979) (-10638) (-10042) (-10401) (-9688) (-9747)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a10 (xIdx s) + b1 (yIdx s) + b10 (yIdx s)
  | 3 => a19 (xIdx s) + b19 (yIdx s)
  | 4 => a39 (xIdx s) + b39 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a11 (xIdx s) + b0 (yIdx s) + b11 (yIdx s)
  | 6 => a23 (xIdx s) + a30 (xIdx s) + b23 (yIdx s) + b30 (yIdx s)
  | 7 => a18 (xIdx s) + b18 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a8 (xIdx s) + b2 (yIdx s) + b8 (yIdx s)
  | 9 => m3 s + a40 (xIdx s) + b40 (yIdx s)
  | 10 => a36 (xIdx s) + b36 (yIdx s)
  | 12 => a43 (xIdx s) + b43 (yIdx s)
  | 13 => m4 s + a24 (xIdx s) + a28 (xIdx s) + b24 (yIdx s) + b28 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a12 (xIdx s) + a38 (xIdx s) + b3 (yIdx s) + b12 (yIdx s) + b38 (yIdx s)
  | 15 => m7 s + a16 (xIdx s) + b16 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 20 => m13 s + a4 (xIdx s) + a13 (xIdx s) + a22 (xIdx s) + a31 (xIdx s) + b4 (yIdx s) + b13 (yIdx s) + b22 (yIdx s) + b31 (yIdx s)
  | 21 => m14 s + a34 (xIdx s) + b34 (yIdx s)
  | 22 => m16 s
  | 24 => a41 (xIdx s) + b41 (yIdx s)
  | 25 => a44 (xIdx s) + b44 (yIdx s)
  | 26 => m2 s + a5 (xIdx s) + a9 (xIdx s) + b5 (yIdx s) + b9 (yIdx s)
  | 27 => m5 s + a20 (xIdx s) + a25 (xIdx s) + a29 (xIdx s) + b20 (yIdx s) + b25 (yIdx s) + b29 (yIdx s)
  | 31 => m8 s + a17 (xIdx s) + b17 (yIdx s)
  | 32 => a6 (xIdx s) + a14 (xIdx s) + a37 (xIdx s) + b6 (yIdx s) + b14 (yIdx s) + b37 (yIdx s)
  | 33 => m10 s
  | 34 => a26 (xIdx s) + a32 (xIdx s) + a42 (xIdx s) + b26 (yIdx s) + b32 (yIdx s) + b42 (yIdx s)
  | 37 => m12 s
  | 38 => a7 (xIdx s) + a15 (xIdx s) + a45 (xIdx s) + b7 (yIdx s) + b15 (yIdx s) + b45 (yIdx s)
  | 43 => m15 s + a21 (xIdx s) + a35 (xIdx s) + b21 (yIdx s) + b35 (yIdx s)
  | 45 => m17 s
  | 48 => a27 (xIdx s) + a33 (xIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 41 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 7 && s.val != 42 && s.val != 47 && s.val != 0
private def okP (i s : Fin 49) : Bool := (if i.val == 20 then s.val == 4 || s.val == 5 || s.val == 12 || s.val == 13 || s.val == 20 else true) && (!(i.val == 43 && s.val == 1)) && (!(i.val == 43 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 0 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -8367 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 39 * ((6 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 12952 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 71 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -271 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 128 * ((2 + X s0) ^ 2 + (10 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 111 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 6623 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -490 := by decide +kernel
private lemma b2_21_ok : ∀ s0 : Fin 49, okS s0 = true → m13 s0 - 192 * ((6 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 2 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 16 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 32 * s ^ 2), (2, a1, 6, fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (20, a4, 0, fun _ => 0), (26, a5, 0, fun _ => 0), (32, a6, 0, fun _ => 0), (38, a7, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a8, 6, fun _ => 0), (26, a9, 0, fun s => 38 * s ^ 2), (2, a10, 6, fun _ => 0), (5, a11, 0, fun _ => 0), (14, a12, 0, fun _ => 0), (20, a13, 0, fun _ => 0), (32, a14, 0, fun _ => 0), (38, a15, 0, fun s => 19 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 151 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a16, (-6), fun _ => 0), (31, a17, 0, fun s => 16 * s ^ 2), (7, a18, 2, fun s => 64 * s ^ 2), (3, a19, 2, fun _ => 0), (27, a20, 0, fun _ => 0), (43, a21, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -565 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, a22, 6, fun _ => 0), (6, a23, 0, fun _ => 0), (13, a24, 0, fun _ => 0), (27, a25, 0, fun _ => 0), (34, a26, 0, fun _ => 0), (48, a27, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a28, 6, fun _ => 0), (27, a29, 0, fun s => 24 * s ^ 2), (6, a30, 0, fun _ => 0), (20, a31, 0, fun _ => 0), (34, a32, 0, fun _ => 0), (48, a33, 0, fun s => 96 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a34, 0, fun _ => 0), (43, a35, 0, fun s => 70 * s ^ 2), (10, a36, 0, fun _ => 0), (32, a37, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 11 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a38, 2, fun _ => 0), (4, a39, 0, fun _ => 0), (9, a40, 0, fun _ => 0), (24, a41, 0, fun _ => 0), (34, a42, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 8634 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a43, 0, fun _ => 0), (25, a44, 0, fun _ => 0), (38, a45, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 39 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, 4, fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (20, b4, 0, fun _ => 0), (26, b5, 0, fun _ => 0), (32, b6, 0, fun _ => 0), (38, b7, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b8, 6, fun _ => 0), (26, b9, 0, fun _ => 0), (2, b10, (-6), fun _ => 0), (5, b11, 0, fun _ => 0), (14, b12, 0, fun _ => 0), (20, b13, 0, fun _ => 0), (32, b14, 0, fun _ => 0), (38, b15, 0, fun s => 1 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -12 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b16, (-6), fun _ => 0), (31, b17, 0, fun s => 16 * s ^ 2), (7, b18, 0, fun s => 64 * s ^ 2), (3, b19, 6, fun _ => 0), (27, b20, 0, fun _ => 0), (43, b21, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 618 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(20, b22, (-6), fun _ => 0), (6, b23, 0, fun _ => 0), (13, b24, 0, fun _ => 0), (27, b25, 0, fun _ => 0), (34, b26, 0, fun _ => 0), (48, b27, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b28, (-6), fun _ => 0), (27, b29, 0, fun s => 24 * s ^ 2), (6, b30, 0, fun _ => 0), (20, b31, 0, fun _ => 0), (34, b32, 0, fun _ => 0), (48, b33, 0, fun s => 37 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 32 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b34, 0, fun _ => 0), (43, b35, 0, fun s => 151 * s ^ 2), (10, b36, 0, fun _ => 0), (32, b37, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -196 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b38, 10, fun _ => 0), (4, b39, 0, fun _ => 0), (9, b40, 0, fun _ => 0), (24, b41, 0, fun _ => 0), (34, b42, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b43, 0, fun _ => 0), (25, b44, 0, fun _ => 0), (38, b45, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1289600 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2351971 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 41) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 7) (hq41 : q 41 = 42) (hq44 : q 44 = 47) (hq47 : q 47 = 0) (hal_20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20) (hne_43_1 : q 43 ≠ 1) (hne_43_44 : q 43 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (if i.val == 20 then (q i).val == 4 || (q i).val == 5 || (q i).val == 12 || (q i).val == 13 || (q i).val == 20 else true) = true := by
      by_cases hi : i = 20
      · subst hi; rcases hal_20 with h | h | h | h | h <;> simp [h]
      · have : (i.val == 20) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 43 && (q i).val == 1)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 1) = false := beq_false_of_ne (fun e => hne_43_1 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 44)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 44) = false := beq_false_of_ne (fun e => hne_43_44 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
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
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3641571 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ -8367 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 39 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 12952 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (6 + X (q 8) + X (q 26)) ^ 2 + (6 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_47, Yf_43, Yf_6, Yf_47]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_41, Xf_13, Xf_7, Yf_41, Yf_13, Yf_7]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 71 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ -271 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_47, Yf_13, Yf_47]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 111 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 6623 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -490 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_21 : m13 (q 20) - 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) ≤ 0 := by
    have hb := b2_21_ok (q 20) (hokS 20 (by decide))
    rw [Sx_21, Sy_21, hq41, Xf_42, Yf_42]; linarith
  have h2d_22 : (m14 (q 21) + m15 (q 43)) - 2 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 16 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m16 (q 22) + m17 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) - (32 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) - (38 * Sx q 9 ^ 2 + 19 * Sx q 3 ^ 2) ≤ 151 := by
    convert chainVal_zero_le_dpList xq sx1 151 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_47, Xf_0]; ring
  have hcx_2 : (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) - (16 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ -565 := by
    convert chainVal_zero_le_dpList xq sx2 (-565) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_41, Xf_48, Xf_6, Xf_7, Xf_0]; ring
  have hcx_3 : (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) - (24 * Sx q 14 ^ 2 + 96 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq41, Xf_42]; ring
  have hcx_5 : (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) - (70 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList xq sx5 11 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 8634 := by
    convert chainVal_zero_le_dpList xq sx6 8634 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_41, Xf_13, Xf_7, Xf_47]; ring
  have hcx_7 : (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 39 := by
    convert chainVal_zero_le_dpList xq sx7 39 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) - (32 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ -12 := by
    convert chainVal_zero_le_dpList yq sy1 (-12) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_47, Yf_0]; ring
  have hcy_2 : (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) - (16 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 618 := by
    convert chainVal_zero_le_dpList yq sy2 618 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_41, Yf_48, Yf_6, Yf_7, Yf_0]; ring
  have hcy_3 : (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) - (24 * Sy q 14 ^ 2 + 37 * Sy q 7 ^ 2) ≤ 32 := by
    convert chainVal_zero_le_dpList yq sy4 32 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq41, Yf_42]; ring
  have hcy_5 : (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) - (151 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ -196 := by
    convert chainVal_zero_le_dpList yq sy5 (-196) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_41, Yf_13, Yf_7, Yf_47]; ring
  have hcy_7 : (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy7 1 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_41, Xf_7, Yf_41, Yf_7]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 20)) + (m14 (q 21) + m15 (q 43)) + (m16 (q 22) + m17 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 20) + a5 (xq 26) + a6 (xq 32) + a7 (xq 38)) + (a8 (xq 8) + a9 (xq 26) + a10 (xq 2) + a11 (xq 5) + a12 (xq 14) + a13 (xq 20) + a14 (xq 32) + a15 (xq 38)) + (a16 (xq 15) + a17 (xq 31) + a18 (xq 7) + a19 (xq 3) + a20 (xq 27) + a21 (xq 43)) + (a22 (xq 20) + a23 (xq 6) + a24 (xq 13) + a25 (xq 27) + a26 (xq 34) + a27 (xq 48)) + (a28 (xq 13) + a29 (xq 27) + a30 (xq 6) + a31 (xq 20) + a32 (xq 34) + a33 (xq 48)) + (a34 (xq 21) + a35 (xq 43) + a36 (xq 10) + a37 (xq 32)) + (a38 (xq 14) + a39 (xq 4) + a40 (xq 9) + a41 (xq 24) + a42 (xq 34)) + (a43 (xq 12) + a44 (xq 25) + a45 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 20) + b5 (yq 26) + b6 (yq 32) + b7 (yq 38)) + (b8 (yq 8) + b9 (yq 26) + b10 (yq 2) + b11 (yq 5) + b12 (yq 14) + b13 (yq 20) + b14 (yq 32) + b15 (yq 38)) + (b16 (yq 15) + b17 (yq 31) + b18 (yq 7) + b19 (yq 3) + b20 (yq 27) + b21 (yq 43)) + (b22 (yq 20) + b23 (yq 6) + b24 (yq 13) + b25 (yq 27) + b26 (yq 34) + b27 (yq 48)) + (b28 (yq 13) + b29 (yq 27) + b30 (yq 6) + b31 (yq 20) + b32 (yq 34) + b33 (yq 48)) + (b34 (yq 21) + b35 (yq 43) + b36 (yq 10) + b37 (yq 32)) + (b38 (yq 14) + b39 (yq 4) + b40 (yq 9) + b41 (yq 24) + b42 (yq 34)) + (b43 (yq 12) + b44 (yq 25) + b45 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a10 (xq 2) + b1 (yq 2) + b10 (yq 2)) + (a19 (xq 3) + b19 (yq 3)) + (a39 (xq 4) + b39 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a11 (xq 5) + b0 (yq 5) + b11 (yq 5)) + (a23 (xq 6) + a30 (xq 6) + b23 (yq 6) + b30 (yq 6)) + (a18 (xq 7) + b18 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a8 (xq 8) + b2 (yq 8) + b8 (yq 8)) + (m3 (q 9) + a40 (xq 9) + b40 (yq 9)) + (a36 (xq 10) + b36 (yq 10)) + 0 + (a43 (xq 12) + b43 (yq 12)) + (m4 (q 13) + a24 (xq 13) + a28 (xq 13) + b24 (yq 13) + b28 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a12 (xq 14) + a38 (xq 14) + b3 (yq 14) + b12 (yq 14) + b38 (yq 14)) + (m7 (q 15) + a16 (xq 15) + b16 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + (m13 (q 20) + a4 (xq 20) + a13 (xq 20) + a22 (xq 20) + a31 (xq 20) + b4 (yq 20) + b13 (yq 20) + b22 (yq 20) + b31 (yq 20)) + (m14 (q 21) + a34 (xq 21) + b34 (yq 21)) + (m16 (q 22)) + 0 + (a41 (xq 24) + b41 (yq 24)) + (a44 (xq 25) + b44 (yq 25)) + (m2 (q 26) + a5 (xq 26) + a9 (xq 26) + b5 (yq 26) + b9 (yq 26)) + (m5 (q 27) + a20 (xq 27) + a25 (xq 27) + a29 (xq 27) + b20 (yq 27) + b25 (yq 27) + b29 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a17 (xq 31) + b17 (yq 31)) + (a6 (xq 32) + a14 (xq 32) + a37 (xq 32) + b6 (yq 32) + b14 (yq 32) + b37 (yq 32)) + (m10 (q 33)) + (a26 (xq 34) + a32 (xq 34) + a42 (xq 34) + b26 (yq 34) + b32 (yq 34) + b42 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a7 (xq 38) + a15 (xq 38) + a45 (xq 38) + b7 (yq 38) + b15 (yq 38) + b45 (yq 38)) + 0 + 0 + 0 + 0 + (m15 (q 43) + a21 (xq 43) + a35 (xq 43) + b21 (yq 43) + b35 (yq 43)) + 0 + (m17 (q 45)) + 0 + 0 + (a27 (xq 48) + a33 (xq 48) + b27 (yq 48) + b33 (yq 48)) = _; abel
  have hbud : (0 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 39 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 71 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 111 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 192 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 2 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 38 * Sx q 9 ^ 2 + 19 * Sx q 3 ^ 2 + 16 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 24 * Sx q 14 ^ 2 + 96 * Sx q 7 ^ 2 + 70 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2 + 16 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 24 * Sy q 14 ^ 2 + 37 * Sy q 7 ^ 2 + 151 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 640 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_21, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  dsimp only; rw [obj_eq_grid g q hq]
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
  have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
  have hq44 : q 44 = 47 := Fin.ext (by simp [hq, h44])
  have hq19 : q 19 = 41 := Fin.ext (by simp [hq, h19])
  have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
  have hq39 : q 39 = 7 := Fin.ext (by simp [hq, h39])
  have hq20 : q 20 = 4 ∨ q 20 = 5 ∨ q 20 = 12 ∨ q 20 = 13 ∨ q 20 = 20 := by
    rcases h20 with h | h | h | h | h
    · exact Or.inr (Or.inl (Fin.ext (by simp [hq, h])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h])))))
    · exact Or.inl (Fin.ext (by simp [hq, h]))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [hq, h])))))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [hq, h]))))
  by_cases heq_43_1 : q 43 = 1
  · exact L0.bound q hq11 hq17 hq19 hq23 hq29 hq35 hq39 hq41 heq_43_1 hq44 hq47 hq20
  ·
    by_cases heq_43_44 : q 43 = 44
    · exact L1.bound q hq11 hq17 hq19 hq23 hq29 hq35 hq39 hq41 heq_43_44 hq44 hq47 hq20
    · exact L2.bound q hq11 hq17 hq19 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hq20 heq_43_1 heq_43_44

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4.solve
